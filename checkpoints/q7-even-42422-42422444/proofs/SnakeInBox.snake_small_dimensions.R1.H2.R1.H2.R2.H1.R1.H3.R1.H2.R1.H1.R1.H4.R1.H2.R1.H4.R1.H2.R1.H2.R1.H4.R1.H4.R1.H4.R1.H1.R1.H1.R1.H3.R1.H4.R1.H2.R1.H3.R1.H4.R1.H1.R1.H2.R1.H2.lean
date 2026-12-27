import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s35107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 8855337969871575646252) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 1130517864806744072) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 118757591285786) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490069641) (lf 123157382332427) (lf 13490069641) (lf 13490069641)) (node (lf 1351106279510458404) (lf 1117012566435889204) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 1130500274499485732) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 14898937926) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 131956428824688) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8633977051981774651456) (lf 1466419) (lf 1466419)) (node (lf 8120901657) (lf 1130534361105285182) (lf 8120901657) (lf 8120901657)) (lf 3318163)) (node (node (lf 1270031589404983306) (lf 8855337958876459368472) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 516127) (lf 1117015867252473942) (lf 516127) (lf 516127)) (node (lf 8634112179769926238370) (lf 90169349013516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 1053965469650599980) (lf 15369412773) (lf 15369412773)) (node (lf 14027399305) (lf 137998105100300) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090855) (lf 96768163708966) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187981) (lf 1080963973643681803) (lf 1187981) (lf 1187981)) (node (lf 3288719399) (lf 7379562420672666271798) (lf 3288719399) (lf 3288719399)) (node (lf 16175079633) (lf 1130514568285077542) (lf 16175079633) (lf 16175079633)) (node (lf 16712130791) (lf 972881979022819390) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876947) (lf 1117024657037197323) (lf 10268876947) (lf 10268876947)) (node (lf 1387137825643986964) (lf 1035951072483262528) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 1103500669920936016) (lf 122610245001371) (lf 122610245001371)) (lf 3260685)) (node (node (lf 1302559) (lf 1080987066072694808) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 1053967671760863332) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911075) (lf 118756651761676) (lf 16040911075) (lf 16040911075)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 819738704125280280) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 8412535051706494795828) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 1130534358286712852) (lf 129207314768067) (lf 129207314768067)) (node (lf 17248952559) (lf 107763548586026) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187975) (lf 1116998268757737483) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 981902378725457974) (lf 12819226791) (lf 12819226791)) (node (lf 729157) (lf 16443113520) (lf 729157) (lf 729157)) (node (lf 2056411) (lf 1071971067906097222) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546404981246148614) (lf 7379508360984463310872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 8486466154184659615816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8265145767599913156766) (lf 90169080578056) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408153)) (node (node (lf 14966841503) (lf 981883686356418604) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1080992568462671978) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 114359142055956) (lf 1974501) (lf 1974501)) (lf 3293521))) (node (node (node (lf 1105927) (lf 900814492534374444) (lf 1105927) (lf 1105927)) (node (lf 7181033515) (lf 8412616116499787612212) (lf 7181033515) (lf 7181033515)) (node (lf 129756332327052) (lf 1130493676758532122) (lf 129756332327052) (lf 129756332327052)) (node (lf 811059) (lf 107764890763326) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1035945568885194763) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333661712) (lf 1117015865104990262) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135804250415255) (lf 16443326538) (lf 135804250415255) (lf 135804250415255)) (lf 17249018097)) (node (node (lf 1261056275853262868) (lf 8855256894083166552088) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 172626681348122) (lf 8855464086054305038408) (lf 172626681348122) (lf 172626681348122)) (node (lf 6913040483) (lf 7969849198544423469064) (lf 6913040483) (lf 6913040483)) (lf 3195179)) (node (node (lf 1335331) (lf 9150404810258172526636) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 1103472077786349576) (lf 13490495621) (lf 13490495621)) (node (lf 131407546245291) (lf 111060741341206) (lf 131407546245291) (lf 131407546245291)) (lf 3375461)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 10773348927599370608674) (lf 8486466138791496826924) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852041) (lf 1130525561388253192) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211051) (lf 7010528450110397169700) (lf 7584211051) (lf 7584211051))) (node (node (lf 106507) (lf 1053941277911760948) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1080987067951743028) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 134701180829732) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007221) (lf 122059347443786) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 1080989262411497479) (lf 12013707411) (lf 12013707411)) (node (lf 3691405347) (lf 8412679173491640680512) (lf 3691405347) (lf 3691405347)) (node (lf 123709622509721) (lf 1130522266879852612) (lf 123709622509721) (lf 123709622509721)) (lf 3482023)) (node (node (lf 981871590588432522) (lf 8486466127796380549144) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372703) (lf 9150611998930776129622) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603336999258325028) (lf 91268860657676) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 9150611975841031946284) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486230763019452426) (lf 1130525561656688652) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 131407411994799) (lf 111061815083046) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11610988677) (lf 900825487650652224) (lf 11610988677) (lf 11610988677)) (node (lf 4228243499) (lf 8412580088802280210486) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906933904) (lf 1130534359494672422) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781943) (lf 8191327250706466537534) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147957909) (lf 7084324427007554584600) (lf 12147957909) (lf 12147957909)) (node (lf 1098981675319574692) (lf 8486529200181396406336) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1126021967331803290) (lf 1130534362850115672) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211535)) (node (node (lf 4228112407) (lf 8855464059666025971736) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 1080990369036763238) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175128805) (lf 7453367388276404027404) (lf 16175128805) (lf 16175128805)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 900803493189845003) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 7379562419573154644020) (lf 11208532105) (lf 11208532105)) (node (lf 14027415693) (lf 1130496975025029142) (lf 14027415693) (lf 14027415693)) (node (lf 16175177937) (lf 118758665027626) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302667) (lf 123158725189704) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 8634040096878999814198) (lf 1450033) (lf 1450033)) (node (lf 1531272257321074708) (lf 138000521019440) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 2105589)) (node (node (lf 118209782145171) (lf 8412526029114077249560) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 123159933681736) (lf 135802505322647) (lf 135802505322647)) (node (lf 1004422578034032798) (lf 96766150443016) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277083)) (node (node (lf 12953313433) (lf 8633886968994110799916) (lf 12953313433) (lf 12953313433)) (node (lf 15235375299) (lf 8855473108646722584676) (lf 15235375299) (lf 15235375299)) (node (lf 2040049) (lf 7969930269934786052116) (lf 2040049) (lf 2040049)) (lf 3473749))) (node (node (node (lf 581639) (lf 1053936880133685292) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 9150485879449511854132) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 16442933274) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 118760007204926) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 126458468032614) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 9150611981338590085174) (lf 12953460911) (lf 12953460911)) (node (lf 1108004270019068054) (lf 16443441240) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17248952513)) (node (node (lf 10268893333) (lf 981890282084106264) (lf 10268893333) (lf 10268893333)) (node (lf 12685058221) (lf 9150620998433449492552) (lf 12685058221) (lf 12685058221)) (node (lf 6913024067) (lf 8781532959386884407304) (lf 6913024067) (lf 6913024067)) (lf 3391789)) (node (node (lf 2886000675) (lf 1008911881190506540) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1130496974085505032) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234498218) (lf 855766397270605846) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506533)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 123159933452332) (lf 15369281699) (lf 15369281699)) (node (lf 119311039013061) (lf 1130493675819008012) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856897071) (lf 7969786163542802956324) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155211) (lf 1080962874132037643) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 8855464075059188760628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 1130525563267301412) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 130855843250256) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1117018059967332363) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9150548936441364922432) (lf 12148170899) (lf 12148170899)) (node (lf 123709622395033) (lf 138003205521478) (lf 123709622395033) (lf 123709622395033)) (lf 3178761)) (node (node (lf 10403094669) (lf 123159933288472) (lf 10403094669) (lf 10403094669)) (node (lf 105565935485086) (lf 8855491115348650704982) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369543845) (lf 7969759128750899150860) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 8855491092258906521644) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 1130496974890811412) (lf 13893198019) (lf 13893198019)) (node (lf 1080995317913600174) (lf 130853024677926) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 647185) (lf 123158188351552) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 9150449851752004452406) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 1130507971483648042) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 999906875724578884) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 1008900884731887640) (lf 1237015) (lf 1237015)) (node (lf 1098981675319459988) (lf 8634112159970596012096) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6376054815) (lf 7453115184498247565320) (lf 6376054815) (lf 6376054815)) (lf 3326223)) (node (node (lf 1302679) (lf 9150620972045170425880) (lf 1302679) (lf 1302679)) (node (lf 1153027620231151792) (lf 1117024663613931632) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16712081639) (lf 82473304375316) (lf 16712081639) (lf 16712081639)) (lf 3195211))) (node (node (node (lf 13221568645) (lf 1026904287253135384) (lf 13221568645) (lf 13221568645)) (node (lf 11879620745) (lf 8412580087702768582708) (lf 11879620745) (lf 11879620745)) (node (lf 15906513093) (lf 1130507970141470742) (lf 15906513093) (lf 15906513093)) (node (lf 17248952497) (lf 8781505956480817807402) (lf 17248952497) (lf 17248952497))) (node (node (lf 1433735) (lf 1053952273028038728) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 1035947773277290550) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1130522265537675312) (lf 48934106488855) (lf 48934106488855)) (lf 2007229)) (node (node (lf 7896026202252887867526) (lf 9150395792063801491480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986125593821334) (lf 1080983770759037000) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321425) (lf 111059801817096) (lf 15101321425) (lf 15101321425)) (lf 3227941)) (node (node (lf 1581209) (lf 7379517379178834346028) (lf 1581209) (lf 1581209)) (node (lf 6778560579) (lf 9150666049822886068324) (lf 6778560579) (lf 6778560579)) (node (lf 1925227) (lf 8191048005539336503318) (lf 1925227) (lf 1925227)) (lf 3408215))) (node (node (node (lf 1122313) (lf 819754097288069172) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438154) (lf 8634040095779488186420) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449731147) (lf 137999044624410) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 111063828348996) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 136354072682616) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 8855491097756464660534) (lf 16174686381) (lf 16174686381)) (node (lf 5973401673) (lf 16443621486) (lf 5973401673) (lf 5973401673)) (lf 3187075)) (node (node (lf 14563877015) (lf 8633941001194523066392) (lf 14563877015) (lf 14563877015)) (node (lf 4362592311) (lf 1026940576170016854) (lf 4362592311) (lf 4362592311)) (node (lf 15772459235) (lf 1071931485487415304) (lf 15772459235) (lf 15772459235)) (lf 3211569)) (node (node (lf 12013838499) (lf 8855301941074556616748) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 16845438984) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177963) (lf 972859988790263830) (lf 16175177963) (lf 16175177963)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 1080983768879988780) (lf 12148121765) (lf 12148121765)) (node (lf 119310502109321) (lf 16442818572) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076833871) (lf 114360215797796) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155085) (lf 900819990092513334) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9150620987438333214772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 16443031590) (lf 123709085573321) (lf 123709085573321)) (node (lf 974903) (lf 882809985267433534) (lf 974903) (lf 974903))) (node (node (lf 1677893637) (lf 1117019159478976523) (lf 1677893637) (lf 1677893637)) (node (lf 1482805) (lf 1053962172457893952) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570648) (lf 1130517869235929162) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326217)) (node (node (lf 1548437) (lf 1117012564556840984) (lf 1548437) (lf 1548437)) (node (lf 175926223028272) (lf 128657894621290) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 104463000387596) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 100064618266635) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 7379517383576880857140) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15772246211) (lf 1130507970007253012) (lf 15772246211) (lf 15772246211)) (node (lf 62129856716849) (lf 96768432144426) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647199) (lf 1053947873035026443) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 8486403093894271664182) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1130517867088445482) (lf 14698569923) (lf 14698569923)) (node (lf 16712130777) (lf 8191327254005001420868) (lf 16712130777) (lf 16712130777))) (node (node (lf 47830836387863) (lf 8855211858086892765208) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 9150639008433912496192) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025162959) (lf 7453160220494521352200) (lf 123710025162959) (lf 123710025162959)) (lf 3227927)) (node (node (lf 12819095707) (lf 6715425585324827770924) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 1117018066946818148) (lf 5570601027) (lf 5570601027)) (node (lf 2040039) (lf 104463537258516) (lf 2040039) (lf 2040039)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 1080947480969019403) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 9150449850652492824628) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756332376260) (lf 1130517865746268182) (lf 129756332376260) (lf 129756332376260)) (node (lf 974947) (lf 111062486171696) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 119861129830486) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678124) (lf 1026943872557416502) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151126) (lf 16845881406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640652382)) (node (node (lf 13745439023113) (lf 981884784525885464) (lf 13745439023113) (lf 13745439023113)) (node (lf 3422904347) (lf 1080987069293920328) (lf 3422904347) (lf 3422904347)) (node (lf 17248821465) (lf 130851011411976) (lf 17248821465) (lf 17248821465)) (lf 3260711)) (node (node (lf 1843393) (lf 8412535047308448284716) (lf 1843393) (lf 1843393)) (node (lf 11953940559313576148996) (lf 9150666053121420951658) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630363545428901930) (lf 96767089967126) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3277151))) (node (node (node (lf 9740205143286557491204) (lf 963869285364187188) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 1026940573888315444) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1130525562596212762) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 130855037943876) (lf 2056403) (lf 2056403))) (node (node (lf 1712273) (lf 125359359090788) (lf 1712273) (lf 1712273)) (node (lf 12953460881) (lf 981894682815037504) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 1130514569895690302) (lf 48934106505241) (lf 48934106505241)) (lf 3252619)) (node (node (lf 119307280490633) (lf 981894680130682904) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 1117012568717590614) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 82472767504396) (lf 15504007363) (lf 15504007363)) (lf 3391797)) (node (node (lf 15235113123) (lf 1008916279237083180) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 134699301781512) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 104463939911706) (lf 16175177957) (lf 16175177957)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 29140078338053) (lf 9150485875051465343020) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852101) (lf 1103500665089097736) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941677) (lf 8191210137324945391642) (lf 1941677) (lf 1941677))) (node (node (lf 13490135177) (lf 1026919677798285323) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458380) (lf 1026943872423198772) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 16443015204) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 15972810822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 131956428857456) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8855337980866691924032) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 134703328313412) (lf 66526426767385) (lf 66526426767385)) (lf 3326211)) (node (node (lf 14698143899) (lf 9150485864056349065240) (lf 14698143899) (lf 14698143899)) (node (lf 4228309039) (lf 8486529212276024311894) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 7010501415318493364236) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 1080987067414872108) (lf 15369281669) (lf 15369281669)) (node (lf 14564270217) (lf 1130514566540247052) (lf 14564270217) (lf 14564270217)) (node (lf 132507192090831) (lf 104464745218086) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11611021453) (lf 1116992772206690358) (lf 11611021453) (lf 11611021453)) (node (lf 4228259887) (lf 7896071254737473241142) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1130517866820010022) (lf 15101206673) (lf 15101206673)) (node (lf 16712130775) (lf 999903577189695550) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190675) (lf 1117024658312331376) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347742228) (lf 1053965470992777280) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 1130522267685158992) (lf 120410684874907) (lf 120410684874907)) (lf 3293453)) (node (node (lf 2080595991) (lf 1117015863091724312) (lf 2080595991) (lf 2080595991)) (node (lf 21475369008) (lf 1080989269525135460) (lf 21475369008) (lf 21475369008)) (node (lf 16577847527) (lf 130851279847436) (lf 16577847527) (lf 16577847527)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 864774695634010123) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 8633895980591412068404) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 1130488178931875862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194321) (lf 11409080362) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302673) (lf 1116998270033264704) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1008923976489680950) (lf 16040452263) (lf 16040452263)) (node (lf 729109) (lf 16845766704) (lf 729109) (lf 729109)) (node (lf 2105595) (lf 999917870841004102) (lf 2105595) (lf 2105595))) (node (node (lf 84023517546408279781031942) (lf 7896017195049270280216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 8634040106774604464200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008928926708973726) (lf 91268592222216) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490073)) (node (node (lf 1302681) (lf 1008905284120641580) (lf 1302681) (lf 1302681)) (node (lf 14161584323) (lf 1117021365481701482) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 118757188632596) (lf 2040037) (lf 2040037)) (lf 3342673))) (node (node (node (lf 73735) (lf 119858310512647) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8486403092794760036404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1130494776270176282) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 12751257662) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1117010364392734806) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 8486529194683838267446) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621101266) (lf 16845979722) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 17249018081)) (node (node (lf 10330573011789929414664) (lf 9150404799263056248856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559221) (lf 9150611991234194735176) (lf 12953559221) (lf 12953559221)) (node (lf 7181475939) (lf 882780298453483528) (lf 7181475939) (lf 7181475939)) (lf 3244331)) (node (node (lf 2617548835) (lf 7379562415175108132908) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 1130493675550572552) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962027) (lf 114359276273686) (lf 131407411962027) (lf 131407411962027)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 8634040091381441675308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101460473106039095364) (lf 1130534357481406472) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856929871) (lf 7969759141945038684196) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 221195) (lf 1053941275965161483) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1117015864970772532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252492816) (lf 1130514568150859812) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023543) (lf 130855440597066) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 417811) (lf 8486466149786613104704) (lf 417811) (lf 417811)) (node (lf 136903762043081) (lf 1130534361507938372) (lf 136903762043081) (lf 136903762043081)) (lf 3514795)) (node (node (lf 1269909) (lf 8634040080386325397528) (lf 1269909) (lf 1269909)) (node (lf 864796144030826654) (lf 8634112172065223917654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848296484) (lf 93467883945996) (lf 195719848296484) (lf 195719848296484)) (lf 3440955))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 8634112148975479734316) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328513094792527882) (lf 1130534357749841932) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080995317913796814) (lf 114360350015526) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1417357) (lf 963875882433953856) (lf 1417357) (lf 1417357)) (node (lf 7449468971) (lf 8486367065097252634678) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1130500274902138922) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 8781623061066245931070) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190661) (lf 7379472332187444281368) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319574676) (lf 8634103152771341254720) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1126020317460381850) (lf 1130534363252768862) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244303)) (node (node (lf 6375596055) (lf 9150611964845915668504) (lf 6375596055) (lf 6375596055)) (node (lf 17248559295) (lf 1117019166055792742) (lf 17248559295) (lf 17248559295)) (node (lf 16711999717) (lf 8781532961585907662860) (lf 16711999717) (lf 16711999717)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 963853892201398296) (lf 9463472261) (lf 9463472261)) (node (lf 1368229) (lf 7896071253637961613364) (lf 1368229) (lf 1368229)) (node (lf 15906463941) (lf 1130500273559961622) (lf 15906463941) (lf 15906463941)) (node (lf 16175177905) (lf 122057199960106) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433739) (lf 1026930675263766600) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 8855401025763917086774) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1130514568956166192) (lf 1761367) (lf 1761367)) (lf 2105581)) (node (node (lf 118209782210711) (lf 8486313005409049673752) (lf 118209782210711) (lf 118209782210711)) (node (lf 855784546461073558) (lf 1026940575230492744) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025179345) (lf 104462731952136) (lf 123710025179345) (lf 123710025179345)) (lf 3326235)) (node (node (lf 15100797081) (lf 8855247897879028072492) (lf 15100797081) (lf 15100797081)) (node (lf 1017928978064244931) (lf 9150621013826612281444) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1974473) (lf 8191291198819703324692) (lf 1974473) (lf 1974473)) (lf 3490133))) (node (node (node (lf 1122439) (lf 1080958477897957420) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 1008923976355463220) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449747535) (lf 16845586458) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 122058542137406) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 126458467762187) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 8634112154473037873206) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568621101206) (lf 16846094424) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 17248821441)) (node (node (lf 84122774184073) (lf 1008911879848329240) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548469) (lf 8855491107652069310536) (lf 1548469) (lf 1548469)) (node (lf 6913024035) (lf 909801896486158344) (lf 6913024035) (lf 6913024035)) (lf 3457325)) (node (node (lf 3422871587) (lf 8412580083304722071596) (lf 3422871587) (lf 3422871587)) (node (lf 56630687948871) (lf 1103478674856214536) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234301610) (lf 7969849206241004863510) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 1026940573351444524) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 1130494775330652172) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 104464611000356) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269899) (lf 1116991672695062580) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486564) (lf 9150611980239078457396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448521) (lf 1130534359360454692) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 122060286967896) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1053968763756265483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 123159933616192) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930329) (lf 134705073340486) (lf 136904298930329) (lf 136904298930329)) (lf 3211529)) (node (node (lf 12684845205) (lf 1026940572009267224) (lf 12684845205) (lf 12684845205)) (node (lf 864796144030826654) (lf 9150666042126304673878) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074083391570215076) (lf 96766418878476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 9150638997438796218412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 1130500273425743892) (lf 14698537163) (lf 14698537163)) (node (lf 1080995317645164718) (lf 7969876236634862157862) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385035) (lf 1035933476472012864) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 981894682143948854) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 1130511270018580522) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 1071964470836248644) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238247673875) (lf 8412490000317058220056) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 8855473088855513284672) (lf 1499191) (lf 1499191)) (node (lf 1576312102153994270) (lf 81372987424776) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3195157)) (node (node (lf 1564831) (lf 8855491081263790243864) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 1035953273654001764) (lf 1597507) (lf 1597507)) (node (lf 16175128777) (lf 90169885884436) (lf 16175128777) (lf 16175128777)) (lf 3244363))) (node (node (node (lf 10000375941) (lf 1035911486239457304) (lf 10000375941) (lf 10000375941)) (node (lf 1450149) (lf 8486367063997741006900) (lf 1450149) (lf 1450149)) (node (lf 14027366541) (lf 1130511268676403222) (lf 14027366541) (lf 14027366541)) (node (lf 16174948529) (lf 104465416306736) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695879) (lf 1053952273296474184) (lf 1695879) (lf 1695879)) (node (lf 62125695672337) (lf 1053962171786805302) (lf 62125695672337) (lf 62125695672337)) (node (lf 47834326425623) (lf 1130525564072607792) (lf 47834326425623) (lf 47834326425623)) (lf 1941693)) (node (node (lf 7896026205551489900678) (lf 7084369463003828371480) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974220062870) (lf 1117012567778066504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17248821471) (lf 114358336749576) (lf 17248821471) (lf 17248821471)) (lf 3162407)) (node (node (lf 1843353) (lf 7896026213243641315372) (lf 1843353) (lf 1843353)) (node (lf 6778593349) (lf 8855491124144743727206) (lf 6778593349) (lf 6778593349)) (node (lf 61030076604459) (lf 91269531746326) (lf 61030076604459) (lf 61030076604459)) (lf 3424599))) (node (node (node (lf 9739988966106397196292) (lf 864790088797028363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053936882281627786) (lf 8855401024664405458996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989319) (lf 1130514567479771162) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 114362363281476) (lf 2023635) (lf 2023635))) (node (node (lf 1187977) (lf 136354072559627) (lf 1187977) (lf 1187977)) (node (lf 106114751766673) (lf 9150639002936354357302) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901719) (lf 16846274670) (lf 8120901719) (lf 8120901719)) (lf 3195139)) (node (node (lf 119307280507017) (lf 8855301930079440338968) (lf 119307280507017) (lf 119307280507017)) (node (lf 532543) (lf 1035947775424774230) (lf 532543) (lf 532543)) (node (lf 15369789635) (lf 7969930263337716285448) (lf 15369789635) (lf 15369789635)) (lf 3244337)) (node (node (lf 15235063971) (lf 9150449846254446313516) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1103486371437723656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726117) (lf 8781587010278994346006) (lf 15906726117) (lf 15906726117)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 1117012565899018284) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 16845471756) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 118758262374436) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887652990688889487364) (lf 123157517230134) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 8855491096656953032756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 16845684774) (lf 15101206729) (lf 15101206729)) (node (lf 7986798679) (lf 7674728344649111994430) (lf 7986798679) (lf 7986798679))) (node (node (lf 3556974613) (lf 1117021358502264843) (lf 3556974613) (lf 3556974613)) (node (lf 29140480991253) (lf 1080983770222166080) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117012018962432152) (lf 1130522267282505802) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178765)) (node (node (lf 1548429) (lf 1026943870544150552) (lf 1548429) (lf 1548429)) (node (lf 175926223028272) (lf 131956429504624) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 9395814412) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 105562176487435) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 7896026217641687826484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772377291) (lf 137998641971220) (lf 15772377291) (lf 15772377291)) (node (lf 202317723713616) (lf 7010555475006696325162) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 647215) (lf 1080969472745799744) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8633977046484216512566) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1130522265135022122) (lf 14698569875) (lf 14698569875)) (node (lf 17249018073) (lf 8781623064364780814404) (lf 17249018073) (lf 17249018073))) (node (node (lf 47832447000599) (lf 9150359763266782461976) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579116744491030) (lf 9150666030031676768320) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245099727) (lf 7969669054559328321544) (lf 122610245099727) (lf 122610245099727)) (lf 3277079)) (node (node (lf 14966579355) (lf 7084360466799689891884) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1053968771675144294) (lf 5033746499) (lf 5033746499)) (node (lf 1892553) (lf 107762072190996) (lf 1892553) (lf 1892553)) (lf 3178833))) (node (node (node (lf 13221666949) (lf 1080947482781679640) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 7896107282434980642868) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 1130522263792844822) (lf 114362766885004) (lf 114362766885004)) (node (lf 974931) (lf 114361021104176) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 123159664713814) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 1035951071812173878) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511405016791359471638) (lf 16443277380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 210014640652350)) (node (node (lf 48929945346069) (lf 1008906382290108440) (lf 48929945346069) (lf 48929945346069)) (node (lf 172627486720042) (lf 1117015866312949832) (lf 172627486720042) (lf 172627486720042)) (node (lf 17248821457) (lf 7231979435594699227144) (lf 17248821457) (lf 17248821457)) (lf 3309863)) (node (node (lf 15101075609) (lf 8486322023603420708908) (lf 15101075609) (lf 15101075609)) (node (lf 13490495683) (lf 1103458883646619656) (lf 13490495683) (lf 13490495683)) (node (lf 1630361895557480490) (lf 104463671476246) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3318163))) (node (node (node (lf 9740205143287027277830) (lf 963869282075574283) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 1035947773143072820) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1130534358689366042) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 13556596806) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 126458870685798) (lf 14027202705) (lf 14027202705)) (node (lf 16174817457) (lf 1008916280579260480) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 1130517868430622782) (lf 66526426882073) (lf 66526426882073)) (lf 3260675)) (node (node (lf 14563877001) (lf 1008916277894905880) (lf 14563877001) (lf 14563877001)) (node (lf 4228309039) (lf 1035951073959657558) (lf 4228309039) (lf 4228309039)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (lf 3424565)) (node (node (lf 8338730055520019054755) (lf 8412616112101741101100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 137997836664840) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974509) (lf 10335338522) (lf 1974509) (lf 1974509)) (lf 3539307))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 1008923975818592300) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 1130522262853320712) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 91270471270436) (lf 1957999) (lf 1957999))) (node (node (lf 7379382255801213173892) (lf 1035926877187244043) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351104630041640972) (lf 1035951071677956148) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1071978771065200842) (lf 16845668388) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2040053) (lf 114362765934666) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 136354475335800) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 9150485886046581620800) (lf 434227) (lf 434227)) (node (lf 123709622509769) (lf 1130517868833275972) (lf 123709622509769) (lf 123709622509769)) (lf 3350935)) (node (node (lf 14698111123) (lf 1008923974476415000) (lf 14698111123) (lf 14698111123)) (node (lf 4228309023) (lf 8634103164865969160278) (lf 4228309023) (lf 4228309023)) (node (lf 195719848542276) (lf 7453223273088327909388) (lf 195719848542276) (lf 195719848542276)) (lf 3522871))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 1117015864433901612) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882211803272) (lf 1130517865075179532) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507192090799) (lf 107763280150566) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988677) (lf 1116992772475125814) (lf 11610988677) (lf 11610988677)) (node (lf 7449485359) (lf 981890284097372214) (lf 7449485359) (lf 7449485359)) (node (lf 16174948497) (lf 1130522264866586662) (lf 16174948497) (lf 16174948497)) (node (lf 16712130743) (lf 7969903271426765963326) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925139) (lf 6641602569237720039448) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1080987068757049408) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868874) (lf 1130525566220091472) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3326221)) (node (node (lf 4228112411) (lf 8486529178191163850776) (lf 4228112411) (lf 4228112411)) (node (lf 12953575613) (lf 1117018066544164964) (lf 12953575613) (lf 12953575613)) (node (lf 16040911015) (lf 7453340366678639755276) (lf 16040911015) (lf 16040911015)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 900803493189844999) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8855256909476329340980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027415749) (lf 1130493676490096662) (lf 14027415749) (lf 14027415749)) (node (lf 16175194289) (lf 111062083518506) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433745) (lf 963880277192015879) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8412679167994082541622) (lf 16040583343) (lf 16040583343)) (node (lf 5973254165) (lf 1130507971886301232) (lf 5973254165) (lf 5973254165)) (node (lf 2056429) (lf 1071975465952673862) (lf 2056429) (lf 2056429))) (node (node (lf 100615582834835) (lf 981883685014241304) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841239) (lf 8855401035659521736776) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 7969741112153366380552) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195163)) (node (node (lf 1581215) (lf 8412526040109193527340) (lf 1581215) (lf 1581215)) (node (lf 15235326147) (lf 1117024664016584816) (lf 15235326147) (lf 15235326147)) (node (lf 1876169) (lf 122055723565076) (lf 1876169) (lf 1876169)) (lf 3375445))) (node (node (node (lf 188423) (lf 1035922479140667403) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 8633977045384704884788) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 1130496975293464602) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 111063425695806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 15034171527) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 8634103147273783115830) (lf 106114751783085) (lf 106114751783085)) (node (lf 999917878962176150) (lf 16443375696) (lf 999917878962176150) (lf 999917878962176150)) (lf 17249018049)) (node (node (lf 1261056275853262856) (lf 7379562404179991855128) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953559213) (lf 8634112164368642523208) (lf 12953559213) (lf 12953559213)) (node (lf 6778806307) (lf 7674728314962298044424) (lf 6778806307) (lf 6778806307)) (lf 3309867)) (node (node (lf 2885984291) (lf 7896071249239915102252) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 1103473177297993736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411765419) (lf 118757322850326) (lf 131407411765419) (lf 131407411765419)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 8855401020266358947884) (lf 11611185315) (lf 11611185315)) (node (lf 12101460469257547055112) (lf 1130485979237498892) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584211047) (lf 96768029491236) (lf 7584211047) (lf 7584211047))) (node (node (lf 352267) (lf 1053941278180196404) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 8486529193584326639668) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716465226540187664) (lf 1130517866685792292) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 991351) (lf 118761215164496) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 1080989264223535204) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 8634040102376557953088) (lf 12282405043) (lf 12282405043)) (node (lf 119311441666201) (lf 138002265882694) (lf 119311441666201) (lf 119311441666201)) (lf 3547567)) (node (node (lf 1269901) (lf 8855401009271242670104) (lf 1269901) (lf 1269901)) (node (lf 105565935550638) (lf 8855473100950141190230) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789637) (lf 7010528436916257636364) (lf 15369789637) (lf 15369789637)) (lf 3473723))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 8855473077860397006892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486246156383641610) (lf 1130485979774369812) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1080995317913796782) (lf 118758396592166) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 139271) (lf 119859652853767) (lf 139271) (lf 139271)) (node (lf 4228243495) (lf 8633941017687197483062) (lf 4228243495) (lf 4228243495)) (node (lf 712787) (lf 16443064362) (lf 712787) (lf 712787)) (node (lf 1117028512710705334) (lf 936856480001867844) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147925125) (lf 7895981166252251250712) (lf 12147925125) (lf 12147925125)) (node (lf 1098977826827436180) (lf 8855464081656258527296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 5682227753418909384712) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 6375858207) (lf 8634112137980363456536) (lf 6375858207) (lf 6375858207)) (node (lf 12953559217) (lf 1080992568060018794) (lf 12953559217) (lf 12953559217)) (node (lf 15504023753) (lf 909804095509413900) (lf 15504023753) (lf 15504023753)) (lf 3457353))) (node (node (node (lf 10000343173) (lf 123155503964184) (lf 10000343173) (lf 10000343173)) (node (lf 1450151) (lf 981890283963154484) (lf 1450151) (lf 1450151)) (node (lf 13624713357) (lf 16442900502) (lf 13624713357) (lf 13624713357)) (node (lf 132507057660081) (lf 130853293113386) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695883) (lf 1026930675532202056) (lf 1695883) (lf 1695883)) (node (lf 62125695688749) (lf 9150548930943806783542) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1103496269726875696) (lf 52232775721031) (lf 52232775721031)) (lf 2105533)) (node (node (lf 6715326495144419672198) (lf 8633886957998994522136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220161190) (lf 1035947774485250120) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321433) (lf 107761266884616) (lf 15101321433) (lf 15101321433)) (lf 3178789)) (node (node (lf 15101075615) (lf 9150395803058917769260) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 8855491123045232099428) (lf 1613893) (lf 1613893)) (node (lf 2040009) (lf 8191327227616722354196) (lf 2040009) (lf 2040009)) (lf 3539285))) (node (node (node (lf 1237127) (lf 1116987273641295883) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 8412679166894570913844) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1130507970409906202) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 130854635290686) (lf 2007219) (lf 2007219))) (node (node (lf 1187981) (lf 126458468065382) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 8855473083357955145782) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951382) (lf 16443490398) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1157561459784024256)) (node (node (lf 119307280507029) (lf 8412580072309605793816) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548461) (lf 9150639012831959007304) (lf 1548461) (lf 1548461)) (node (lf 7181459523) (lf 936823494653034504) (lf 7181459523) (lf 7181459523)) (lf 3522861)) (node (node (lf 3422904355) (lf 8486367059599694495788) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 1130500272620437512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224435015574619766954) (lf 8191210135125922136086) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3359079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1035947772606201900) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 1130496974353940492) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584210991) (lf 11006427172) (lf 7584210991) (lf 7584210991))) (node (node (lf 1400971) (lf 1116991671687872523) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 8634112153373526245428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206735) (lf 1130496976098770982) (lf 15101206735) (lf 15101206735)) (node (lf 974951) (lf 130856380121176) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 1080990361923141643) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1026940574693621824) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570696) (lf 138003608223814) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227913)) (node (node (lf 12684845197) (lf 1035947771264024600) (lf 12684845197) (lf 12684845197)) (node (lf 105015575691422) (lf 125359359737956) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 7010555458514021908492) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772278987) (lf 16442884116) (lf 15772278987) (lf 15772278987)) (node (lf 1076488969238724782) (lf 1071947978161831974) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 253959) (lf 1035933474257109003) (lf 253959) (lf 253959)) (node (lf 11879702695) (lf 1008916279908171830) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 138000118366250) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 7969930296323065118788) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47830433718291) (lf 8486276976612030644248) (lf 47830433718291) (lf 47830433718291)) (node (lf 30239992635415) (lf 9150620994035402981440) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195735) (lf 7453151213295266594824) (lf 123710025195735) (lf 123710025195735)) (lf 3162391)) (node (node (lf 1826975) (lf 9150638986443679940632) (lf 1826975) (lf 1826975)) (node (lf 4765294659) (lf 1053967672163516516) (lf 4765294659) (lf 4765294659)) (node (lf 1974503) (lf 91269397528596) (lf 1974503) (lf 1974503)) (lf 3260747))) (node (node (node (lf 11074117765) (lf 1035911486507892760) (lf 11074117765) (lf 11074117765)) (node (lf 1351817) (lf 8633941016587685855284) (lf 1351817) (lf 1351817)) (node (lf 15906513037) (lf 137998776188950) (lf 15906513037) (lf 15906513037)) (node (lf 141303419117745) (lf 107763951239216) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1433759) (lf 1080973870792310856) (lf 1433759) (lf 1433759)) (node (lf 62126769446929) (lf 1080983769551077430) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 1130534360165761072) (lf 52232641372183) (lf 52232641372183)) (lf 1153058959936815292)) (node (node (lf 7896026205551422750854) (lf 7379517368183718068248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 1026943873765376072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441489) (lf 118756383326216) (lf 141302345441489) (lf 141302345441489)) (lf 3211559)) (node (node (lf 1581201) (lf 981884785868062764) (lf 1581201) (lf 1581201)) (node (lf 55530236715013) (lf 9150639029324633423974) (lf 55530236715013) (lf 55530236715013)) (node (lf 1630363545429098570) (lf 8781397859094644441110) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3490135))) (node (node (node (lf 79791760533807327459983364) (lf 900818890580885556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981793255562) (lf 9150548929844295155764) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731143) (lf 1130517866014703642) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 118760409858116) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 136354072715384) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607917) (lf 9150666024534118629430) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401625) (lf 1130511271360757822) (lf 5973401625) (lf 5973401625)) (lf 3219847)) (node (node (lf 10268876937) (lf 9150449835259330035736) (lf 10268876937) (lf 10268876937)) (node (lf 35738356211743) (lf 1053962173934288982) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 8781623031379431981064) (lf 15369789603) (lf 15369789603)) (lf 3309873)) (node (node (lf 11476983971) (lf 7896107278036934131756) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1130507969201946632) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 8781623039076013375510) (lf 1941739) (lf 1941739)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 1026943871886327852) (lf 15369347237) (lf 15369347237)) (node (lf 14564335817) (lf 1130507969470382092) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 8781505953182282924068) (lf 7449927759) (lf 7449927759))) (node (node (lf 1206973497100812292) (lf 123157517262902) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1433647) (lf 9150639001836842729524) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1130507971215212582) (lf 16174948553) (lf 16174948553)) (node (lf 7986798647) (lf 7969876249829001691198) (lf 7986798647) (lf 7986798647))) (node (node (lf 3556941829) (lf 1117021359777448042) (lf 3556941829) (lf 3556941829)) (node (lf 169328347856932) (lf 1117012567241195584) (lf 169328347856932) (lf 169328347856932)) (node (lf 9150593986187843141784) (lf 1130525565817438282) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195149)) (node (node (lf 12684796045) (lf 1035951069798907928) (lf 12684796045) (lf 12684796045)) (node (lf 21475369022) (lf 136354476015736) (lf 21475369022) (lf 21475369022)) (node (lf 13208400238163494748198) (lf 111060070252556) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 117656804573195) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 981884786404933684) (lf 12282290339) (lf 12282290339)) (node (lf 129206509461699) (lf 1130514567077117972) (lf 129206509461699) (lf 129206509461699)) (node (lf 202317723713584) (lf 7969786166841337839658) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8855337975369133785142) (lf 12819226795) (lf 12819226795)) (node (lf 680005) (lf 1130525563669954602) (lf 680005) (lf 680005)) (node (lf 1153058410315284696) (lf 972891874627551302) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84022336846697872777953286) (lf 6715425574329711493144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 1008923977697640520) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245099679) (lf 8781325793804024987656) (lf 122610245099679) (lf 122610245099679)) (lf 3293463)) (node (node (lf 12819095703) (lf 7379508371979579588652) (lf 12819095703) (lf 12819095703)) (node (lf 5570650179) (lf 1080990369439416422) (lf 5570650179) (lf 5570650179)) (node (lf 16712081637) (lf 9932685332) (lf 16712081637) (lf 16712081637)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 1116976279532273688) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 981894682009731124) (lf 58827026571307) (lf 58827026571307)) (node (lf 129756332376204) (lf 1130525562327777302) (lf 129756332376204) (lf 129756332376204)) (node (lf 974899) (lf 118759067680816) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 123159664746582) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 1053965470321688630) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441748119) (lf 2007110) (lf 119311441748119) (lf 119311441748119)) (lf 210014640521278)) (node (node (lf 48929945346057) (lf 8412535036313332006936) (lf 48929945346057) (lf 48929945346057)) (node (lf 172627486720026) (lf 8486529204579442917448) (lf 172627486720026) (lf 172627486720026)) (node (lf 1153045214564909264) (lf 855758700689211400) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3326247)) (node (node (lf 15101075601) (lf 8633895976193365557292) (lf 15101075601) (lf 15101075601)) (node (lf 15369543875) (lf 1130480481410842632) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164155175485482) (lf 107762206408726) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3342687))) (node (node (node (lf 10268778629) (lf 119858847449099) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 1053962171652587572) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1130494776941264932) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 13959299142) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 126458870415371) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 8412616123096857378880) (lf 16174686353) (lf 16174686353)) (node (lf 8120901705) (lf 1130525565012131902) (lf 8120901705) (lf 8120901705)) (lf 3285391)) (node (node (lf 972861642219094152) (lf 8486403077401597247512) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516151) (lf 1053965472469172310) (lf 516151) (lf 516151)) (node (lf 15772442819) (lf 7674539165976971395084) (lf 15772442819) (lf 15772442819)) (lf 3473717)) (node (node (lf 1351717) (lf 8486403088396713525292) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1103492968507588616) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177901) (lf 111061009776666) (lf 16175177901) (lf 16175177901)) (lf 3162479))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 8412679162496524402732) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 1103503963624030216) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929895) (lf 93469494558756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1138699) (lf 1053941275965161479) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1053965470187470900) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1130507971080994852) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 118760812511306) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 1035953265466703883) (lf 10403094675) (lf 10403094675)) (node (lf 450611) (lf 981902379396546624) (lf 450611) (lf 450611)) (node (lf 136904298930391) (lf 1103500669115629636) (lf 136904298930391) (lf 136904298930391)) (lf 3449251)) (node (node (lf 120407194820755) (lf 8412679151501408124952) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372719) (lf 8855464093750886432854) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848542244) (lf 7969732107153134878732) (lf 195719848542244) (lf 195719848542244)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 8855464070661142249516) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1103500665357533196) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 11140644902) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155205) (lf 900825483422728199) (lf 1155205) (lf 1155205)) (node (lf 3154468903) (lf 1008911881861595190) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 1130525563401519142) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 7969930293024530235454) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876933) (lf 6715389545532692463640) (lf 10268876933) (lf 10268876933)) (node (lf 103915996881045) (lf 1117015865776078912) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331868826) (lf 1130534362313244752) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162383)) (node (node (lf 6375596059) (lf 8634103130781108699160) (lf 6375596059) (lf 6375596059)) (node (lf 12953575601) (lf 1053968771272491110) (lf 12953575601) (lf 12953575601)) (node (lf 1108016365720846502) (lf 8781505939988143390732) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 900803497418096664) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 9150404814656219037748) (lf 11879637157) (lf 11879637157)) (node (lf 15906513099) (lf 1130494776001740822) (lf 15906513099) (lf 15906513099)) (node (lf 132507191877809) (lf 114360618450986) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695889) (lf 963880277192015883) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 8486466144289054965814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 565269) (lf 134701986136112) (lf 565269) (lf 565269)) (node (lf 2056381) (lf 8191327260602071187536) (lf 2056381) (lf 2056381))) (node (node (lf 118209782161559) (lf 1008905282778464280) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 9150548940839411433544) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926440472734) (lf 93467615510536) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244315)) (node (node (lf 1843359) (lf 8486313016404165951532) (lf 1843359) (lf 1843359)) (node (lf 14161633475) (lf 8634112179761805312100) (lf 14161633475) (lf 14161633475)) (node (lf 16712081609) (lf 130851816718356) (lf 16712081609) (lf 16712081609)) (lf 3391829))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 8855337974269622157364) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 1130500273828397082) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 114361960628286) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 15034171531) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 8855464076158700388406) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 16846028880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248952545)) (node (node (lf 1261056275853246472) (lf 7896071238244798824472) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1581245) (lf 8855473093253559795784) (lf 1581245) (lf 1581245)) (node (lf 7181492323) (lf 7969876220142187741192) (lf 7181492323) (lf 7181492323)) (lf 3375405)) (node (node (lf 3422855203) (lf 981890283426283564) (lf 3422855203) (lf 3422855203)) (node (lf 56630151028807) (lf 1130494775062216712) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234498250) (lf 130851950936086) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 9150548925446248644652) (lf 12148056227) (lf 12148056227)) (node (lf 12101460473106039095304) (lf 1130488178260787212) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129856897103) (lf 7010555471708161441828) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 614411) (lf 1080962874132037639) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 8634103146174271488052) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513271052884099088) (lf 1103500666968145956) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147495) (lf 122059750096976) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1117018059967332359) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 8855401031261475225664) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930377) (lf 138002668585030) (lf 136904298930377) (lf 136904298930377)) (lf 3383707)) (node (node (lf 1548443) (lf 9150548914451132366872) (lf 1548443) (lf 1548443)) (node (lf 105565935550622) (lf 9150621006130030886998) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676933) (lf 7231889365801174908940) (lf 15906676933) (lf 15906676933)) (lf 3522875))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 9150620983040286703660) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 1130494775867523092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 122056931524646) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 253969) (lf 123158188318784) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 8855301946572114755638) (lf 7449468967) (lf 7449468967)) (node (lf 680003) (lf 16845717546) (lf 680003) (lf 680003)) (node (lf 2039929) (lf 972885277557702724) (lf 2039929) (lf 2039929))) (node (node (lf 810731505810817156) (lf 981879286967664664) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 9150611986836148224064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054863) (lf 76974940848136) (lf 6376054863) (lf 6376054863)) (lf 3293455)) (node (node (lf 1302683) (lf 8855473066865280729112) (lf 1302683) (lf 1302683)) (node (lf 17248559281) (lf 1117021365079048298) (lf 17248559281) (lf 17248559281)) (node (lf 1892581) (lf 999876089399001100) (lf 1892581) (lf 1892581)) (lf 3162443))) (node (node (node (lf 11074084997) (lf 1026904284635267083) (lf 11074084997) (lf 11074084997)) (node (lf 1368201) (lf 1008911881727377460) (lf 1368201) (lf 1368201)) (node (lf 15906463885) (lf 16845553686) (lf 15906463885) (lf 15906463885)) (node (lf 17248952529) (lf 7969849217236121141290) (lf 17248952529) (lf 17248952529))) (node (node (lf 1302663) (lf 1035937874518523976) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 123159933534262) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 1130517867491098672) (lf 52232775720983) (lf 52232775720983)) (lf 2007277)) (node (node (lf 7895918115861830975622) (lf 8855247886883911794712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974220161174) (lf 1053962172994764872) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 141302345490641) (lf 9127378952) (lf 141302345490641) (lf 141302345490641)) (lf 3195173)) (node (node (lf 1253521) (lf 7084369473998944649260) (lf 1253521) (lf 1253521)) (node (lf 4899512387) (lf 9150639028225121796196) (lf 4899512387) (lf 4899512387)) (node (lf 1117024664420122824) (lf 7010456384819777716246) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3359063))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 8486466143189543338036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 1130511268944838682) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 13153910852) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 128657491320938) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 9150620988537844842550) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 16846143582) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 10268893321) (lf 8486367048604578218008) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 9150666034429723279432) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 972852292208869384) (lf 15504023779) (lf 15504023779)) (lf 3178801)) (node (node (lf 11476967587) (lf 8633941012189639344172) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 16442785800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444022773874507946) (lf 8781532967083465801750) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 1053962171115716652) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 1130500272888872972) (lf 14564270277) (lf 14564270277)) (node (lf 7449960551) (lf 111061680865316) (lf 7449960551) (lf 7449960551))) (node (node (lf 1663115) (lf 1116991672963498036) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 8855473082258443518004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948559) (lf 1130500274633703462) (lf 16174948559) (lf 16174948559)) (node (lf 974935) (lf 130856782774366) (lf 974935) (lf 974935))) (node (node (lf 29138736029715) (lf 1117019160485757030) (lf 29138736029715) (lf 29138736029715)) (node (lf 819754100241744018) (lf 1035947773948379200) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1008925627905540248) (lf 138004682096710) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293449)) (node (node (lf 1220749) (lf 1080983767537811480) (lf 1220749) (lf 1220749)) (node (lf 1581121) (lf 126458871365734) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 7969786150348663422988) (lf 61029808136231) (lf 61029808136231)) (lf 3440961))) (node (node (node (lf 872488965) (lf 83571943604235) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 7084369478396991160372) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698504387) (lf 16845537300) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 7969930279830390702118) (lf 1974385) (lf 1974385))) (node (node (lf 385055) (lf 1053947873035026439) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8412616117599299239990) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 1130514568553513002) (lf 14430134419) (lf 14430134419)) (node (lf 25233924184) (lf 8191291225207982391364) (lf 25233924184) (lf 25233924184))) (node (node (lf 30238650343447) (lf 8633850929201975492632) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 8855491103254022799424) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 82472499068936) (lf 123710025195727) (lf 123710025195727)) (lf 3211543)) (node (node (lf 10671579287) (lf 9150666008041444212760) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1080989269927788644) (lf 5033730115) (lf 5033730115)) (node (lf 16711999689) (lf 96766955749396) (lf 16711999689) (lf 16711999689)) (lf 3293515))) (node (node (node (lf 13221601413) (lf 1053925885017407512) (lf 13221601413) (lf 13221601413)) (node (lf 1450121) (lf 8855301945472603127860) (lf 1450121) (lf 1450121)) (node (lf 15906414733) (lf 1130514567211335702) (lf 15906414733) (lf 15906414733)) (node (lf 9445818464107209818288) (lf 11811733552) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 1117012566570106934) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 16443228222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7449862207)) (node (node (lf 1253401) (lf 7896026202248525037592) (lf 1253401) (lf 1253401)) (node (lf 4228210715) (lf 1053965471529648200) (lf 4228210715) (lf 4228210715)) (node (lf 15101272273) (lf 122054918258696) (lf 15101272273) (lf 15101272273)) (lf 3227943)) (node (node (lf 1843345) (lf 1008906383632285740) (lf 1843345) (lf 1843345)) (node (lf 6778560517) (lf 9150666050922397696102) (lf 6778560517) (lf 6778560517)) (node (lf 1630363545429098538) (lf 93468555034646) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3211615))) (node (node (node (lf 9740205138888510980100) (lf 900818886352863243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 123159933517876) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1130522264061280282) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 122058944790596) (lf 2056419) (lf 2056419))) (node (node (lf 1450129) (lf 125359359058020) (lf 1450129) (lf 1450129)) (node (lf 132503030833297) (lf 7896107289032050409536) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882121) (lf 138001460543550) (lf 66526426882121) (lf 66526426882121)) (lf 3227907)) (node (node (lf 14563877013) (lf 7896107267041817853976) (lf 14563877013) (lf 14563877013)) (node (lf 4362592311) (lf 1080983771698561110) (lf 4362592311) (lf 4362592311)) (node (lf 15772475619) (lf 81373255860236) (lf 15772475619) (lf 15772475619)) (lf 3375413)) (node (node (lf 12013887651) (lf 981894681472860204) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1103489669972656136) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 91269800181786) (lf 15906726061) (lf 15906726061)) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 1035951071141085228) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013001) (lf 134699570216972) (lf 119311039013001) (lf 119311039013001)) (node (lf 110620845065368920025317422) (lf 93469628776486) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887652990688889487364) (lf 1080963973643681799) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 9150666023434607001652) (lf 3288719403) (lf 3288719403)) (node (lf 14027399313) (lf 137999849930790) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 936853181466984510) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 1117024658043895920) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347856916) (lf 1026943873228505152) (lf 169328347856916) (lf 169328347856916)) (node (lf 1117015867454455960) (lf 1130534361910591562) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3244301)) (node (node (lf 103364428988556) (lf 1053965468308422680) (lf 103364428988556) (lf 103364428988556)) (node (lf 175926223028272) (lf 1035953273251348580) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012120989734) (lf 114358605185036) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 774702701744422923) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 1008906384169156660) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 1130517865612050452) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723467824) (lf 104465013653546) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187979) (lf 1116998269764829248) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 679957) (lf 1130534359763107882) (lf 679957) (lf 679957)) (node (lf 2056427) (lf 999913472794427462) (lf 2056427) (lf 2056427))) (node (node (lf 84023517438318590189256710) (lf 7084360455804573614104) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 8412679177889687191624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926708973774) (lf 84671522357256) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326231)) (node (node (lf 14966579351) (lf 7896017206044386557996) (lf 14966579351) (lf 14966579351)) (node (lf 6644392003) (lf 1117019166458445926) (lf 6644392003) (lf 6644392003)) (node (lf 16175112393) (lf 111060607123476) (lf 16175112393) (lf 16175112393)) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 810742494416699403) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181017131) (lf 1008916279773954100) (lf 7181017131) (lf 7181017131)) (node (lf 129755929673868) (lf 1130534358420930582) (lf 129755929673868) (lf 129755929673868)) (node (lf 811091) (lf 130853695766576) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1035945571099918422) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 1080987068085960758) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610110881943) (lf 2056262) (lf 122610110881943) (lf 122610110881943)) (lf 210014103650366)) (node (node (lf 48929945329673) (lf 8633895965198249279512) (lf 48929945329673) (lf 48929945329673)) (node (lf 172627486654490) (lf 8634103157169387765832) (lf 172627486654490) (lf 172627486654490)) (node (lf 1859683) (lf 7674701293364533772296) (lf 1859683) (lf 1859683)) (lf 3162411)) (node (node (lf 1008911880251703440) (lf 8855256905078282829868) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 15369576645) (lf 1130485978969063432) (lf 15369576645) (lf 15369576645)) (node (lf 131407546245347) (lf 10066903062) (lf 131407546245347) (lf 131407546245347)) (lf 3514795))) (node (node (node (lf 13490004101) (lf 123157383012404) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 1080983769416859700) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1130496975964553252) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 14496235590) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 126458870718566) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 8486403099391829803072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973286937) (lf 1103512763341062206) (lf 5973286937) (lf 5973286937)) (lf 3293443)) (node (node (lf 1269787) (lf 8633977029991542095896) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1080987070233444438) (lf 516143) (lf 516143)) (node (lf 15772442787) (lf 7969687071156861091852) (lf 15772442787) (lf 15772442787)) (lf 3522869)) (node (node (lf 29140078338083) (lf 8633977040986658373676) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 1130514566271811592) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941733) (lf 114359544709146) (lf 1941733) (lf 1941733)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p35107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9435f86790cde18e46878cb908ea0af42118fe304ea138c016814e9fe30fd421084149fdf1d6c3ed87a8882b02347f6866f0cee169c15286c50d86195c20a8fef1a0a1d4c3ab86f10df21dbc3958ff10c72343c63a8d2508ea069c05e4ff18d7e2f4c12f82da9fdf023415286bf1946318c653846b0c72069c5e980bd04be1cbc7e182da9fdb019c0348c9e882b0a9436084151fd318e45d444158d82328c6878d0508ea3fb2056c0eb01220fd443381bd19e6330c15286c1015a02c407484151fd210846518d0f1a0a3fb63ad87010f520fbc1f883bb099634647f5c47f0a913fa63608ee71fc706f40368cb91946343c15e839501b60ccc23f82391a321d6c1dd87010f520fba20ac0e9015a012c04882a50d7e348c7f18415084232e465182bd1fcf08d47f2c1e104e93f8e2108d249a4733bc05682a5082a326c682c1e90469105607480b1015a1d6c38087a919be0fd41f783f1076a13346828415083e3422682cd050832348a7f0c3bb07dd3f7e21080849fb3174c2164f69877613541f94c8d805a09d2642c0670d7e08cc7b681e119560af413a486981263da2433ccf3058232147cd8fdf10d206841c88395068e09046618397034202bc155808d00de1b0460d827b10ce0b5c3b787710de21bd43af871d191a3b9c07c8fc101b6062c23c809b000a00fc13185d31879323636286c30cae28c431c824b1fb23232518c6bf145a185c518486999e63f7c6428f9b058201bc0d98391072a0d1c1208cc318360e5c360827b1f76118c235847710ce036c07c81dd0a8a3492433c6bf10d2185c4334fbb811a09ec0708fba9fbf32147cd8f83195d3f7607e81031f1e31927edc073000604f216ec2dd01793f6607080411faf026c16b8fd58e3a3f4e41287709fa3025c7e7c47901b53f1e7e380bc9f9b204c39c4fcb8e723f26409872a9f8f1cb47e2cf03027932161258c8485bb1cbc16e8fc38e021dd27e0cfbf18f206ac6214fbf8346069c62e4fbd800e0fba7ddc2a51ece01940348c549f73022c0468c649f6703a40728c00990b0b040488fb100de33cc33d86791f6606cc1c88395072e0d1c07680db031a065c0898c85195e313c6618c6b0556068c04584630cf219dc0328f6701d203946738bf1009611e40f98453079532166618c8504f232ba39ac8230e693ede03980bd1ec33d843884fb589aa050a3a4c7ff0e913ece160823d1ebd3ec635f81f504e93ebe2ca83f29f5b0ccc1cb8fa29f573c2c16b4fa98542019c05e8f670e560e5c37c838d0eae0ccc1194fa79eda0e5c199838c9f0f3e1c3a94fa5834604f27d1c2d71e1608ca7d0c8230ea53e7e7c98f9a9f3b20943a24f9b8d8e1b1435f8f99852e0a6c04a82bd1f2f07bc13a4f7783661b042a48f770a7d3e5641187a08f6b060405e87450dfb2094394400983021d143a486f50dfa1ca43da80bd001210a27c9c1b3056e0e9c1c84f7b9ef61cba7adc67b0cde01b403783511eb53e46378871100e53e3e0dc8f509f1b04140a64f8b827a01cc7c4c7351f0f208c3884733904a1cca7c2c82b10193e0e35f8f71812a3dc27c0cee71a4d3bfe04b8efe9eff06346154f7d8e7a07a47bdc2331ef31c043ad4f7781b207641c84f75905a1fd641387f49ee71d6c05e87010e5d3da63608f689ee30af41384f6f9dce34aa05ac0b7016a3db60f482329ed707642a24f69821a06227b3c2d71ecb02f47b1c76f1ec3208c3934f5f83660e527aec4731a2d3d6e06780d107293d660618f57818a0e52403c8310c7a1c2638488069eab1a3438786da9ea708847864f518d823b5e0498188871f1a3476b438d871e03541c64f4f8d7e0b1431a878581ae0e42386c70d0f093cae79587869e9b3cc4387c70f10513d2e0a383509e9302842304f478d1e1ac27a2c68d0db93c8e79187869e870c147a0c6b5063e3cfe40b8779904e1de279bc6891e6d1c1e40c87070f2e0e6a387c70f102a1ad279ec2c907353cee1b586d49e731a6c1f484d69e6f0c341954f258d4a3c9279ac68d0d693cce38787929e631a6436e4f2f873a0cfc3c9878190561e023bdc77b073a1c1c3cb4f2d90523cae41587769e530c0c18f4f2782760cfa792c6e50d7b1a1435e4811902219923a1c1670e171c2c3a14f23905620523e7c82b0f9d3c8640d877a9e3f00b401785809e3b07e415f826e9e3719dc3348ede9e330af41364f1785aa0e8a78ac5f508761162789c82910562002788c6991e1f0ddc19e4f0d8d120d8c1944f0b8ea63c26411876e9e0f0d9436a4f0580d603cc0ba80849e071ffc39d4f01836a15120f9c0cd01a600ca0f8c1f103e61a0a77fc47f088500061fe80009dfb01ac07c817b083e021277dc48301b53be623d8541836a150220cc0f300d605ec20c80849def05dc28f4ef58aa23bce23d84a89de303dc17f400188ce001c00084cd07da3bbe2458eed8f423bae41187ba89d70ae431944e589d619cc2724ee98ab61b522a1c54f0da914fe2a180d70a7d3b9e0da855108f61512772c06b01ea105404242178456085c0194ee386da1b52770c6790cd63b7e1b386d49dbb0afc1384edb83ea09b276cc6b30b0e1f8e40b84a7904e1f8a24cc499094e036a76bc6b30db6205476ac82b10513b4e34884fb0d692dfe2798b7e9da31a4c35a4ecf8cba0c72766c2d10c7d3b2e183837106b53b260fa82bb0489) (ReplayFast.packedGroup 6 0x32e4048886b88fa036a3e0c29f054232523bacfed10d20b5c3b988130eae1dd43e08f6d19351f067f68c950466078c12a8c7e8eeb0b5c3b988130eae1c547f68fb90d7e1dd411c8f6d046616545f48cb5000a18b403b864307fe32e23bac2d70eea1f6c3e08fed0d7e318c64f8be710d618dc318846309063d9c0d38ca690d73f7465180f90c8611f443580da9fbb119c7d9c3ff09212f7e241854485b30b2405682c50d7e406c1cb81b3072a0ccc12083470c5a18d431b86430906092c1278fb305b20b843b988130dee1ce47da829f17bd3ed60328cbd196a3f740d58fb497bf019416286bf0c6a120c240808d1f8a3f040d58f8f1a2a30246488d1d01fa079401d83bb00290b667d98c49053e0b6462c8c550ee631145ef83ff00d2204c01d871500ed406e1c682411e9d405e2398c9ea02b041c7c7500d8c6a16d43184fc58d7e18b431a863708c60b72629c305203518767e280670e5a1d6405e861d04751d8613180bd0dfa1d82608cc53182230527d4c095057a1afc138827504ee07847d44fbb882a3db27acc8130ead338e6248c3117d2316e0ac813c98a709fc13d8c7e9837204c38a47b580ce405a380c5d319411be603280bd1f96050a378c6c10e0102b64338cf3198602b43da86f90de23282380c4cb09aa152465346f1993e11d46238065201a0a9433d866f06a20e340d99013072e036415e9015192a3eec0468c13017a11243938ca30de218e43b782de8df302b46798cc3054a219c36086bf0cf619bc0338f5b06a20e347ac90130196036415e8ce30886007c01783b307823e3c37c8c5518a6312423a85971a0a1d6c38087a907de0fd41fd83f917be316c0bd80848df33ee41cb8067054a32bc66f8c6b03d211d42cb81a3046a3eec3ab8c1b0df211243958ce701d202f2671c7b519c5406e18e8f2b06b940664158786a00303e42ab81de9fff0f042304fa781ae0e5237ac1e900ce098c3af87610de21bd43b787551f4e0b5a7e9cf3f0d653dae3b08fd305b51ed60568c4f10ce02b480980d9036619bc33d8351071a1ed40d586c11ed633ba3dac867015a404c15e866f0cf60d441c68397200233cc238808f19860a9436086bf0cf232bc2e98fbb1836063463581031ffe3b9c67787b501ca2fc40258efd19d6139c2678b748f6b019c3da4fff99e6219c0569013057a32bc2e98cc30d8a1b0c32b8ce70c723ffa608c27918213c160268f04a02f00e403950158d8206ac7b58ca6a02719ec33781b306a20e52056c86719e602b466f85971935404665085971a19403e412871c9ecb3d9416d500d81d203846518449182540064338c9a9fff1b0435f8bac9ff70ccc7b64ff998c6165c6384fc99daa1f827c2c5871a4719947c287e09853023403381e91a0a098c3aa88250ec110567e4875683bb019c68240ad90ce19dc33785a71a4602b436086bf04be2e9a056c1dd015602b20eec8670cde19dc2d38ff8815b02b40de8cc319e61b0420a81dd08d611dc23a8d0f14633b9c68a441590d2037407280e11ffd07767cd8d2310ce3fb433786770b4e06f44348cf319860a943608415018a031c1c88ff903ba09ec2a28c28882b3e6c69180ad10ce19bc33b85a7037a21a46618cf30d8a1b0c7fd8657082a28c413d8c21184a0ffc7ffcff117b928c635f8a2b0c1228c27fdcfed037a21a415286c11dce30a413d8a14985302346098c0f18523ffc6824ff98d822852691c8671fda19bc33b85a719e6330c15286c11a463fe464a8cb517d211d40728ffb182a3f841ff8401197232ec07c900d11da4002806c1bd10d201b436381710aae077c1c38f8d033d401e05e809d20071c9c411871a9ff7348c4338ff917d232d480183ff07f632e42298cb29ff31afc04a82bd04e23fe47cd4d23815a01b435f8d23012a0af413882751f3600740758ffa9a4702b40de88691a4603d47f8c06d1fe23fee0b780849fe31b1c7f4c04b009a067a691ccf310ce19bc33b85a71ff6330a056c8671fda19bc33b85a719e6330c15286c50d861b041fa80ad1f363e0c6918c15192a32d407084751fc22fa421086571fd13f8601b8fbd00ee08d438880130de21e841f74d23837a21a40568f9b07ea219c33786770b4e33cc66182a50d7e3f846918ff1093a401c13d8a2b2017182451650079fda304c6108bdd1a0a11d47de4d238d8203940708bdd1dce01fc6914fe1882a03a40708c24815b0fd4433866f0cee169c0de8869198633cc05690031fc23ecc20a4fe188920a9436086bf20123f84072900717fd402623884751a193f867f686c10d7e3f848038d0c9fc34024682875b1f7a1c045ff87a91fc1402636086bf1942401e2e98ba6a00b1eac382c0bd0e0a1cc27dec7530eb61bc438087110f523ef2801c8671ff23fb433786770b4e33cc66182a5192a32d45f4847501ca3fec2248cb707760fbc3d087a90de21c04388875b00ee001411a5001837a21a46328fb900da0e5406d833308f608e465e8fff8eae069c37c8ffd8e5602f27fdc6c50d86195c7f94ff981221afc15e8271051609627f9c6c11fd33fa465c4fe3817a1c9c39586f10df21c443d28fbd9f7a01da056c09110ce19bc33b85a7037a21a46798cc30d8a1b0c0758083015a3fc421086571fc63fca7fbc8130f493fd614582709fe7020c4d784230b9a2f5c2808cea9fc70fd47f681bd00da)) (q (ReplayFast.packedGroup 6 0x3f6e60d87be9f5f330c16e8fdb1f5d3f8e0318fe29f5f06bc16e905f1f720684031886721223ebc0da8cf30dae33ba7ecc6d719793ebe0da8c6d1a0232c467e81b120ea314405e81030e5220943d88fd9034241d405e872b10261e947d7833319ee425626a86f8a013402468b846d1a3d424e39380bca12341f41518cb0a11f3f6c16e4f639ec602f216ec1b105b9422e0f48f729ec73d8c16f507588e633da839d073055e0ac464e507399520ab468050678ca612a219cc5971a090b760da82dd035e068406a80631886311c62e808b067241cc8338c492116317c157908f1ee6039406f90751895423e2cb8c54a1170b740d78c43036a317406480d70d7e03548338c49188e09c483983390116068403186350c6216548458f7305420bc46254f739ee608d2833c2dd036a31748398c47067206bc621808b0342035c06a80630d7e0a9c8338c5f0c6a18c42ca82350eb61f6c39780bd211703940738c4b0c8e3162833c2dd036a317406a86d72026314280bc01103011cf635f90668673035406486bf03c207a413a8c4885bb19ec337813105ba0ce439e836f06aa0cdc80b502f8dae32fa80bc6c1154a07345674399873208e239ed09119b10efe06b86bf01aa419a1dec5d319610e6678582de867304c40d780d506e606d419c901318d90ce606a813106e6405c16e80d701921afc848873d06720a8415382af211e41c219cd02f0116068406b80d500c61afc19c8cfb01ce11a405e872b10261d5c1de823486731cf419c8335205e040c03183bf046a1d6c3ed87a9211633e42378398a117035c06486c10d7e110c67b83b309aa11cc1f943bf81ae035435f83bd8b2a18d4680859719ed0e6604581a100c61cbc37f80bd01ca422c1cc80150f2a0ef41df880f904e203c332473da05e040c0d08063212608cc3ad87db0e7a050c26a8cf6a127035c06a80c90d7e0a8415382af198a423e6588d01211e09c2848c13101aa404a847c2f10c61405e8098cfc85bb04c406a9013193a0dcc0da8ca7202e03540989013193a19ec3378355035e318c04581a101ae032403186bf211e32a43188637212232541388277154a0bd464b80e505460b72552c6c106fa2a92848c0d50262404c64e81af06ae318a847c1b5194e035409890130dae3272843c063210d423660d8772a11700dc01e908b183940be06a80c90d7e07840f4902ea117114c67a508980c601ea843c03b00e5421601b809aa107165431a5081997e416c649507f80c63eda83ec2a9053e33127c8c0631f2141ee2e98d1ca0f300dc01c8c13032230ba83bc2b1197d3ebe06b80d5019e032436086bf19f2110c67b8031076613547d782449fb7035c06a86bf1f17169431a400f80c63f6c3ed875b0466003c0028f8a9fb7018c38b873d1fb53d7623b8f5c882b105411c4f919f221c9a83ad06b181941ce2398c54a0e3331419b8c4a9f2f0adc81646fd802a02f437e86f28ecb1f6c3b24c818d7e320465580951f2d41b68368c7aa0b707bc82d506f80da06fc26f814ea0db0d5c65f47ab8f221eaa835c0910d7e0a2413850698572419e3228630a007400c05e50658e5202f2831ccab20c30d5c662505f812a410a82ed0450745416e35f8095050e09ca82bc06301be415a82cc159186d415e04d807520ab306c38f5053856e0e42828c3730735413e1598274a0871afc821504d905a1e264138788a0971f0c3c88724a093098c04d87650fb61c8a823cf9318cd411640c87968e0b1c143e1504383ea0aec13a50418fb61bfa81fc3ff1ec302f47b08074a07b191c31848199036206281dc72f017940e6636886918a1313e627902790d231aa3e3c8270f8d3c26182831e85b3409c16c8c6b1e123362817c27519613c2643486c70d863c2433d866f069d3c261d8903a8ebf1d7c78482d6a0373b9c63a4fb198f63e3e36b8c788deb02ac14d42d9a03a407c813901b1f1e319c16c8c630542019c0588f9b012202b480e86bf072e3d6c07681b3072a036c199848108fa31cc63a808f01d21bd416b8c650ee609d440981e10eae08ca16cc0b11f36024480e8fb105b13e3e80e867b0cde1afc0498869205e3e3c016835104ea0b646615027a0363e4c33d866f207231b481e82ed204e40ea81ed03918da19ec33786bf06fa409c4ee503b86fa1afc1b98aac9e670e6c3c3cf330f0d40e6434867b0cde1afc1a7903b05da40e44ee503b8cf619bc1a790378d7e40dc556903986fa336281bc37319b1091e123834ca06b3cfc18e50338942195a812c6370c59406e13b867b0cde40947c18c6b10d240bc6088351049a406c655827d04963202812d02519b140c6182831ca057024c35f902aa05f4074816c1b9072940ae1398271005a03547a850298d1a1aca812d02518d5409e126834ca04b0df41b788690d8219ec33786bf069e2b4a811c5611db121a60db8868a04300dc01c8c1d032230e280fc1b30721407616282b70159406e0c68c16982306e4434867b0cde0b2405682c5072a0d440c6824b18213d16183837d06b931fe35f82c508fa20a632186308f6f20ac4148f448eeb31942e98c7281630b2405682c51ebe3e0c16c82c9015a0b147ad867b0cde0ccc1a881bd07220e5c4348fb90f823fb43ba80dd016203840748c7f1fba120423e8ca31a32343c7b683bb0eb61f6c3db84289fbb1afc8064c7f982a) (q (ReplayFast.packedGroup 6 0x44c2856d01720d241cc233808b02fe0b7403186c10d7e069405e80f7216a025c221802501b60acc85650b58e56204c3d28729104a1ec4233808b216a432489684292021304e64a906b182544b623390b50e5220943d8808b0852347a85ac3bb21690fc61f683f107660eec88590111a3d405e1ff84670116018c36086770cde1afc80b8cfd193a069c8968cf320e6169c898c597017a2e9c393912f8c12208c84b512d81b2119c04586bf090233e41dd912b2242431a895c7a3225320943d88428a24730748358cb0a02f0ffc233808b05ba018c0d2912320e602f4393872b1046204c38887a5202e132c895912902ae05a403a8007007243246208597185d44ae04581a501b203340bf86bf215a42c4648827509aa07848698c46a02f1cac40987a50e5220943a281a507fe119c0458063202e0fb2894c0d3224f19ec337834d02a54496031872b10261e9488e83eca24712040d28467090e022c03186c5224602f415482ad192a41ac22e51238902036423386bf0e56204c3d2911d219244862ca86450c59447e069867b0cde447c1a68154a23f069404580fd030144760d2808b07760d5c645511b8d823b9a88cc0bd1f9604fa1ccc2dd00c61afc1628391072a18c431a8397066618dc2ca8cc90732327a88ac6c12229445e35f829d0c62190c65182a1199d44567738cfaa21f0ffc2338063221e0a7416282bf196232740f4911307da0ecc1dd910b19f1444e35f87a10f52208c3ed87bb0eb6124411a86370b2a18aa888c3470729443e23386bf0c6218d431b8eed8b2a3bb2886c6c11dce3e4c67d4ca588ea1b0416e8549099615140318ca507660eec88590111a360fc2885c6c10d7e442604b84429eb73d6c06d4ca588ea1b0416e85490996151403183ed07e610042cb8ca49ddb0fc47768490a20f1eec24550e3a20a022c03190e3199618e47b25105854a0abc64b4ff3995632542cb8ff28f7b00dc04e871d104a1ef4876510388f6343a880c06f056a036a87fc6c11dce333a87ec6c11dce3096612906b197130ae65f906b1855437e35f846b21be345a684c40107f6342287dc405091542ee04b86c10d7e110c1e080250d8a0ad484c90bb01b5344668884090915439e36090e6a1f31afc86f50f7856a1cf27d7c0631f5d43560d2808b21a943d62418d169a3710041ff8d1b0a963462879c639091943c6031800700ed422e808908a9a53100469450ef88f6120c69350ed87fe122a875c6c1196a119c7738cb89977417c1dd8cbb08f6093465c8cab21d318e47d94cbb85ba018c36085490a8a132c1f6840107fe32ea873cee71a1d438e0458063017a1cac40987a505ba1b041dd90e321ca03642a4854509960fb420083ff194b32942a58ca2a1cb025439488250de61c9c411874d0e22022c03186bf04e209d413b801d005a07840f78c7d0076005403982070202055c18c812f185d438e1dd809500c602f439588130f4a0b7436086bf0b2e0fcc265854901b209d40f08f72a1c303dc06d50d380c6434a7fac2b10116069403180bd0e56204c3d28cb7192a32d416e80630d820eec2cb83f3218e132c65c847b0a91324e16e86c10776324c20083ff1a52349c23d854b0a89324e04a82dd00c61b0435f83ed00ee132c01b803b0a9230ac64980d91fe9420639588130eae1c9c4118711197e02548218ca906de41cc16e80630d7e420415981e3210e09d41198157004600b41998337029a317a86fc2c31f15437619b800ea1b7436c6868cb508ca20a468750db88da119c65b88291a31436615182ad192d3f9e7f382bf21053f9e03186bf193e32d404a82bf1fcd32ee65c854b1975322e65b88291915435e24190698d7e41a286ac103066e1be2869c5971ee541ae159906aa1a309ec8425099812e1b0435f9098a19f0f0485dc0ef08c1426623c80fb2176110a685c0631a2e42646854fe38b2e3f8a866c0631ed9432e60d87629e170b7c7858f6ca18f119403183bb218d432603190c787fe0fba862cf6d0ea63ef4861c8230b2a1dbc85e862c9923018c35f904304ea329c0f782ad1a023242860c0e501be305a854c6bf012a09d401186c70d8a1afc04a827104ea036c0f790a8a17f0fb403a84cb02ae053a85ec63705bd400e801809aa177009406d4f7b9ef602f2854c0f10535428604a86bf057e09d401886c10902110a7d7c5951ee5322e03186bf196e346404a9043057e039c645482988fa1afc15f8828991709d41ff8ca103de0ab46458d01817a00ec85442dd8d7e035406b81af1f5e039406f80e705ba319c6078c75089240f485042dd8366340416e90b986ae33da16ec0d501ae0b747d780e501ce340484781b50366417c85b508f8d7e18c466486471a1d419e2ab90669a0306d40d981b11f5e039c06f82dd20be423c85b83571a0142c669584d518bd340633c866f09da1b0435f8cfd18a2340467d8c1d09aa11248588b74a16f32c4817d02f197942d668f86d71a3941ee36b907a8e631cc405e50b390261bda857d077215d42c62e98cf8a15f32c41558d00a137110c84d83c119e942b68368fd986ae3f62855c0bd21531c9c411871100ed429e1ff815900e942960ac813e9f5f0b741268faea147135462b50a185ba417c0d7909f85b21dd463d509d8ba610ba83bc2a920ed426e39388230e22018c84cc03d07f601da84bc7bb0919) (ReplayFast.packedGroup 6 0xb860458063017a1cac40987a50e5220943d883bb218e10bc2ca825f1f8905b606c82dd077a0e441cb8481019a0ffc11d808b00c61afc3a2827504e200b40f081ef04ee321c0b682a1194231f401d80770e221c5441188130f421dcc86382e10b2a40920b6c0d901a608ec04582dd00c6332c64083bb007601dc38888230f421bbc1f6801509961354266810118963344619816d029d321e35f80d9019a0ffc16e8391072e1d14138827700c602f439588130eae3d9c642c2dd01b20e5419980cd190a325a3a2c0630d7e32ac64a82a1017a44cc8618726877b120c06c80cd07fe022c1de8cfd1922426a1dec48101b203341ff823b0116018c35f8745077a09d40f78491193a331464382a11a0112461ff823b0116018c35f90d909211d1624080d907fe08ec04580630d7e1cf683e8491892202f21dec4810476022c16e8063195632c415180bd0e52449441284cb09aa1d1488f8c4884770b74164823b056a0ef4231873d1976423c7ae90e71a2932ee39e8463056a11b465d90991a22402265dd0bb1a311cf6231846708ca42ec68643bd99760ef40d28f93221a3da21decf930e7a32ec11d82b500de0b2416e90f1211e3fd467d8cf301f642641de80daa1e3440c84e8cf721db1b5c68a509d9a2e41b623e8d0e8e7b3e4c65d823b056a417c04582dd00c641b439e909ca193120c23e8d24a0db32ec11d82b520be022c16e806320da427685780bd0e5220943d8909d196233ec6799099028633e284ec08b00c602f41ab8729104a1ec465d823b056a417c04582dd197242648408cb6a0db022c240847d1a3233ec65c83bb055234a605e91290e5132ee11d82b500de022c16e8d29197606947c980f701b6024467b87bd183932ee7c9823b19763fd467b43bd877a33e27fad05f1fe9405e2e98d0c997734a411d905f01160b74031901720da42bc05e8729104a1ec465d8cb119e6050c85d8cf8997708ec82f82dd213642ec1ab8cbaa1370d5c65e506da1ee08ea80bcd290476417c04580630d821afc80b90af017a1ca441287b120da32c4679814319f2025c84d506d8476417c0bf86d720d940f6048809708b9405e11d82b50e7a34a67c98d2882870eec84e401187da00441dd814318ad34a66948cf70476417c7fa8d299a52069466c4d298476417c69490af0116018c05e90170e5220943d8903d19fa11fc67c9081877610a281ec23b20be34a4857808b00c602f480b835720be32f423f8cbb8e56204c3d2872710461eec82f9081197632da80bcd2919b2022c03180bd06ae1b5c8404d298476417c2418f691a5233dc7fac35719693da60d281a719f934a604580631a5202f47b482a919b13da611d905f195d34a61ff848104760ad435f84918e4e23b441185950f7618b431b849091db1cac40987a5218e432488e8cf884773e4c11d4415882a02f2216c2a71ed90fc688a8cfc847710b411d8cfb01f60b741f88d1111da33da1dec6c10d7e02541de88ee91db33cc64e86c10cee19bc35f85970b4e23a44768ba701b618241598ba919620b9c12f8a149a231afc15c903c87e310b411d8cfb193a1b0433b866f0d7e11f467b85a719e6165c5d386090ca62ea211dc42d0476118c1f8906921ce0b740bf84752012349c84c82b320d90fc61f88f5d1a5611d485a43f188c641a211dc23b085a34440d2808b00c641a483980bd0e56204c3d283f1194a439a1f8c6c105ba1524265854500c6349c68b854b1a520fc2688c6c10cee19bc35f80cd01b211ec241847f21de440c6518d190b4e165c5d385d306e618247fa8b1717520bd4138423b847641a489681a50116018c11d906920e602f416e86c10cee19bc35f85a7216a3da42cb88e9174e0d5c36b8609197a44c45d4423b9a2241cc11d90b49fcb349436b8d26847744b40d2808b00c602f439588130eae036406686bf202e165c1ab837d0dae32f47f2823aa02f06940458063017a3da61ab90809a2303640d2842d01160b74031848108fa34646928ca31a1e0eec15680bd0e521cac41288130e8a1e946888f6907e63164265911e9a231afc890442d9a2210b464e901705ba1b04876854920d2132c6798cf70d8219dc33786bf07fe30842cb85a70f4244bc5d350ed8116120c23f8cf719e633e42cb83bb2256431a86ac7a3215b20943d8442d885a3446231846708d641a468b442da02e10b483490731a213f8e04a82b301b5344636082dd0a92132c834808b034a018c05e872b10261e94610872710461eec64f90d518aa137c6884c2180c60ffc1f8442d834a405c0458063090641cc05e872710461eec21690ed193d10b604581a500c602f439488250f621c9c411871b08fe036406686bf1fc60ffc87a8d0d085a10a42e9800718413f8e04581a500c602f439488250f621c9c4118711090611fc7f18d0d21e210a27f1c3570116069403180bd1fc6420280bd017215a33da89ac4691a2942b6856901720d242d2898c2b3226144ce03180bd0e4e208c3888077000a3dca898c6bf012a09c417b80daa15b405c67b901700c642b485a512d994e1b5c65450b59a2a1b5c68b50ad834a118c06c80cd01161afc2408d0d193e0ab405e87270e52208c412871b0f6210a40038357184332d48358271184209dc04f50178116018c36086770cde1afc23383ff202e41a483985a7215a33f464e8cf3034e)))) (q (q (ReplayFast.packedGroup 6 0x432408181a3212905b61cc8143053e0b7403d82c5072a0ccc1c883970022022c03186bf1eda1d6c3a987db10461cbc3b780bd05be069c31b90c90c61050e03d82c50732004463f82dd072a0ccc1c8839700c61afc65c809520863e0c13a8ca304ee07841508fa280f70b0c85c82c302da0044217808b00c60e6411d807b20be424405e8729104a1ec439388230e360ce467d8cf3028633e422490d118390ce61ab82c380f6417c0088cb9196205b465f86c11dce3f620b6c01100f61afc161833906ae05b467d43398586417c35f8cb902db11f47c5407b80f642e40b642e18e0232a20b6c07b19ee01ec64f807b002210bc045806302da41cc05e872710461dbc1cc833905c2345c3068b74867301ec65a42e1812a02f439388230ede1afc7b981e106e609cc13b82d680f70044217808b00c605b483980bd0e56204c3ab807b06ae327419c8cf280f719bc0b686770b4e41cc008842f0732022c03186c10d7e01ec64e8cb119e602542cb8ba71ee60784304827304ee3d9203dc23b002205b4170842f0116018c83980bd0e56204c3d2807b195232543e08ca511d91f0606c847921ca0eec650407b802205b4217808b00c641cc05e872710461dbc1cc87c10cde19dc2d386c10d7e20a42cb807b18f920a611d801105c2022c03180bd0e5220943d8872710461c4468584452102347a170c66f0cee169c36086c30d8a1afc65186571a4e165c03d8ba882db0044217823b01161afc170906d02da41f44148357193a07a47d7849090530044217808b00c608ec0b6907d017a1c9c411876f05c241b41cc86bf194633ec0f48faf0c561f061b990bc82db004421782e119ee004421782e120da0e640458063054602f439588130eae05b2217c1a5222a3da2170c2e1085e08ec83e808b00c602f43e0872b10261d5c23e80630d7e34142ca84918c8618aa217c01106ae33ea170c399002208ec045806305c211f441491171962069405e842f0e520fec4128cb30f62111488e842919150b861cc80110d7e328c65c8cfb055a025415f8271034a09dc170439984760e640568399002208ec63f8cce873308ec664823b198a069404580630732335415880bd0e56204c3d280111842417c2488caa98433354667874508f632921ccc23b0022333c4149062802308ec00884630176119c2358d1721be0e64235846708ca345c89a8cf71a1a42841ab90ea96eb0dcc16f48ed8dae329a170c08b00c60dcc7b340118022337a0b6ccb50d7e3f9a008c48704761b0433b866f0d861b1435f816d0cae00444338cf30b4e23b463e8c970b2e01ee3048ba68023121c11d86c30d8a05b432b801107fe0b7403186c100f6417c83182e11ed233cc2a4863911da132c77642e182da01ec82f90af04760b84831407b890e08ec36186c502da195c008808b00c619dc33790730b4e01ec05e81a519e623b4662407b8cde19dc2d39073090e1b0c362865707fe0b7436087270e56208c40987110f4a1d5c61084cb0a921d1447690b100da01ea476c63918f901ee26582dd00c632a4858807700f600140ab82330666054a3a2ccc50e2b335436b8cd282db00441ff86c10d7e18140b6836f058a18c431a85b30b620e3c5a9416d802243e416e86c102da06947b485490996443a0b6c01107fe08ec04582dd00c61afc0b6907d017a1c9c395882310261c443d2875706ae32748998f6d00ee01ec2ca8333000e055c31a83ed01a2132c09d815318a1124611d906082db08ec0b6849121b20a8464e449182da00441ff808b00c61afc05e842f21420afc84188ec885f022c03180bd0e56204c3ab872710461dbc38886bf192a32c489980770b2a001431582330c6e0dc416f416d8476331465590a1057e1242008c48704761b0436186c50d7e05b482f801110ce195c831842f034a3da46798cb108fe18e467c85d3175910be11d816d20be00444339063215e0b861ff808b00c602f439388230f7643cc679401182da036416e848300223da48888fbe80231204241816d20be03641ff823b05ba018c360866f0d7e19e42178391072a0e5c199834709da1c54008829f0e7a09845ba401187fe08ec0458063017a1cac40987a50e72004439e8cef05c2428a39eccd309aa312a38accbd196e31241dd8fb509aa1cfc3d583ec885f120406c83ff0476022c03186bf0e7a12040b6905f0476022c0318cb1195632dc15183bb1a5105b61ff8487047619dc33786c30d8a05b432b85a70e2a10bc0d28cf318fa18e43a28cc498fb1b0435f8bad0c2e2ea23a2c063192e32142cb8fbc885f08ec0b680ad047605b438a842f07fe1d143e0c35719391d1604591330b2e33ca38ad10519e510be36286c704761afc06c80cd090e05b438a827104ea07bc14d82770116018c05e87270e56208c40987110f761e942178745090a438c6498d1e8e8b0ffc226848d0c72342a38ac66f0cee169c36186c50cae3fcc65f442f992e320466a81e321a505b606c83ff04760b7403186bf090605b405b81a71ed2329c6698391072a0e5c19983bd218a32f21dec0d9019a1afc13a827103c209dc7d1416d8906036411d808b05ba018c1de8395066605b46538cd3054202f47dd8c8682db08ec0b6825b085e1f041538c96885f05b416e80d9077a0e541998391072e120411d808b00c602f439588130eae330c17090cd1941) (ReplayFast.packedGroup 6 0x32fc65481a9066e3df462e473b8d82024c16e8189020e03f4434801105b2018c04784710ba632546188c4902b20cdc09e873b0ffe1cb405e80df190b063460a4c7f80220fc4360809305ba062408380fd10d2018c65f8d2b18ba02347ae873b0ffe1cb463f80bc98c31f04839870100220b7403186c10d7e32142a484cb18c2025c2218031005e0ecc7a88c7b18c63fe423a83f30f521f6c3ad904f0022018c6828c6498c31c0436082dd190a152426585450f8241cc337867918c221a4643c54d09d13186804801100c631ec6318c731462165c1dd905b07e631843d481e30fb61d6c11a4c858f821c0400882dd0d821afc6428097088600bc7a88fb0990b1f04839870100220b6416e900910162dd4159902f011a41ec640c6c101260b740c480fd10d200441f88c5f216232a419b86f918ff037c7bf4b758d822dd2518c011213d1c0612687008eeb004416c82dd18ea31ec84c87748e0300443808c0f01b2033416c82dd0d821afc518909d18e206240168275196a174c68690991a1d303e06c80cd00220b6416e86c10d7e11ec877847f18ea34640c485d3005a09d465c4a318f821c0406c82dd146242647f24a3180220fc43e0907301b2033416c82dd0d821afc5188869031200b407e810704ea31f406f902f1efe174c0c68c229463118c06c80cd00220b6435f8c7b18c631cc3ba808f20d609d460781e101be434a380c24d002228c438083f10f8241cc63f470181b2033400882d921ea11fc80b870098ff039c23180d9019a0b7403186c10d7e30ac4348189005a03f40838275196a327c62a8c3b011a0cdc0ac8fc698fb118c00882d900c6316c04680bd0e56204c39c8c5d0ba6328462b861d187931760318c5f188218746544c5b88c60364066806300e218d464a8c49011e0cdc05e8fcb19c530ae0088c7094631f04518824d0287036435f80cd0d820b740c4802d04ea041c07e886900220b64615847f028631460d48c5f18ae0b862e98c48828741dc073846300220b6403181431826023405e872b10261ce417080630b2e317c620861d866e316a0a1c0e708c6036406680630286347c650863518ae187461e4c2b81b21afc06686c105ba0624016827520ee0ffc07384630022018c1f890b7011a02f43938823220d187604681e9066e056430e4c13997e165c64a4a3180220b6463d8a3120be304a518c01118f60ac41ff80e708c60b6463185971462304e3ba847f1f1d28c6008806320d63f84607480b80223ec23e0c01105ba1b0415c872f00f6202c6368cfb0126062401090e1002240e463686c101260b740c4810718720564810806308c612042418cf919fa33dc1dd87c0901741a4397807b00220b7436080cd08c6120424183f11462202c63a90c91a3221a40c4808f18b203f426a837f182528c6008848307e2118c066872f00f60ae40318701011a0aa405e872710461c44518480b8022120c1f8848108c60334397807b05720b74360880b0c6a31cc68e808d055221a40c48c5701fa1354609c37d0df1202e405905f0022120c1f8846301a60334397807b05720b7403186c1182621a40c4802d01fa041c6108595218e050c3d382a90ffe32f46248c310e76309626a90a4984319ec337834f0489304e405905f0022120c1f884630e5e01ec15c8c6505520ce2405c01109060fc42408463019a1cbc03d82b905ba1b046098ca10c6a31cc68e82ad011a202a609c01109060fc423180cd05720b7436086bf18420624016827518260aa41568c9498271cbc03d82b90d7e304a610c01109060fc4231872f00f60ae435f8c63055a304e890814296eb024c0c4802121c12a9626a90a5187d28c600882dd00c61b046388869031231540838c3b11db00e4414c15900e5202e434818918ae03f419b90948f830ffc26a80750f630fb43a2cf950e211cbe23e8d10885f004416e86c10d7e31b46588093085d1c0600882dd0d821afc638842f196918d600882dd0d821afc6398cb7085f32340c443f1835206b462e886918f10ce604783ff00c61afc0a180bd0b2a1c9c31688230c6e425a0a1c063011e4014863401185ba004406e80e501ce050c19c90c1199e024405683bd858a11f47ad43399f26050e00880e701ca050c1f8824d077a004407280df01ce050c19c842f183a33cc2248cf90ba618d21cfc39f0f361e744058ecc8c6b327467986c10cee19bc35f85a719ee165c5d3442f86ae0ef600880e501ce050c1de83f1a1fe1d121dec01101be448c126801101be304c07390fd028630ac00880e501be039c0a183390d8219dc33786bf0b4e42d42cb8ba70c12194c63e4339999e33ec1ab8c2484770ec419c414385ba08ec23e8d110022039c0729061028508ee008807b81ce339a008c23b002201ec05642c380c63c2a03dc07b00221afc23182c52019004603d8011058641d41f842c386ae0b0a19cc37315490b0e03d86c105863d7419c839908ea28c21ccc6c11edd0ce603d8f5d0022349c692847521cd0b0e03d82c3196a11cc8758cbc8587428486d4143999e32ac15f90a880f708ec03d8143015905b603183bc828701ec1cc801105ba1afc162839502860a7c0b682c308fa18d412086bf00f60b1400882dd072a0e640a1829f02da0b0c23e86310c6e0e441cb808b00c6446c65381a71ec50b0e199808b19460d1c87c8c5920da)) (q (ReplayFast.packedGroup 6 0x18c1cc82e103121c0401780fd020e110c231847908fe1c54248861d017a02340448c848c3b018c393872b1046204c3dd873921d231645528d248923018c65f8c5f1882349c046803902b240fa170c01105ba018c3608c6718863ee463d80e508ea02f439588130f4a0b8488583b3078231bc1fd83ed099613542a48c788733004416e806310d2319c7dc8c7b01ca11d405e87270e56208c40987110f4a0b84885802f07660f04637803d07f642fa19cc48121f1050e360807b00220b740318143015e02e41f8847f0a92442c5ba84cb07660f0443484df18de31c4684803d0f6201da0a1c2ab21b21b0403d809700220b740a18cc918e2327c07288690312041c6104143855601ec86c809f0d7e1b0404b82dd067206240178443028611e423f8fe48673436404f801100c631ec6338c631ff211d407282e122160f0463783fb22663ef4005823485c311fc405409f8d7e004416e806309024284885802f07823d446378c6718e2318c7dc8c65007a0fec07280770e22208c3938753017a34142338595092231d203dc01105b201ec04f905f146221a4628807b013e417c51886c101260b740c4810705561c0443490770672018c1708c57187a32dc01c8159011a3e4405e846321be3d7468c8ee71a390b8603d809f20be28c4360809305ba062408382ab0e0221a483b8063011e0b8405e846f08e211947c08d2a85c3004416c905f05c2018c39388230e220e642e988ed18610e6639388230e22018c4768c40813f0ce400886c10d8a30ac04f83f11dce063422e409f855601ec19c907318561b0404982dd0312041c3808869185a01ec83982ab067230ac378809f08de11c423283991a4d027e815808f0d82024c16e8189020e03f4380886900c602f4393872b1046204c388873918ba187404f9079188e20a4617409f811e018c05e872b10261d5c39388230ede1c6c13b801105b20b6c3038f73047200140f18337013e31141458c0c8c3b018c6258c330c3a325a378c6c101260b740c4810701fa21a439d8c8a867301ec155801105b20ce482f8a3110d21c046288a310d82024c16e8189020e21a483b900900c61bc43948cb718ae30f4046803902b202f439388230e2201d41ff8d1b181e1512394c6c105ba21a433786790e5241dc031808f017a1c9c411871100220b6443486c101260b740c4810708f6303c3ba87bd0ba63dfa378ca310d82024c16e8189020e03f4434900900220b6403186f1011e02f439588130e720b8439e85d321624294620473d80c630c46128cbc85c30b8462f46f180c632dc62b8c3d1a3a02340ac84d522310ce603d8011056a21a419c83f116ea050c6074339855601ec83982b50d82024c16e8189020e03f4016866f10d21c0433c8c3b0e5201ec83982ab056a024c43487010d820b740c4802d01fa041c61d900900c6238405e872b10261ce4378807b055641cc15a886911c21b0404982dd031203f4380900906721cf48158277187d238633c866f09da19dc2d3808f1a3e315c68e901109aa238261fc06319023d9c2cb837108291cf6665907118961cf404786f886730ad404988690e021b0416e8189005a03f40838c3b2012018c19c902f18fe02348454c3b8d7e036413a8c7c856b0044635407b80f643e4155807b056a30ac049886905ba1c043608189020e436464f8b75184331546108c3a856b01ec87c807b056a21a45ba82ab0e021b0404982dd0312041c86c8fdd057e0ce4616cca118ae30f4610c33702b2003a5bac01105ba1b04337867907e21ca62a48c870a891c060c690c086730eec236808f21b21b0404982dd0312041c07e886900c602f439387290e56208c41288130e221bcc39c875706721c04378cc47185e1bc485247018d82024c16e8189020e03f4434806303d2005401c8c2d066e3db219cc6c101260b740c4810710d230c4624870119290ad603d801118e643e41dd846d0556004463382a301ca0b743608c631fba0afc63281e9056a151419c854d18ed0ce636082dd0a92132c008806308020fb4889901a856b00446318fdd057e31940f4846d011e0a8c07280630d7e0fc405e8f730e4e1654411862b0f7618dc3218fb318e901ee155801105ba018c36086bf019a0364231847d090601ec1f882b510d20624016810704ea1f0419c8d0d18aa30ec047803902b23eda19cc2ab01b2033436082dd056a0624016886901a60ce42d28c208f8341f48488caa8eeb01ec0318c31189232e401c90a68673036435f80cd0d820b7415582b5031200b413a810701fa21a4008848307e211f403d846300c6436462d808d017a1c9c41187110eea0ce46508c570e0230f23bac07b1946316461f870182b21ed219cc46305564364008848307e211f403d80d906710ad6008848307e211f403d846301b2319c6398c7518e20a8c19c42ab80220b6416e80630d821afc3e082b518da40e4679809303124084017810718720564380808d0556174c67c844319ee118c23c847f00f633ec67e83ff03563d82380c2b5085e0acc65842b58f820b7436086c50d7e1c04630905f056a2dd43ba8a31090e025c22190cf22013186380801105ba1b0435f8c61191a025c2218c71005e0622646cc610f8241cc380801105b20b743608c2b012621a40c48b7501fa041c1598c8b202e21a465b8c4903521cea645c06318be) (q (ReplayFast.packedGroup 6 0x1e743cd478f8f3a1e3a3bfc79d0efd1db63ce876c8f871f7c3ea47c18fbe1f2a3dec8090ff11ee640487f08f5b20243d647b590121f9a332c82b0cc91ec641587f28f4b20ac3f647918f221f723d0c7910f851e7e3ff87d88de72094379474f904a1e7a381c8250e9d19964068664802b1c0c00a46ff8dfe005237dc6fb00291bde37b80148de71bcc00a46ef8dde0052216c06708591dd608180651f491dae04a8f1c8ebf025478c475b81f23bd2196c68906590cbe344832e8bd31afc2f4424580de091213ac09504e909b604a826c84df02541374271812a09c23abc0951db509ce04a82728a4f1b0429345ed8d7e17b2294c6c10a5114ae360852a8a4b1b04292414d80da05320a9c06d02a505560368154810b01ac042415180da05420a7c06d029d164e34385928bd71afc2f545ef8d7e17ba2f3c6bf0bcd0cae344832a86631a2419843298d120ca216ec42705b9106602884188ea701bc764473d8022302a39dc01118091ce60088bfe8e5f00445fd472d80222fb2395c01117d11ca60088bdc8e4f00445fa471d8ebe098a38ac5ff0da91c060d8806d02d23e32378c57d00651b1e404876a8cf303943da463588aa3ba230ec3650525124613d82791b09110e7328e4506ae37f2217c5511df10fc62ab84a8877f00dc13d9048877b15142a384b30a550e660d4800e868f1e443dc42dd9f2601ea11dcf6d04be3eaa03dccd900f619ec3378869069e1b0c16e86c704750ce623e845c85d70224070827f0082026a170c01520821d6a15ac09303760ad216ec25704b901ee03d824f04b90b660d880da84bb00445f84235812a3b7204fc0511dc901ee66c807b013d06260338234817b03cc0358fde81671cb405e409f8d8e19ec33786c3069a08ea03dc07b013e06d4059825704b902ce1df809e80f7004403d409f98d6004403d809f0d7e025415982750046416c835827104ee062404581a504ae40247f680b304ba0ad607d82ab88f6036a12ec01118161b5c6044189813e41ac362872f08b905b600a90b30e3d02ce0088be718022f8c5ee82ad0082038c801409f802201ec059809f06ae427a04fc0b30cf619bc04f83551962325462483370d8219dc3378cb50b4e304c56840b38cf619bc04f835502da31b46318c43066e1b04337867921ae31c427680b318f105b604f816d06ae33620b6c67b0cde0d546588c9518920cdc62486c10cde19e486b8cb509da32f4059c4d51581027e65780b3013e427a0a1c2e901b502d617580da813f095c04f40b3a0d231ac24180f7195e19bc33c809f0166138c2118ff0816705bc0369126813f00441ab8bf480f7095c5fa401180f63e4c04f8011055601ea04fc07b0022417c0598491031a3e6c12e801100f6124443382dd0166024c160806f07220e540ea80db09060d1c04f8c4b0356334a059c07b00220b741608395068e417c04f8fc1073228c2008c07b05ba1b0435f80b3012e00444348189005e110c06c9012802302cc04b8143013e02bc05b807b00220b7436086bf18c6319c05a8c65057a0e441ca8275072e0ccc018816d088502d60a1801118ce318c059807b015a027c05780b700f60b7435f82c509020e441ca8631072e0ccc31b82c2816702cc0a1807b07e202b2059c143013e02bc05b807b00220b7403186bf18c6319c05980951f060af413a827707220e540f08fac81670044639809f015e02dc03d82dd0d7e28c463282c507220e541cb8333058602d431b875b0c6218b43ed847d0b2a1ea463a90c718e1027e03d80b3013e1244155c33910cd027e059809705ba1b0435f809f031200bc22180d905c1027e059814300f600446318c670542027c05640b380f602cc2178f930e0102ce03d82ab05ba0b041ca83470722417c15a861d012640542488867031a07547cd83bd0c6a02cc12ecc11016102ce059801105b230cc6558c171992333c01c815904ba0ffc82b463598960a7c624461d80f60044632829f208d0ad603d82ab05ba0b041c8806f00c61b0415a80930312405407e81d501b6118c30e80bd011a023c31a461d80f60b7416083950666018c39588130e72187482c813c8c3b004462744919f2601ea155c07b0cf619bc155842f10d21c041a88f96885f039403d8011208d0aae03d82ab053a0ad4434901287e301ec43482c520250aae03d82ab203a0b86434901300f50aae0a1801118ce31cc63182ab08de119463c911b18e90aae0088c73011e01ec16e8063017a3ea43958a3118ca204c16287571ff60e520a1c07b00220b7433d866f056e0e54813835080f7004416e80630d821afc155807b18da331481c809310d20624380802d005e03f4083814319f2110c67b80d908c6120423c847f085e09d48578cf319fa02340d5861d0179050e008807b207231b4360809305ba06240838c3902b20aac380902105b2023c0a18c9d20be32c43e085d319e60b8483f81ab19fa0e6624190f885c311b467b4143811e004403d903918da1b0404982dd0312041c61c815905561c0481087b50e26209438e818d013a307203dc2ab00220b7403186c100f6050c037905f0f820ce417080af01720fc423f85490a8a442c5ba84cb07660f0443484df18ce31c463d8d090aa20fb463a87a11dd643a2170c6bf0d82025c00882dd05c2345c6388189005e110c23f90ec85c31afc360809705ba) (ReplayFast.packedGroup 6 0x1a143708bf4910b31fc48c808b011202341b6836b10ca221418283610f1a1b1c62e8285122a08142de8906997b17c436a4cbb8dc623f265cc585196f1f543fb4cb5864219842c44cb38efe0c72658c67f0b2532ae1e98584995310ec6164ca7902e40a263fd029102e1e2463f88fc994b0dcc1af4ca38112023462d4c9d8d1a15c421d8525193a179a650c6ab09d9327e37386d4993b181429686d8992f0d8c36a432d861a0cb264ac3630655324e21d852a99231e2c7908f08991b14b42934c8b81461172640c5710bcd31fe045808d06be0dcc0ec88b498fb10ec2924c7987be118263bc6870e2931d637486d498df0f342c24c6d8aea15cc0194c6b811e02342ec4c678d221ad4630d0450739317e0eb81c701b53176044808d06ce0db445a886518b70b441414c59860a0d82489c5f50bfe244c4838c57811e02346254c5590321fda628c2ed0761313e40c86b49897158c2ed4c49857a40b23d4c0670f523fdc7bc8ffd00160622623c6d308b131167ff9108988731140d18c42988b31146e781ab1c0531160d481a5035a3742621c1a7034a37b2620c3ef187f1d1403b42ab836a03e41554c3d8aee179a61dc53b187312cc2924c338c06117a618c64505fd30be0d48337027930b625985350a491eee2f987ba823f047c7224c2b8e2201da614c08b00ce0ab40d28f7a984b06c41d381de984300ec03b46f18afe1bc260ec6310bea2fb208fc11f1bf9195615b901e823f047c7c98654982f0adc17f4c1386d60ca21d6c3af075a1b52608c0ab05fd303e1868328981b15440ef4c0b806e10144068074981306fc0a64c058bea17b2600c71b013919561ab8e6485b301b416c464d8caa193436a4bff8ac216225fdc0df006e01ca5fac5fb0da92fc60e087e690370794131881b04152fb6319863117d315dc2f648ed876a0fb2311c62301b5047e72c811f1c8920ae41383e48ffb120c1ac47e7858a3bea3ddc5710bd91d962f885ec823f047c6fe47639fb6122a3a8c80d00e51cce182835a8e3b0f942ff845c8df704fc78186fa8923110c07687fc8887193c32486d4877f0314061839087730494107803286b30b1431943458bda15c42bf822c852b039413d87de823f38a40f48295068a047c6ce434581ca0a7c04683be823f0a547148443023e065c0ab80ed0366039400881e900ce0a7c046836f1b7e04040ac815f1bc2338474383b91c2e066c1a281df0aae15342ac8e851d121b540d3846908ae1f2c2488e70868b06cc02a819b011a0e5c1d5871d0daa09dc2ff845506b22a941a48345029e0cac26e86ff83e208b22b4c0771f0e10b2257cc1b00ed12463dd87e686b3053455285ff0b22116208fc35903d2019c14f808d032e047c6df435981ca0a7c13c88ec823f040433c80390e221c4c7d086ef0e6608cc0ee8569023e1a741ac9031095e19943bb4295852a1d946a88255053e12446ce882b1c2d0a5614a86ff1aa10ee60f48067053e023413c8869008a1f7413187630ea23d6437b820b040e08cc2b483030d3a0e743ca84a7101e0ee42c246ff9c52095437f4bdd805a053a37fc0ed02ae012c042841b0dfe09e470b46ff83d2019c14f808d04c61d8c0cb8dbf1c2e39ec7388101008a2f7214ac2950dfe1d925f3c3b507dd1d960708d9c8dff0a546a881970dfe38a40f4829f04c61d8c7e680af0eca05bc0bd8dbf1bc23a1c080813f09a239ea3b2c04b01d2037404284211d090c6e2fb8292852b38a418d82948e4706f4082814c852b07a4033829f011a2f9c698827b0fba098c3b187651f9a3d64391823306660a543808d390346040c09f903b07d635aa14acd31052a34d25f3cbe704aa05d478281e9053e0a4424887dd04c61d8c7ac82330d3a17142e68d9d126624ec415902297cf367413d81e9053e098c3b287231b7e367414ac03f01350a4614a86d305210c6e0cb831a97c70a7c7b5826297bb0ed437b431b863635425bac2c507212b062fa86d486370c6c37fc2790dfd2a96016810f065608b218dce2903d2019c14f808d0fba098c3b187650ea23d64119869d1b7e040418d86ff84aa385a18dc0450dfe081c105856906360f442c284af1a4528c62c883e491db079401d8263219601ca470c5f7052d21a6046827903ca1c72433d0cb00ed20ae02081e504c61d94391809a90531e6c1ce4827878a0f0c3414825834e1f2a411c2c50725206e3a8876290270a843f9c0e1008209fc3f9435386a6053a405c80b0ea9204602c812e901b1c4c405d00f0139202607082a10082078c13f82330eaa403c04d47ff9eb210b23fec63509510d4e355834c86970d2c33a83528ff308e47f783ee8477019c11d4009811e002238ec29f0e391fce0448fd68fe3022480147ef80ce3dca20ac06708290b0e15082c28fdb01a47de47e781ce43ea3f2c08920ad1f7e04490848fbb0a9c614407780c601da039c06300e501e6031807880eb018c03a423380ce08ca131c08d04c50606045818087df01a41f7409b8112026a215c08f08550fb603483ec87e701a41f9423780ce08da11cc067047104fe032813e828301940a0413d80ca04f2214c08f08510276044809c8fb7206c40847d990361fba3e9c81b0fa51e0e40d87828fab206c3f24769904e1da237bc8130ded1d4640987508f97208c84946ef90461bba3d7c8230ff91e7641187ae8f37))))) (q (q (q (ReplayFast.packedGroup 6 0x16a41f2465b8aae3ada2d4c5ff2041134e2698013207e3722269d041002624141fa80d3018201bc03584fd1c6635142698d6707ee0f4c6b985a911ed134e0378013120a13f40358e331a8a01b469d9041079a1adc40b88150f8e3b5426484ab0cb6134c46d84e90d56372c36e45a989523d842d48d7511f538ce009890509fa41041fa83ff1c66009400b83e501a6030403785c10952240471b86b7103a16bc38488fb0b2e18ea719c3fb07fe0fd406980c100de3ad47198ebb207212a2820cdc90026241427e8e7f207f0fd477b4dcd8b8212a26e4cdbd204e0fd46e48dcd01a6030403784a91ec2371c6da90398b2e16d447d4dcd87fe37026e5c33711353726813840107fe37246e685571b9537262a8854d1b9140be358902d8cca2052813c06b1a65409633e867109d1408e0fe806f00d60962810c021002e384c0974ebb9d6a3d8475d501f9fbe31d40ef501b8ef20c8a80bce7d14630fec73947a9804a005c518400d8f5200341f950158d1a1b62808c43b0bcd40362908544a013180c05584609f83078c7e05005877610a26c2c1a31b09400e2b085849e5f3cbc35b4fff819e03040ab81de9ff701ac044808f1a5e11346a84fc580d601b469b81a3031e34fa620c2af054235643228d4880273f2c00983f500d6009400b8c411a9e3f147fa4c4187ea01ac012801707fe0fdc7fd474f9fea353a009c5cd11910016009800518810f661ec874f0e253fee7e28d4c9ff301ac6a64ff587fe10147374ff38e223e541f64ff1804a005c2c783e49fdb180436a4fe799662fd26bac06b1aea165c6b74fe5a11a0b6a7f0c1591bc53f7e06780c11fbb0d9c0ef464981a603043244fdb819e03040ef836701a6110c2544fd987363f5e3cd88349fab1de418f4edb9db63c227e5c5cd1f9532c665883289f9b01bc036830d06a13f2e01280170b92170c1f280d3018212a40358e7d1aa639cc1fd88c89f8b170c1f24f6181a603047b047a985421ea27e0c2a10fdd1fb63f681889f7f0ed41fc83ec9f7b078c7ddc2af031112be24584af0f7d3ee602580eb01093ede16091109f6b12d47d9c3c90d053ec60b4814e9f5f10cc61d4fad98c21ada24cc5050aba346424c4fab8966197432c85270a4a05fc213835d1ce217527d4c17f084e14a27d2c0a108b93e8e3d887769f2f205c25385849e0f1aac3414cb58dd63c1a331c3d3196a132432f86630b123c2c18f4cb58f921f343da877f19693e4633083209f1f0f4c7c6c5630b0933f60d98cfc9f171afc67982c50c593e2621d845e9f0b1aac2714f818d9610d422e4cb98c12158c65c85d49eff181c2b385d49efb0db430180ab052d3dee04b809517d13dce1d882c90c793dbe73c8d5907f63a0a7b6cd431c4a0fec7134f6b9c3e38a42e98e30900b1f544024d8b8ac6161c659ccb30fd5239e04880950c02089c14c489d83b2227238ec097012200ac00c871d08b5237613f8d8a913b227471f88e6913b237444e852d1ed3239c7b2c097012614a27b1c2a70f95227644e84cb019a032c06483950a8e0df47354f618c8612a2324c649095122760ec889c9ebb141c70b4f5b9daa1b6a78ec097012a1eec048802b003217d478e4f4d8bda17bc2f886329e83181436d4f3b8a1a139a797c8170ef23c22793c50102363d02775c5fb1dd53c7622f845d09360f9278cc5871e171ed43be4ecd86ca024404a82f51d993bee0488093033d3be606680c9012e024c71f85470a513bd679090309ddb0df41c74d9584fa09e46ca4e0f902e1de48184d839b0609ec7074eeb812e0244250845c9dcb097c2eb4edd8d3e3c9a76dc77f0f9916862d086828e1b0da43864ecd8bfa0a5a764c25f06c2175c738c7bd0f1939662b185868e1b086414c433f8d260cfc35a870d1041325e3448c969c8b12a422e4e3f812e024c461c4b30a5522c601380c9029a04c446181d11161384e3448f3a916338fc70981d3116138fe0e9889c9c271a4c18383711e5d230e01380c9029a05c40aa80cb1c8a1b4c366836d06ce0dac1c580970122006404a8e17114a230c43783711c7e366412f827d123a0d147094e458122024c380819e9c2f1a8c35e4e039f1204f26e8c1f703f21a0a6e7c54d0a8d36fe03381e30ddd367623883bb0b2e0fca6c2c10319c535ae15681ad1ff934e62e8826e9a6b1a5436d4d3181ee34ae0d980da9a5306d406d4d279cea10147464d2583de09b262ece571cc606cc62e4d1f809e02123dbc7b7102934762c58d1b8fc61aca68cc06d09c9345e2b185889a2b01744154d1198aa175a687c63d1a1b1c2440e434398c23b4200ac34700290cee19d865d0685342e40680769a13174c2154d058e420272680d055013533f604a82bd01b533ee2fa85e899f303940394cf78de61c4a677c0730e26403c3ef4ce380ca446266fc05d00653366079817b010933562bc8cd38d521a0a668c0c7018a18c2131c29f03ca09e41314ccf81363f5416d4ccb836e04340aa4cc9861a0dac1954cc58d4a1af2661cf210f2d32ee12f86091ca131fe1be8f4c98bb0adc1ca4bf58ac2161a48cc59b122b1e943f049138ac23e12483c129065523f610c832891d71b9436a48b58966149a442c6090db521964758c7f12321a14360888510ca32ec36a48658c0621944898907122a1fec3b68ca3116a076447e4907910a1b0463f89190dc3) (ReplayFast.packedGroup 6 0x4f41ff901700e6037c6cf8ce500d6097406880c108ae0eb46084073800600e40398713032602e41458003027a0ffc8078039089a02746cf428b800604f41ff806d1bc603fc0378e2b0e2200e41fa8e85011e0eec6df87a91c3102e60c98713201e1c443d78003007204f420083f501a60344060806f00da008c22980b91ba637946bc855709523d8422286370ca6379c04d8de11bb211d42cb82a50c3e174c13b85d104de375a05cc3f51c661c4439a8003027a1004035825d01a6030407f828b0aae12a42228443107204fc05c81a311d2063c6fe48e98e221e748024839827a0ffc1fa84cb0cf33f2c28a43a19d2e3a242e98e4a851701ac12e813d000604541fa806d02fa3f6c2a88d191d26135442541dd8356135409f4193827a0ffc1fd84011cea39cc2ab813d07f601bc71283ff1ce61c5c7e187110f5e3e841fa80d301a20304035802309523d8431b86531ede395423a8597054a0b6c0ee861f04ee34e4720413d80060fd406980c100de01b4035872f1a7600e466e8e271bbe05640c9813d1fea39f42ab84a90ca6395c07286790e26403c221809d0336366a09ec00300da377c69d81590072341c73e80e711d234ec001806d1bbe056407f80390326341c73e80e70742153474081ab08d220e41b78735027a0ccc62e806f1c4e01ac030802305920a843e5808d0112390c6cd825905161d7a41cc06d1bbe01bc71380610696398c156833710723f1a1d0c06d1bbe064c277806f1c4e004c4828d1307420dbc19b834b11350e8672b8e63074e22bc1d090450d6d344e1fa806f00d60b243d482589a0f114c6cd873181be1d420c9cd3b000601b46ef815919ba01ac397811507ea344c73f817d1fb6154468c81931d011c1616883a28a9f0f4c2788eae89a7034406085fb0a9d06760cd86d48327133c4254011811a07a4379400f9ec61c6a001c0d3001e03041fa87050952000c0c984d300de01b4035806104ba2fbc6998d4f1a8634dc6a68473035613541da8f610ca63dbc6a4859707e61eac0088d2f033a110a382c003032601ac6a78d4d07ee354a008c08905420384398400f8006064c007806b1a9e35341fb85571aa5000e00787050aae1c140018011001e0fd46de8cdd02ee3f6a382c705080a000c73e48e98e2201ca324c5570c911c1600181931cdd003640e86b68007064c00783ff0006155c80b400380060ffc1fd819302ae00441fa901719b63f6a001c3ff07f6134c2398193001e0fd406980c100de01ac03087050356135480b8e250aae12a47b086531ede39542cb80e5001a000a382c06d1bb9123e382848e91bf078c11948d984be3b2a39cc60d0b31193630683771a69064e1fa8e33001e134c06980c100d6097432684450e7236f42ab84a911b2064c22148d98a5a14a4472483d8f9a1dfc19147398c9a0fd4222845100d60974719800f09a614b4036883d1a6634dc26a873900d6034c06084a90f52194c8118d40907b20f432683f5004a005c22283e508a201ac12e8e33001e134c29688df0aaa236436a83e9032614a42d788e891bf034c0608dcc91b311142288e330e73155436a87390326142429488d8907b19341fa8453001e134c06980c100de01b40308db11b6a35dc0d5803701be1ea46d98ebb20ce36da326c06b04ba003c1fa883d0c9a370241ec83d07ea01ac12e800f07fe1934699483d80d6097400783f51b7a19360bb87390ab21aec28f432788020fe46a642dd8d221ad2007c00f1ae9000e07282a10f96338c388800300e5003e32684d30a5a34641fa80d3018201b400784a91ec20b742008ddf099e236a16ec52d1a3201bc0368e7f1bca38b474a84d50b2e16d446f400f8c9a004416e84d30a5a3464037806d00d601840078dc31cfe37947168e5d08e60fec68381ab09aa0a840728e75107a1f2c12c871b0b22066c1938da10fbf09dc3ef400f89a614b468c80d1019e01bc03684011cae377c71380e50356057426782a1001e437442583331cc6076c1c5464d89a614b468c806b204e09746a78d5517de13341fc8d4d08a2236c0cc8ee885bb01ac16e8d3305ba36f42008dc285bb066416e83f501a603040358d751d62353c6aa8bef07f219346a68dc909513ac66ba82dd07ea034c06086530952341c73f8cdd080e37247374d079aea0fd41fd84011a0e39d46e4c4511dd135d681f8d139d6210042d4c3ff1d19153e30182fe89a7372426985a91aea344c0cc854e864f005c011832704593ae610283231a433c2c2c5454f87ea0fec2008d070a9e3ae46904d079c66341a75cc40107f6004436a84510aa23ae2690c40107f60ffc00883f51a423ad47f886d49a2716a46ba8d131d6339fc6a2c4091cf9344e2698dc90b5235d42a8854f00223b0c689840708123ac46a28ebe8a9f153c1ff84010aa6156c763454f9cfe3a04204854f1cf935d62d48d75207d1ede3db9028a07f01ac6a78d5507fa354a6bac4d30aa235d281cc7030ee140862fe86d49d770a840f1827f0fe2026c1f3871f1eb2062275bcbf907f22fda71bc6931fa63ca2719c025002e1a1c1f24d7580d6355a6a2c19908a21b522d4c5a900d6355c2a684d28e733fc481042dd81a601ac012910b05ba1ce269dc06b1a9d196e3db86b08b53134c2d483fb080a155c2a68ebe8b53134c6e4854d00220fd401280171d020ffc2ac865b02ee)) (q (ReplayFast.packedGroup 6 0x411e30b8b9ea0870f7c8045041893e036a81fc6850dc61b52816c4b50065409e16483a2a0474174358502185e20a6a80fc69906ee1b6a80bc6930d65404e0e180daa01b04540bf819e8137159c347809a9ff73cac39947e986e640a479187328f831f043f44ff99e123cfc8144ff184ea00c488447e78d1e1f9c7bf4fe19ec237266e4882e9fbf13f45ac4fdb8cfa19c42714fcb9e5a1b6a7e2c60d1ea93eee1bb8a429f6f03e42544fb1a06a1ada440c68d11021fda7cbc7f51ec7200c31d4f618d2a183436c4ec7966e18345984b678c12185c5b34ec38c12185c5de4ebfa036205a75dc4b70d053ac63cd839a9d2f330c1d14d279a4e3552011c02301a209d2475c68511d53a2606a81de9c97316479590309c830fa42cc45dd8ace185c2ee4e338c1200426f0c2ed053519463288b6a9bb33b546ca4dd78c123d526e7c05d08c137363de88310db5372e1f182290b25372640c90289b67198418f4d958c1a34d26c1c1af01b535de1f184609aeb0dcc6294875800621d26b5cc551e8d34761e98d1c9aaf1a3476c4d4187a6345a15dc77f1e1107d60fa82bb04e934fe177829a9a770df47a28d39a09a1b6a698c60d1dd934be15f8630895f039c2574c7f8d3231fa64ec5f519390ee610f83b8954b041455247398d2a1ce2689cd951b05341e0338d6a8587039416146798d2219e2075c09101d5309607b8c2499f3038c04e4c7b856e34c2639c1b51b9d302e0718c0a8fcb00dc3f2461f88ca187a269c1bb09a5241e1b5890698e306c47d84c65837a3eda631c3771e612466045808f18e631c40468c6520be318c8508c7b0cee19bc48c4cef8d7e034403680250d82034c884806f202601ea640c5f31901239e1b488e698bb1b8c7ae4c41825233223b5c5e30ed51d5e15d875680ab015411640058b2e0012608c08b011a31625b2c483057e036a48cc5970b4e2192474c2050509220640c86b28507220414185fb1122180c42f82d103b221ca41ccc5711150a0e044808d107222442fe85f10bf2217c445888318ae1fec3b68282907317d4445883910ca23a462b85af110523a63fd876d01120234141860310bd20e62fa888b011e181c7bf87f5100618f2286c50d09c91fb600d802f07c91f9e62a86b48f5f18fc68686b68f531a041a8462f89020afc2f2862e800b00143f6470f8382151233cc4f3095a136a328c60d0c122d922aac0370aa903ae03580eb0fcd192e0b9841f1f7119260f182ad046518b62bd803280231a34008462b8dd2195a30fc3b70851155606f8cee89a711fc80644918bea15f421c85e688970db43739020864f00e467c428b8c56036431642878ac22fd4306891883271c0c3aa416d8806038c23384f51dde3efa09ec0510836021205cc68f0ac23e5c359409ba05a1aca039c5971f750186335866709d9004638786d8801f155436a4003800601ac008800f00c205640ad8d5480c3003c09e806d00d634dc2008de4801f000c008815700d6097409e83f500da003c69b8c4d07fe064c7f0400f800600440ac800f00d62fbc008815704ba04f41fa8ff907ee064c6a9400f813601ac008800302b22fbc0ab825d027a0fd403781931aa6119c05c80731ffe15642a68d5703563fec00786d509a60962007c06f00d6350c06880610046066c1b68d2f04da038c04e800f1a8d01ce037806b0022000c0ac8d4307ea09740ab8bef0326354c05c8d4103c6026c0ec8011000605647fd80ff027a01ac030807308ae112c6978d5101c602741dd816c8327034c06780c10c92155c80f84a881730fd43d4407380de01ac008800302b2350c5f7815704ba01b47ef80730da9026e037806b0022000c0ac8d4317de055c12e80cf018201b401f80471a5e35340cd84570daa15640ef807387560d2c6e58d4a802304f4001806d00d601cc69b80ff0022354c1fb84671a9a0a1c0d584d50516352405c832700d601cc1fa800300da34dc07f80111aa604f423383f71a9a0a1c0d584d5051635240c98737201e01bc6a18bef04ba034406080611fe21ea46a081e30de60eec6a8844d075a34bc071809b19c609dc62082fe864f01cc035813d0022354c1fb8ffb1a990a2e035806d1a6e01bc6a182a101d23fec671428780e601ac0088d7500de01b46ab854d00262414143889b06960dbc3db428780262414035806d1a6e01bc6a183370f6d064e039806b027a00446ba800300da34dc07f806f1a8630bc0ee8d570a9a004c3db8904817301141298d40802304f4035801100e60fd41938d550aae3d847b7847501a6030425486531a9201bc6a18c41000635340238bef04ba018405c8d2f011203842218fc5200d02e6069819b09210046001806b00da01cc69b80ff17de097409e83f501a603042298d2f007e11146a8846d077602e425480110e6e064c0d18d3f031e110a008c08900de01ac6a180d100c2008c856900f0de6004421581e31a8e17446a0826f04ee0a1c04d80e11a91064e039806b000601b469b83f5027a02e424380ff027e132c26886791aa902e6039813d00060454036806b0aae15446aa817d1a32355c266884a80e701cc07280df027a0ffc1fd80b91cb639542298d92817301cc06f813d07f610041fa80d3018202e432984a90326114c2ab8e748327155c6d040b980e6037c09e83ff00d609746728d9f0172192c328819c8173) (q (ReplayFast.packedGroup 6 0x475612f835aa3a7386c6d0827f1cb906de0db814e81633e0c058827b0e5547460218cf8a39f07bc13951cd836e04340a651cb878200ca8e4c0ff027d471e17a829aa38b0af413a51c3a21601ea8e0c351069a06f40a744eb8ae213aa3bdc77b0639455e34b9156842f0dac10b51bf86d619fc3389025120e0cac27181bf024a0532869d0d30a5546f627784e521a146ee1b9839ca37331041868352a36f10dc22c435386a60d2a8dac1830a4d46ce12f8ffa842f085c8d191b2a33f0dcc8cf51b3824a0caa8d8c03900e946be3d885d6a35b0d448d5c1110d0546a672e8e1b04f239228d3c6ab1d7546960928032a3470c3c1888032a3430c4c8d0517980de03448bc44e189c2137434144eb89d617a28d0c31500650ef60c883bca33f0df45585173830a14aa1afc3730dba41341af516da2e645b28cec6ab096e0c54341519b833e070c76b51998a5a37228cbc0ab08b946566aa85551b41464e0948330a3231a041a6518f86e634e41af518d964e13f457d518b86e61b6a8c4c37306b5461e0c1852aa30b0dcc1ad904d0dbd460e352917e821304240858682a2731a3489c5181818e035c0ef517f862a0d328bec1b50a8d404e0e790129ff740c41b98ffa8c8b383c81444eb8ae217dc2f6848106da0874149864509d545ee1b98d94a2f301b40678391069545de25d852689d70db414985af09d537266e49014a2eb0ddc7aa517389e614044b3517183a645be2798501131545868b084ff09ea2d1a5c9c9b709ea2e4a8b6cb1109ea25d2882d105105945ae34684c1214145a627e85011255459e27e850112fd44fe013913ea2cb13cc280892ca2c7111c36a5161930613c44c7515f941e13d449d4d219a420c72604c4e91812138a8aecaad12e204ec5864861800621828adc25b22a945663718cc4a2af1a545c75155884e176a8a9ca2f040a2a628a8c1fd04b1453e11e8350a29b158c2ea514b827637928a4c2d12281451e8968328a28b0ddc1cd51438d1a1ac48898820a28318246878f34a27f00640978efa9c83181c720513d946a081454f4f63894e3d8a89dc2d11fb144e634b8699159944de7eb86daa26b128c24a80daa2671a9c341862d8af218b2898cdc92179196e346865aa25f04c41a5400d801a161a785c2a301d23d9a68bc6e91e1532ce6598d16a25b083c10f8032a25707f478651298d563d2a66ac4b519a9412e825848a8e371e7438d400d8f6a0032893c21f065d417e82f9110a05f1a4c81747e38d621f8c72c49858a0213cc4c2512583aa036a7adcf5b10011e7e30486971fb102ce059879f0a65198e08d8662a247158c25686650fc21ddc68b84c7064137c6125835089f304ec27c83e91be14486181911f82360c7a88ec6f708e2446e3d98428a2333f2472c4f75a2223dd436f511783fa0ca288ac7950e09444e3cd87049b9b3734888c5630bad402e30b900aa21f049c053819ea21b08146c5439f85a20e7a3ccc799073544261ce8cc399860c7a882c4a71f194106249904080a7014c09750fba1f62cf427a897aa207031c2a347998e121e62880c4b50d0543fe30490baa1fb109c1e68458a1f713c427f8984a1f3015c0cf50f78c12407a87ac695168143c6168863ca1df182434c86d8a1db182416890baa1d7096c2eb4d0da17234347a350e9903a1ee42cd50e78236260a872c6090c75334e343856f19a5438e1ee8592a1b7436c4d150e189fa14044bd4d119a221aca6bbc5ff014e35da86fc5ff003e029c1f19066a1bb159c30b85d6a1b713fc5ad50d9951613f452f50d789fa2ad2869c47f0a8d39160488097017e033472248478006211a868d0d109e613f459e43999bca38b46aa8e5d1b8639a4156833702b203941cc50d196b613c45c050cf8606026a866c5750422164a865c5670c0e175a864c0bf0192077a862d0c509f6140c59e50c592f613dc4c250c38d261a4455150c1833e03b40ef5067a0ce117a078c0f1095142fe168839a84df0acc13750bd8c124052840c6a921013f667ec86daa177343c81450b98c1a18ea85bc20521171a348459028a16b1da440b50b3829a13b22bdc6a90af61a0a121c67d0ce6090c2d350b18fc61ac2857c19708c142a62b39096a14f1a9c34150a58c2e41ec7ba8d348e0f1c1c3594ca19942146a851c6050592195a850cd1b1f1935ae6b5907a96f312b45bc509f82363afa84ec05d07c92206440907aa137185c34a86d8a05f0c0c8174ecf9e423b3a331c4ff0cc5425e1f484f7212e1ad284cc7a51029425e40e87b90b31425610285611e333c647d95093840a42462b0868f1db1423e2b386171c81422e40b8779063a198476c4f0b85f60ec2191cf0b064542162b18d56a1071aa41a85035a06a3b42315c2fb0c553cee35581471e750bf6250855c816b0bf405a508184820d3283fc68f0d6541f61028fb386060c721e3c3c71f6541ee2b386170ba941e60018898a0ef0bc414943c98792160283ac4790902195a839c6171a6920a64148834a06b0c0c81a5071858a195a836c479095141ae35085a6a0d31a9c2d34de186ca378275fcebf0d69419e884847908c1418e06b8392989f1a34627506186ca23aa82fc7f70faa3e3246bc00311ad22a600188a8a0b70ddc1a15059805a00bc13a80d922113fc606a80d71fe1415e15e905583720e42827c17f18b14126017801f025d) (ReplayFast.packedGroup 6 0x8c7f152ada1623e3265cc46108ba0f342138cb8a557025404b87baa26f0dcc89b91baa5531a1c33486670d0a173c12685a6a5071a143449283153d4a9e0798d1ea54b2fd42cd81fd045e0962951c4350bcd4a862d385ce8a83120429245218a421502666c0e701ca33320a0c0ff028107ae0f181eb06394a7e0f182369fa71a4c7e98fb2a53b198418e529b80f21d163a283eca53314e40eb84989a47348c2c244998d92126406d5297840a3f9a94ac1e325270a840c45291848a0962947c1a92391485e0739216a40f1a4c903528d886e1512945c7891e8914e6333866b036a06c427344998a7212624d5c951040a26aa944c50113394a1e28089a0931f29d408d898ea50b14044c35283823626da4d8c9b102362a621b0c30504be0d8288cd11911094a062bb85e89a23159c3038d10a4ff0b247cb527d821200ca93dc36b181d469e8d38032a4f3120c23f8c3ca4ef115c0ce5275806e3f5a939c0e5053e079401d827905ae40e41035251a4a2421a938c6c10da949be7c784fd216149b61be830706b549ae30485d6a4b3120c92c4e118aee3842934c755201e0baa933c4a108b149963108c3ca4c7025415f920aa4c32e3c27a89b0a32319cc8c8525f86fa2aaa002c4750009497606f8076a4b70afc13a4f339d960dc47995259858a18c209fc103027d495e0818180a4ab374413652539ba21d7a928d08d05ad493e01b8074a49b04440aa524b884e1492924c30706b9491e78489caa48b06fc0a95243853e0b7a920c36d0bee40fa91fc5cd1f7148f607981b103bd43060d890c0836f04340db523b809a04ba91cc0f303bd48de0a981510186006c0424fcd8be63f3291ac06500ce0d02919cfb904b118762fe861ca46304140a8522f82363f527f2c0e51fca01da916c05d045948ae8d1803302460caa8b2c5011261457e8b2915e8faf14cc0c08f9d0fad48a635f85f511d53dce3068bf51f92129c1b788031ee5201631d88050b0919261c786492175489e442864986de1922912c25b0e653c2e23481ad1e15488e1b7822f0699486e3dc8830a3e70d8c607515186c6447e1108c0ea15711042924fc99b2a3f245fa4f6781d211a47b34f978ac61ed43de921b0b0d17567cb85d489c701746cb42ab8556138a7e7c1af012603e47e74fd780c642aa7dfc18123e601d2697c4731f7d0fb623683bb07d907e6138826d03f2179a1d2c3ab074a1b522f2c5e51a5d3f362b885e89137226c3ca4f5385924542482ce2d066e39a2480c0e500ed23ee3ca91ba91ef318c7eb91ba91cb1ad446dc82111931e6c8dd42318462166a457ce6d0b2e398a44dc78910ff0c141ae484d895a135a008c605002114362cb801080931e241ad401380da004c482804911b6488c47d9225120222bc43f88e50d56226c181860d2052000c6e48817119214b43bc850d223e2132457c8af0cea22bc3408013120a4894480922311f61a3c35988151daa012446d806d244d22be7e688af0026241491188fb0d1e1acc40b84a71ea63c3447b81fd17e93f360098905244a240491188fb0d1e1acc40a8ed50092236c7e6864d113523960098905244a240491188fb0d1e1acc40a8ed50092236c03688e5244f13b42968f6091cb012446d84b311c93f363558fcca44b000c2e588c88093012447d9223800616ec4644dbf80de389c26a8e2e8c1f0c1433240499b7e004c482869100de01ac12c82c900262414037806b00061acc4648817103a172c2e284a70e12240447b8bf50c7a02e431f860f009212bc910cd430b2e353a6dfc013120a1a440fe80030d66232440b85c5094e2fd447b4c2b807636fc615521f88ce12ba90eccf700ed3c3e1838f0ea43744440fe825b052548663548fcc8c930b241d842e183c60b8432442878d2a0a1a708c5f11c2130ce0558c32a3270dac8c94dcb8c06372a075c1c101d53e262fa8f8898e30414638520f8d4a3f1e371920e986301947e34261857230c211dc26104753fbe2cb8d9d1fde08e290bc405007a01d26c2c08b1b09485674b8f0885e70bcc17280daa427013404248fd86d223f2908cce90da9483e28986bca41b0c44195520b81f221aa904c6031dc5481e63086b29987330c8dd52059b8635540ac8de4a407035406b86309027397470d8da1102638b2900c3731fb147fe048809708bd47f604980970a5547ee2379004a34f46848d351f9860a0dcc3bd45758aea084411e831303f547de33f8671069d47d62ba8211047a07ea8f9cf9d0e25455e3469156a3e307041c84c3b8a4a14ac61d81bb01b5435e86b8ae0a3df031474451ed835e3b5a8f5c05b025d47a60c28121033d479e25a83caa2031aac880422b85320a6c1738274842f08ac10b51e3960a13c62788b10a397185c772c5671dc93f2e1b98fcb20613e8e12f8ca49d77097c1404e3d831e1cb271dc4f309fa2bda396c53511691ca67d185d681631cb405887289c7309e41cd4e118c4217a2705c2790e6538263538eba9c0f0efc0ef48dd9c7223747034d8d9c92397413d8da09a27344c71d8d8d04fe38226cbc0972395364636091e29b0f361c71e8d9704fa38426c3cd8704f209fc6c84d879b0e09ec70551e586e60d728f1d1a11e0d4786461852923bf11ec2a351dd8252077a2eec25f0bb945de0c29176a3b70acc1384f0789663c1a8ecc2b3057217a28ebc2b304d9)))) (q (q (ReplayFast.packedGroup 6 0x1e6c85c8a9513920cf219dcebd02721b8c54e8a650d1a1bac52a8a9b111613dc3588d0d103a205454a87ad0e123b543c0863f0c760b3c16a86130676103c199800f082a0de4298865a801f1b3436486c30d9638ac0078e2c881f04e43718a9d0d1a13dc35888210f361bac52a833d9f760e7219dc4f70d1a221c445822f0482290c7dd8c63067a0cec298866109aa3ff476c840f1836421a444c49b111127262848f4a911b3af454d81390dc62a743758a55205220843cd888d0c724142446c6e3153a1bac52a86f586e60e3a1cfcebd02721b8c54e86cd0d962a6c1cf85af043a2a5430690bb05921bd21cfcebd02721b8c54e86eb14aa2a6c4e482d1217618341cf488982721bac52a86e3153a3af454d888913920b4482e90289113402409c86cb111222341f083db14fa465c8bb84330066317c13282e31ef93b8e120834a827304e49b5439f8b5e2a5209cd3670272076452a83731d7a2a6c7718603073d3b8e75e8a9b26d21a14771839f873e27229b5c1d914a94d9e54e914b8d1a236c35950bf8c1a1a547ad413983a642fa09ac139026a1bf285fc4870aba253427790bf14e2141c9b38a9ca17f076452a914b153a1a149b589c91d7a2a6c0ec8a5506e642fc3c98ed522f616e454a536b8c063b8c9b4c6c114f9452e46d8ed29fdb1a1c7f64fad86de3eb208cc119095d13ee27d914a9d7b172454e8ebd0dce0bf4277936783b24cdc52a4ebd8b922a7475e84f314e214d453e4ebd8b922a7479a8817094e17042e585b5151e299454a8561195535be6b78ebc900f0b4430688071ec14d961f2805708b94d8e9b18bd70c2e2f629b1c6090c1a2f529b0c5ff086e0f7422f464788fa191a3fcc4750b2e1fe29afc5670c2e166a9aecc3b087e036c9adc53d23693d8e3048f631f194d662f685e726af0afc3194f5b9eb618ea402c60d100925de27e850109e625da3b0c08d0ec1429e2b790a6a6ab03dc0ef535389d204146044d01a4ba037c6805351a6a24d4c4f14321860a0c829a9c1d913f14d462e48a010b7227f49a7c373269b20a46ca534b84b24d261608244a68f076428b534386c64d0a9a2c13b1bb54d0e19486750d7937666ec87e0a683183485d52e58be64b9298bc36f262d4cfe183880ea54b1584416882f094e1f64952533d88ce123299dca0f0b92283294ec205094e1de494e85869e83157c32c8f410bd14ce6979867d19254cde46d8f34a66b383c79a4ef59dea1fda8aac66122a91d963788764a48b137c9224d21860a3482684c4711a114cce02d904907c909ee04c827b11b94cc609681250c594cbe02d882aa20b015c41550efa20a43ba996c609222130fe1fd8c3ea65711bc2144ff3a5ce119c7f94c3f987e0fb2994c25f219540b6085902c9ce3175c738835aa64f31b41139300a64b1b9c65e53238d12468c8e186829e971a9c1208f4b028e1a0427440118022169a990c373154540462fa9010a63f42c42c5531d806209b413982bf09214c6e0bc92bc9f23129c3bc8f910b0d4c662fd8c9ea08f411c5d050218bfa086c8104cbd8d7e32f2796cfb31e5a407a311c6250c450da61b491a3065d3cde1b191f300b23cda98bc25b06b51e663cc863ca62b0da410c8c0e848f0d8c18691f3048e0ec25c0c501170134a604b847f1a514c4e36586d307612e0627a8b80a623126c230530f9bc637040ac8d52930b26144d15205a40a4c3c6d8815f1a6d4c3e0ae815b1a654c363398681069d4c2e1f4859ea6130a943f94d6f9ace10146b753079a2e173a982c5770ae2173a402c561100942960bf83570a56109c85253038c0e18ea80ed01d07214c063008592a5ff0f342138c32a5fb0df4183813b09f60cfa97dcf4506fa05fc646865aa5f3097c93652798bea1a9c3398c9318fa060c93c52f78ac640ba93cd2790a8d4bd60e08546a5e710ec60252c38c06465a8d7c67f0ce20d32695c6070ace46ba63ac469035a1f2a3a5c2c51a551d261b38c748e430df4961434781fe0cdc170400788d2038c0c0874b0e920d1c3908429000e0272978c3631e6d34261db8d08a5df0a2c31984810bd94bb621a92e0a5d700f42028eb4a5d305c40a752e787fe3ad25f3c46707ee2f9a972c5710b250fc607c864308fa0fc2435c0fb10d5148623f8520a5c70cdc11952e18bea30f296fc03d095d1e463c8875c84870c4c121857a90d70ae443552dd82e24002476c3f711d9191e32384a8a5b7374413a43f1883a0fc296cc0e71fad4b5e23283b708554b562bb8cfaa357043c8d54f8784663e1c844506f82e241ba66fc82719bd43860df814e9d6b039c03b4d7384f21f72643cc9110fd168e64384ec8b43168c2d04d679ae6359c1ff8eb49ae70fdc1fd8d72a1b7438486d52d386e62cba968c37306fa2aa292fc37324bd4b3e1b9837d139d2f8e0748be2a59b0df455352cba2ca2892964c4b318f94b1e0d8814e8553023415452c587820f92961c37312a54b0651f89d7040a2b62835c57720d54afe2a28ef901b54af607a9212a1eb1a5c87a52bb803a00c41f252b982523bea95bced11e463b2a386c091012a1c3295ac50110a930c6280885085530aa461851af9d76097c8d7876697db2fb42f54cc3860a330a722c5ff1c8a0f7c8ff52b38dd2325a7a6c0cd0196025c04a8f4c98a30d9462852b1806200bc18b52af8432464a011c2990536) (ReplayFast.packedGroup 6 0x348e0e9801291cb01bc03582c904420962468c8b311ae000c44c869301a613bc47248cf8d261ad440b877900de01ac181831d1ea6408a45fc5830006226406880cf00de01b4012801707ca38946ee833707263982459d179116522ee2b084ad0d360f4c69148b38b92170c45985cd01a601ac34c800311aa232c45d901f10621c2431e82c90b724a9446748bb80de18143068609119e41ac46848b38b9a41e2455c56107d2161448a873891531584874483ba02219f463e40d3802622ec45480d31156141487c40d3a35a22ec8cb88bf0d1a1ad440a8ed51152471c45488b3235a22ec8cb88bf1076469c29785310c6e000c06980d100de01b403585950c1a3f143198d7109aa375469e8417083a0ab46f78df51be535c6001806f00d638d46b882ad082e10747598ec11beb00f496c48b3a35a22ec31b80d301a201b491e88b30b2a18343198ec509aa37d2459c8b30b7622a26f5c4cf1bd548f68d688bb232e22fc34686b5102a3b5445491c79ec2469a8d6d1ad232e22fa8d6c8bb09de43e427988aaa34f16ec45951978b9a22a287cc8a900da3464812852d21f2173445f50f9821e3f84459410f80de043c83448bba1f222ea8b0c3cd099143e62e588a8a1e7016c87c417d80d601b40be50d584964a8284bc5e70bda0afc92a439581b20e520b3d02301ca059a843c1ad0165182e30584890c7528162798a04a0e300bc0108cc90772303a82ec6d308c1360e0498d829fbf3f7c6cf80e91b253f7e07080e31cb53aa63b68eba9c773f7c5e24d8184f23602278ce3b09e135ee044808f1af53a8e0648390855303fc1544b81a202469a4c2cb811309133e75184d5099e3a82751cea309a23aa2822c6c10d06401625d84b900653fde74a86391cb93fbe301931088d711ac87942a983520aa27eac1b50ab930f661e93589b771acc40b87f5061209e42eb4d118d1e34426dbc68f061134ce022881a96cb17dc2bf82690bd120967618bc0822712ec08947bf812a2d92000c0011b8912be04588248003370423483f51b7a1efc6998001082e4b7c6dd40019a66039c2348dc3000212ba3dfcdbd1b8211a41fa8fd51fee1efc24580e904ae36da7eac41b1b76222c2118dc29f83133c09f4fbb81be00127a3c0c301ae12a2707ce0f0d6131567a38c5521953dde27e89f89e9701ac026927c89cf12cc2734f23945228d47e48a2e8a6f10fc29b4f1f9e3e258c27989569e3f13d42808acc8a6f14dc2944f118b9a1462783c3db236d3bfe12a83309d7b03ec25443ef9d2a386c7468e7f07de38b2757ca8721aa0fb26f4c4cd099e37a2756c0ab0c06419a743c21d260135be21d92e0913705fc44d4d6d8c0a40420fdc57f03f50aee15d87ea9acf19747ea4d6598b23c8c358489b91360e726b1c391056e41c2697c39d208a40a261ec6291879343e106821b0065334e7338e530c7239b2667c3051b1532ae5df909b178531e6208902498c70dcc32d4c3b86e621fa606c6750cda19ec34092da954b0df47984a9d8d2a4d7a54dc2ad25c52a560da8c0c951f17fc63c4a8788da4012323c0fb0c8d23b623388ec94fb06c496e4a7183624ba2058cf9b016129962fd926694ab1afc9204a4381be493a30ec2f50c39253601b925c911b05bc91e45e589021792445c4cd1a5d1ea62fe87a89113107c98d48878be24992419c4b318751fe618a91ac845717f411547ef8d22425a3e8c2af1fdd1f0e00d8aa48f5f1b0478347a986ca471a2bdc97722c111d6189857a827f068c09f43ef83c601cc3ae87ab0b2e11d45f38e750f8636843d483f507de0eec3d747c383c601cc7d0871100824b9c6aa926904ae39723d4c1e300e61d743d5859717ce39d43d487af889a3a1a3d4c1e300e61d743d585970f5e1d5403483bb218e35543d48fb88f5f078c039875d0f56165c044808f1b423a1c2248e8d17ce113473a47a99e0a05bc6e18de5008a03fc379474f81c2333a309c2af0ff1159633987a889f313e46b3840107fa0fe46b244f989f2159420384031ad9159675684091ac513e66b78eae882b1d3c73e42fd8dce0bf2207c6e526850f56210841b20110e7e0ca845c867b0dc419e420786fa3f12087c6051b91003e5438207153a003c2a681d3129a0e7c35286a30d42290c2e6810e873f003c2a68207153a1b8c35e410f94ca2a54538810f09f10cf61838edc821f081c54e800f037e0554017810f073e044419e439f8d823bfc7bb807a82ab053c9078154867b29c434b800f037e29c419e83d5073e081c8ac8a9c87ab12b40988207153a003c2968ebd153613bc289924509b2334c3e18a9510663d8219ec00f037e0cf41cfc1d302a50cf65478a71040e2a7400781bf095a04c4342852d241e1a944a6814f0d0613d478f855f09b216dc3e88a65094e32aa19dc49b08b10c2668786b2840f003c29687b706e64daa09cc60d071d003e09c86e3153a1a343758a551d7a2a6c443888b111a2224532839f151e0cec28190291a1a1ebc40b881d102a208416882cf05aa129c38487810f3618ec309833d20ca1c0c00782071e221fbc7e085651db1081e33083091db216141ea8206801f1b8c54e902910421e6c19e8a951486090453286e3153a140c4458415001d0cf63758a5506f20e7219dc88d11120e7c547833b14e2253475e81390dc62a743758a55153640a440e88210e12)) (q (ReplayFast.packedGroup 6 0x35ba3eec87120821f7455e834316051f7679a8dd71eaa3f1440b8815104218143c487810f361a345a68abb24da451478782d10fb92aee55d8d6f157121e63048878969b2bfc6b78b0090e32d4c4388db916992d3e2808954969b2acc1be83070d261ac440b878906b6096c40a8ed51dda18145a88d31110a2d3496a8b4e9b73076445f4af98252130c6dc487196a62acc5a8887115f14116313862901b541061b9837d154140b66e88272a04f097c8885025867a3b2c4fa825f168510a63f087b12221005600a8428a047097c625501385c60bbc06d50058362054a7ffc30522193f8e8f6819e9fa33ecc7e7c1fd1ea53eee41081fd0f363d4a7d6c2051a41235e410879b102e1e245ac8afb11ae2ad27a9d027002d3ac67588a6891270db44494f2b837a13b2762c1b721813b068e690c09d672d8c57e9207156d3ac61028a0282870be40a147bf83fa01b2000c0010f7d360e0008d829d5300048224e41800240125c0c0011701343e0008d0e9c7300049ae40b5800202d23b2c0010ec90da600083689c6b00049934d29800234a26fac001205918b6000862c9be700048994def80024cc26f6c0012645188e00086229bab00047e84cdf8002337a271c00109c521ae000886a8e9700043a54499800212626e2c001224931b60008c6c9b7f000495f4db180024a620a1c0010285365e000926285e700041794d918002482a155c001055535c6000922a9a7b00048094833800220ca69bc0011b2d348e0008d90842f000410b4d198002468a67ec001226933de00091a099df00048204ca1800244b263dc00119f9319e0008fe298c3000463d4c5f8002317a1dcc00107712fc60008bf0856b000415a40db8002036a019c0010065311e129865693ef16e44be491f9e5641f248bc001015640246198fcf033d24161cd88f184b60b247be48e5a67212ac5b588e38ac64cfa46bc3711d960e6c12d82c905a23df44fc48d586e2481a468c1fd1bc1233e1b386e091971df43da8bf4917f074486d48b386ce48a2451c60320c121864308e5890eb121c43a489983fa464a449c60301560a6243cc70924fe18f243ac427188d21c61b886930d66205c41087890f363b2c1cd825b05920b447be89f690c33aa43f540efa3b203bc17f485da6ca3c52429c001200a42ac019484b8de21a0a423c1e119ed1bc600086f0908300048a348378002083c896857d20891ede2fa8ee118f90bde2fb86d485cf000409691a484570004055801705ce0bdc0cf8d83092e4b0c21a84330456159601691ec8a2304140a744d9a356053a267c5671c81004e1578fba80030004009417d9cfe38b42cb8e9480030764000413782363d0a08cc137035a0cfa087c5fb2565034e12f905e81a3181c87840cf859e01aa057c3711c723b2a037c36d052501ae347806a80db0bc400b406b8c0e0c22012c4cf1bd90086164801786da02ac301829a800702bc03a4001804a000c4598001002e224c42e80130a2204a40be4017804a000c069806f00da348c010801300d6005c425406b8a0a346429687b6802f13cc6334001804a000c45980d30002004c08e811507ea01bc036801709de1444282885d10961a4416e84ad10421e6c068852d00d604640678dbf1ba5033e41b806d021e11cc6ef80cf073904660729022821f01d460d8d07073901ae036806b1a6e13546a740d189de0b74410879b102a1f3c34884d9073a033c2a68dbe802f01bc036817d10ba005c4258d190a5a1edc010c36f06ee0082067c06f00da0dbc19b80218696210200bc69109e60b74410879b00de01b40359023073a0b241b7839880030c6401280030042005c00080cf01a2004c0e9884b025e13cc6e140d19166009406840cf9166000c0128001019e0346691885c819f3464296806d204a0c6400981d300de008400b812f1b7a36d408788530b2e3722000c3190042005c0098511025e126c2a68000804b000c45980d3019e01b40358021002e055c012812f240a3ffc800854d0a0a034444988e3023636c46de84d51b890346036806b002e055c010812f240a14142a6811901a2046c00040d180da01bc068411980da01ac00b8157004204bc98792050a0a13bc1fa86931da2205c40a87790f9e448443c84ad027613646ef8d371b6211cc08c40d190e221e41a58ed306de3182060c9051bc900960ab88b3019e03040ef8025031603442b288e30e5a23c22b2c8b301a2033c0608157004a065c0ef836b0d12034c677806f00da159409d88a3069648641b78917269a4c6448f456589ea033c0ab800307ea01b40358ddf1a6e37946bc9001006e487c6f140d181a6140499b4025819e03040ab81df000622cc06980d100da01ac9028cc909de14141c5933700da238c45183732689000e01288b311ae034c06780c11a46211c0ef800319de14042b288991da2233c41088750f361a241b588bf10c21c1498c88d4917f0dac34483cd19de180c77490088acb01bc0368fad0695009669188cb116622fc036806f0aca235c06780c1004a005c42381df07ca14044688e749197033c45988bf0182348c0ef884700da01bc2b2806b11964814468c54d1941232e45f8d230042005c0cc911f025d22fe00188bf1196234445988d7000622640698d2300da01ac42392050d2601bc0108017025e140447286b51bca38b441083371d61) (q (ReplayFast.packedGroup 6 0x2eb458d8ad5206a2862008c01118820cb242bc0cb1d450cb6008830d0d5209041a68351037a0dbc2dd8689065a0d8c8f98f3718fe1f0c42b8f551bae18144c388ef1e6e0904354862d8c5a169a42bd1f303fa0c343548241069a0d440de836318fe1a341b784ef12ee234c2818857223221424bbd1f3041e3cdc9788df512ed234e4699119119925de79b830d0d5209041a6862d1f0a4964834432d861a1aa4120834d06a206f41b78689203a044c26c81b7029e19f42af8105065a25dc0fe8f351bae196c40b852d094e149c2c38ba082270c343548241069a0d440de901d20a60efc1c88113019617624c3c6c11c7e12cc6f9465f84aa1caa2ecc30d0d5209041a88689029233546504113865a484c12c40118b761abc23b801103a21762008c0110b76044c357847703b21a344c386b110421e6c8cd8ec1130e466c34686b1102e1f1c3c484a715f20f4c68e858503fa37bc32f84c9022a0dac197868125f5261e27b850312ae24b44c3898b060e0df412f86090ac639c2089c0110b761abc23b90c50d1a1ac440b84a702262b747c78ad88227482c5be92fd133d00462dd86af08ee004408981db0bb313f434690b523361764572519b9e6a205c3fa8dd70c124b4481392cea16b1a3457c85d991323472089c0110d4e16ec357847709fa076479a88171042129c3cd81130bb23e3c760d22b13b9044e79a881715f2044c8598defa0b62c6257ccf35102a3b54346905b15f1044e2538f8e802316ec3578477022613f41b589070252464c33f83111df607f465090b50d4e10dc61c824b0a5a0042089c6a70b761abc28f8113113a4684018919c822716ec357851f21b61a9c23b919b0966465c360836b21921a2434185791bde0cbc760811319414906254845aa47b0dac63f405b843e016c198519ba4322b3c34986b1102e129c8cd8f8f1731466e95b8b1ea16b48648cd8acf142202643498285216a1ac2914c68d0d5e3c7c35888210f3648a4915c705155948a634686af1e3e1ac440b87f522862394554522786e6375a90cca1104be2e62905c37d1bad481e3048803105a489c31e512b8abe19fc8958586a3db18248784af9a5a22be26b8cd191ae11d565968fa915211bce08b81888963269c87b896c83131e0409d8edd0682078c15681890eaa1bcc2b684b10cc946768cb8f0d192a087c8ce51758c1245d28e3c00f21ee294a6b8cd71005a21028d6cbcd1792185c8ba50b38a6a42ca8d5c1850e5939ae2798501131929ae2798a6a9ccb376c0ae8d4a9b330a847f240079cce39947358df9000e3662851d0a315192b0e2798ac2a0430db40529020a34f003c52589bf11b228ea8d2c5671d914516347914492b714044ad499b8a0225ba3a4c501133517e62fc86870e91468e1028ffaa28f451c4a951a1a2f2087c1079166a1673a5c2599177216546766fa9352a32f1a041888c08a2f30dac6098331025a34628b3c36b05ce3464195514792e24be449451458d221a4c563513585e244ce10e8016a25b2f345738a27206a2cb2892c2212325441600792f91395440e4f592f916550126024882ca1f31a3436d50e997822c9456f903514454306344890706d619ec98c50ab871a4b44734503584be4ada7ddca4112ba046c7844fa99da23eec81a4f278d260c0c79345d9a66e2aa21b0c25f06c23ea42ec4ebf8236140475f4edf8dd63b7a851c6171ea941e61118211006541de296924aa0d70dac64f4ff785ce3322787c6870d7e15c48ce41b983722dd2252c4a5092e036a705cf3510421e6c40b878906e64cd47059050931313cc94247c18a0213cc4c445898f821622759cc7106953a5e259935a83f307e42f54db998fe0d4264bc0c3220531fe186814f020a0caa5b4c459220a11725a7c50109fa250257dce972061044e0c2811295f3221459547f98ff2470255acca123e52ace80f90a3228928e625080172586402402e92c492f712d46f948f79fee3a323bdc219002d139e0fe802088ef04645ad81d9040f04645ad811908ee29a4582838d157e0c1c1be8b63040e2d4c3608cd708963ac43bd44778d12081c08c836b169a2d4a19fc53509cd046619f8119117e046419f8a3903a211da45ac4b325f511de63f852d116a11dc5a448b592f64bf459e47d78bf6325a23bcab311690cfe0ec8119947241041c6820702322d5457d933721b60cfc52f8ca70ef21e2483e903124da27e40fe825b0bfa0db483b433f95f24cda08cc2072082046451c4133840a1dea08cc30703a623dc4b2850125fa3b4463f8f55067e046440b847702661e243eb924891ef4cdc27788f70a5a0bf2559c51f239a139209bc501026d28e6103868d156a2acc51c81d3169e04dc4aa4ab386d61a245598b4d8d824c6255dc25f1b99239612f932c91af0bb49198de090e332a4007420790e2081c5b18b6f157e1a641be88e50f1e235a472c8350db63654442860516d235bc5b648d786fa1a647a2926d02fe096c5ad872d26722d1c5b684ad110a158c99f882c8fbb15dc9794207840e36e4438820720823acc3ee88d720511f760e9857b195245ac8b3420790e21f741038abb157a1a3479a837d102e196c3c4852d1e8a49b40bf825b11ca149a55dcf35102e1e2455b837d1e8a49b46eb817f04b6076499c8b56956f076455a420796c22adc1be82071bae3d545ae8b5f0c0a) (ReplayFast.packedGroup 6 0x3b4440e87b9216a13ec85948e39da2205c3bc8f29224212fc8ba8aa283273b4440e8709102e1de434981930ace449c81784bf1e511da60f6800b1da220843cd821d1ea5002e357801503da227c76888170ef21a4c2e7811924de1da468e8fb300163ca23b4c89f002a1abc3b485ce913f1a4c35780150a36170423b926f215516760a88153005a035413a40cf8c2e1fba036c21900d900562e581ed127a00442ce88e30b8a4514358881d0e12058c00a80ce82c72b2c56380d113a5033e57389d901a22b8a00ad1450d62207438487b9102e1fd440a83f50fc6158c9568c5707a20f5c4c381e7098e033c00a914315d900561f580d1113e097c18580150bb5033e35888210f3620743dc892713be276c78b83eb019e0c2c7d4816291c724f42e58011228a1ac440b87f50b3a08642e2889311c6096c57390cb15c5058e410879b103e1c2c78b813502c5255e4eb8b4d13a924f62ce86b7102e24f44ab8a3b0236359c7a1493d8d2216744c5893d131a17144ae498d8d6e205c3fa88e3216e249a4c5c5c5095a1a442e581ed0b3a262c09b89b9228629124c5c6b7102e1fd43e380ab11c6290456c811b22c23fba471c7e30ac60624956459d8b3a238c0f685cb22ea2632471c1ed0b3a238c00885cb0b8a3b4440e8709124a2e1c5c188f12231249676888150d26262a471c59d1da2205c3bc86932242238c2e28a6c91c71fd43c487e30ac64ab40fe83cd1be6469a2cec9250022167425685c51da2205c3498aa911c62692554ced1102e1a4c2b3933e924b07b425685cb0b3a16ec2e28aa31da220743848aa92606121c4924aa992964bdc4d249259da2207438488170fea159c0688f7f205e109c9618924954726bc867894e8b3b07b47688209902a1e0419e41eda1861ac440b84a703da08245508f8f155216bc5508aa321861ac440e87b91556133c2e08aae84131abc86186b1102e07b428d84a7041216bc08c859d09f63e3c584459d9f1e25b2104c6af21861ac440b81ed0a36207438487b9094e167457b8b0b1f1e2c2481c83190442170458782091c35167686186b103da20543e7881d0f723bbc4b78965095a0cd62b3809b07d2167419a86789ddf07b4357851b09f507b62dd8eef154612b41fa90c30d62207438487b91556159c1f5809b0b962abc688860700d64c0c14f81ed0b3603a4119875d0f42122a777c5bb07ea430c358881d0e121ee440b87f50b96471c5858b0f0ace181c7bf806b2606166423283ed01d23bba8e3d0c30b8a1ac440b91c7165212b4471503992ce3c9c52542098ace08c4688860700d64c0c0f28dbb01d20b5c81c8208a38f1ac440b8567237f12b499f44fba00a13ea835c68920d5242e48586b08c33158c8cd43eb8ace18641f585988463159c30d8230a33b41c455e519b83123e328adc3cd1be544b630690f0a06b1ac440e870923d9409640a8781102e1e2481a90251255449e4de80d114cd283646c8a0ca1671c243dc8a7301a242ca88cca0701a22e1a432c8151daa471c54b419390ca298c4be8193168123c668888f100d5064e40b8779102a3ecc0c98f28a1d30a4c14d8753246542d64a784cf128542ce4df84cf139541c62b38d110c0e01ac12d859b05920a441179232a0d32b9c5718ae5099e2b12155c0d9055504663578118a0a71b04560422b86da08aa7f9c36b20e111ae074846a9f7b1b946284a9581f22a526bdc08b1af504d60328134868f019c1a342e180ce0b827d4c06324390aae06682aa9f0719f48df4e39896638e27bbc3ff1fe530fe01e8c3e84f70b2413d4db18a0a36c23e0c7c124c13b060729250855f3e0c9294005855e0012275c5f709d53a8e7bb8a249c6b239c71a44cf8d36133a10bc21722f11da600885b50b5e1da418186b7102e3a8c6518fa9245e25b2751c3030d6e205c7d48e3ba45e25c23b4c6b7102e1fd4253800f0ed234726f7c6b7102a1e0485b8def13dd328e35b890b902e1fd425387698ac61bce7c683419cb206261e681fd1be5045e57290b713b9002e2ca800b10421e6c40a8ed5102e1da408b8189032612c44d44193808a1e0418192350de50626651890a822f1c145c3400b9266281c02288150f020c0c91a88170fea045c09d81890682002c6358fbd0326082a6f9c89322b630ca6f7c93713ba0cf45054ded8e0a293269fcf2f001d34765208a9122ea294264ad23102a20c4464a4b7f8a0213f44b24b7d8c06028c69f401180222be610c88fd061e2b524bbc29b12ee0a6256ac893002e25de171827491df40a443c881c802316bc2da801080bf0f84053805e86871a24997912710550cb61ed83e11bd9044e96883428023044c620811303a2044c008832d03a62dfc874432d80221abc477868d0b7611dc27e832d225a1ac4396926f102e05fc9458af091df43a435785bb1c75044e00886af11de1aa41868241069a0d440de811306c647cc63f87c30b76076428f890312ed044e477830d0d5209041a68351037a48f42dd811291df004434688ef1cd61ac440b878915aa07644694ad58d1a39ac8968ad5266e2aba56acad520b62cda56ac6b1133f20544c5c307130f158c85084bd0cc923be35788ef03b2227435391a1006216ec28f919c91df004434686a711de261c859832c930f140426089b3214226a2477c68d0d66205c3c488d394462f0497c8ade865b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bac578917b155901b6067800b002a2bc455686b710421e6c036870513b901b6067800b002a01b4578836d043a18042d785c515d643a434782c9026901b6556800f0d6e20843cd8ae5022e3f3c84540158b82033c0058015022e003c344836b15a62d3456e401585e21dec1b680cf0016257c00780150d1a07f475f400b819e044c008800b01a23cd440a8ed5027601b48a492cf1bad04ee4e78aaf02762aaa068caf9022501b6576837320e5002e0678113001601b400880d1189e1fda068c36b0d124c644ab838d0d8201ec56884270bb9002e0898011019e064c0058aa70d6e207438489d715be034456d400b819e044c1b5800b043208c656780ab0c063ebc5be8e970045064e2e080cf0326044c00886b7102e2b643fa89d715b6097c30b9110832701b4089c0cf0226064c11b8231244e2912118c2311c16249a11bca3712a608c608d8f2e8327170406786b7102e129c2e587790325044e067836d0d6e205c3fa81130462087430085af0b8a43a4164914115da224c2b3861721d508c606786b7102e1de46518fba82270bc42e081130b9628e2089c5c106da2b642b181130019033e82d80ce84130ed47bb40cf8412033c59b88b9116e25c434986b1102a3b5440e87090016132c118801116623b1c6ca8f61217242ec1c1838501d211a405942319e4e003a104c00b019e0824118836b0d124c641c6903684631a4c35888170f1222d45cc420984121a4c06786b110421e6c40b87890ef2003c181831d046202bc89089368463003c890897084130bc43bd836d0d26033c35888170ef2003c7d9811383fa00562da8014819f416c34982090d62205c3c480cf0016132c0898011046e0c2419e881d0e121ee440b87f50d26159c30387e704624c0c2cc859b0c7a31ac074846500d214348438dd686134be44f8423784420dac300870d19620f7410b41138412033c00581130b5e1a4c35888170fea1de41848c2d084e08dc7bf833da4be375a19ac28b1d29044e34986b1102e1de40894309949a44844b441138226293a11bc973026e295a104c5c1019d044e890896a819f033c0898925041208dc0088308846f1a4c35888170ef2347489091751351082634986b1102e1e24881413b84be3152089c0cf0d2604ec35888170f12044c881413b8d261ac440b84a71f1e172c08c40cf8412033c09d8011046e0c268ba91ac846f01b409dc0cf04123b4440a8ed5102e1de41b68309046e16d409d4309819e3b4440a8ed5102e1de42e582378eaa347489084b08413033c104801116521a4c35888151daa185c9688d3484131a4c35888170ef225b48908a50802b172c00a4203a2b63e320f6c675232d059e46c8932827700540fe8fd306ee428a067c6931215005617885fd21d1002e00580150022033c556895f15922bac769881d0e1204ec57c89dd225a1704578413b802a033c005836b00222bac8a28689027627745698add0d824c649148af08277086400b82c905e22bc409ac60d0611033e00a8011228a002c35888151daa033c09a8015019e00448a2800b0d6220543e78ed502ce04ec4d685c10405059e008915d166219e41f485c5160104d65c58b0d0b8208da067c0150022451400586b110421e6c40b8135019e059c3c48b8b14162e142b080af0019059e0058015002245143588817095a059c4d689a70ac24cfa0b3c00b002a00448a280cf0277451410486b0819f1ac40678816826b0054008800b026a04ec5c58b4302ce2e1209dc00b002a004409a813b12fe26b44d3816787a602e209dc015026a1abc28d813b03d904d60058015002245143588135102a3b542e58167171608de3268b9082cf002c00a8011228a1ac409a85cb102a3b540b389ad040719344d94167802a04ec0b381ed8432224c2ce8de482cf1abc28c86030156058e20b9310826b205c8a280cf96622c345958561237d0056005800f002a257c564811b0d223d0a00ac00b001e0054067869306061ac440b88210ef238ec3cd85c1224226cc3828936819f002c0078015022e003c34986b1102e1de46f79121134d0056005800f002a257c08d8d3e802b002c35b88210f36205c00783031c763f3c7d8400b83da0054005813500224514358881d0e12059c10185c1067a4514358881d0e12058c0678aed2292276a067c567019d080e57c813482cf04d400891450d6220543e7881d0f72205c253800b0d5e005428d816702323e3c5628ae3095a3ce429682fd15b1059e8a2811924de41a209ac00b002a07b435b881d0e120cd42d785c1228a08dc0b1833d02ce29144b08135213d059e35b881d0f72133c81a89da826b12b435b881f0e1620543e7881d0f72205c3e38a4512c2228457689df0236159c1f587ef07d207fc10181670992186c33c83cf02690cf655c89d101a22af211bc5af228a17042c186b7103a1ee410e8601046e2b2c8388ac6846f1adc40e87b9228a0cf4357851b1c3609dc11b836d21d108de12b824d1aaa38b401d81e304161d347d0823711be159c30d87ee867b467455c433580161adc40b8779094e00540c9c1191f1e3eea005c01503da3b4440b8789113e002c008819309f60cd48ba8a0c866b3b4440a87cf0f0220743dc833522ea0cf44d74335895a1a4c19a44fba04a3b420c9caf900171abc00a851b03da002c2d7889f0ed2064c4718ed110ca) (ReplayFast.packedGroup 6 0x8842df406d805e1a9c03642af821e0d8c157832b025a049419485ef113a0d0434487690dca1a8c1d8882b038a07540cb832f07723ed422d47698d12173c4bd91a0855f074418783110cfe19d418086810bde22741a083630d12468400f84cf03fa0c9403686e50b720ec40e284ff06de0abc45b83cd0ed223ac27684570a5a067c0bf889911722ecc50e8bb50c0e469245cc58b0fc23b547b98f3115b522de37283b106d222d633f86750d02479c94684ec899f133c03647d795c22f145e190ef177117be12982fb182619d41b18341113a464c8bc8331024a1f5c17c82e90b720c3c8eb867f0d02071438080db09da14ec23f84830bde0f2c1e68899113f2e5490c8b990c12417a44ccbb7104a288c0698bc08faf19d4340806c8e771c042d146798122025c05f80cd248118b624280da8bbb4c4c85745a99bc6399c19b8e2a8b431a9c31644ff8e0248340a644fba1b61cea202c4fb11320fec2028e9e89f73a6c6ad83ff1d31138e35f85771c1225ec0194447a2d213fc49d440fa54e19e21a0c3411e0a0d041b1833103a24a9a1a0c89f088e07640e883630dca1af433a832b21f619cc662840f0fae094c1d8818b0bba0d0429385a91691111e22387d703b2138c2c883dd1c8a45e2271c1d103b243441b1844700b61f5c2e784e3113a46841e183c5078222d410c84fb116e0f140178031263a1da227dc7d7088e07440ec90d10b9e138c64a889d23420f0c1e283c1116a092c39d8689240a062c192852b0b42124427d8477117211442d448b9874a030456b48b58e7622d245bc4fb134522d6609867506c60cc40ec818b032e14ac45b85f5116922de3448de1212e22d627d8b9c89f317fc7094447888e17fc1b182211961111e0e887d70b9e111c27188b509f211da45ac5cf09c622748d08579192a1bac8688f47116a092c45b84fb0bba030457048b78d9610e4248845f0142411245ac6eb1e1a1a041e588a188623eda223c1d903a215ec39d8e130fae173c271889d08ee468469385cf0af20d8c7db844708fa19cc34090d506511f5e3eb889f83a24d1a3ebc6e903a2076487d873b0fad22666ae83f71abd219669285ed1ebe4c4a396c72d1a851fbe0ac8dde89c7090427147e784be3442223c447079519465b3865080271f1c3f3815d1bbe35e40098de68fcf368473f80131d291f1e716815d1ba51e062fb8de08ef704644c144cf8dca16e426747699a6e30123aac6e919791d3682284908b5339fc2d48d548e5b389c1ff8e2a8bd34bbc2f4443d887a179a386c2bf04d91a4e2f485eb012e1bc233ccf050661193672b8e5507f635222eec3691e8e3d5c25445bf8bfe0f74658459d9b1e36a42e98daa8a1b10c406d44fb8d5e00442e744e386c60c34354834d07120c343548db8899f4d2c1d840b181620ec220ac6091eb50e0e20a83831462354a258ce911d0a174c72343eb87d6354c1fe8d4e87d710046a243cf83c649a494943958cfe0f2a19fc33f1ce90e1634b908e87073fd41fb8d4c86d303647d3434183820e5497a4335a6c60cd219fcd5507f639fa197c3950951051e3558509028e0cfa184c6c11fd90bf684c86b285671b9c17e84a114ca3f547f54237894e1fd47c690fd229908c634686091b75089e00b889305664b6a09ad07b20ee426a095c437030a00ca08bc6912151044e00b8f7d20124b0c0f784e322ee416204dc50112d5002e089811715ba044c095800b224a04ac08b86af0136435c55385ad0b7e2b6c56f88f100d60b444eb409b822e04ac35b88170ef228fc1828f09097e16bc04d8ada8257045c095916b15b104ae005811702562b642b18899001904ae08b812b15b228fc960908a8257045c0958ad9147e2b0c1b6908b03fa08c2095c6b7102e1fd42538ad90ac6466c006411791aa045a091c37d1b29045e08b800b03a62c8a08bc113024604d408b86930d66205476a90f70d261acc40b878911b2288a091c12b06da002c0918117001604ac09a822703a60db43608fed0d5e1bb2113c6930d6620843cd88170ef23f4440a8ed521ee29fa09ac5c10269062604a8091053104d600581170256074c34986b3102e1e240c488d9143904ae08b800b0d261acc410879b102e1de40e98fd1026a4abc541412391ce089c09581231c6a0f746b84227844e180c19782370cfe438a11bc22711ce0cbc1b4867f1b95045e0898309022e0c1c11b86930d66205c3fa89e9164a16bc9948b20846f1a4c11b86b2822f002c0e986af0612045c589836d0d821bb47f641178016074c34986b3102e1fd408b8b1e867b158c1a090a086131704349800b03a61acc1838237902a261c58f419381ce01d20c4c693133e1aca05ac0b50cad059e05f80cb05fd04ee18091168227074c005c00b0276044c280895e822704ec08988d512e104ee005813b0226059c4ae84fd12aa256c3578f1f12b21cb424d818d151d059e8b5800a8277044c09d8693001606243598817102a1e2476a816711b245a480f86170b5a24d20b3c00b0276044c0c486930d66205c3c484a709823e340b34189822604ec81488170f12451a09dc8d50016044c5bf86932052205c3fa81170b8a25b209ac6b3102e1fd408bc5632142062476c41138a02002a068c4370a55033e2ff83dd236d01b628f8c08802b402469b92c28017033c00580150d6e205476a806d0022)) (q (ReplayFast.packedGroup 6 0x16e009838d0e1e01ec02d85fb0c82384a02dc70f0252016c1e2c5b90515016e2e1874100b60f142e683e4878b00c401783c507b6177410c80150c8e005a3a0c5f523fe30cc286d1a109f315f416cd31d05b104a6009838d0e1e01ec34486ed08b6384c27c800b05163344901919f0a1a0f3422b8741120e04a434083111fc6149429687d68e83004c0ef450d8a1a241c09486810cfe3bec1e591a08a1b004c86491a10af2479c28c850c8e1f1c3c2e480972342004c21c800b0e4710dc5ce470f8026025c8d08439001610dc017828b19a2480c39185b900260e348cf86ed0e1e384a391c44f23ba3f8a387c67b0e4e09546094589a5a2497c32684ad0ac2162426445df818a031c31942e785161bc42f185df01960b9a33cc2b905fd19361be93208c5b2d5427e8bb88653126c19445ef851619449a88e1d1ca209f46d345dd8bea301438685e68ba71f0c0a843ab85160eaa2cece651cd114364c28e6889ff0354061832c89db194473644e5a33e39a2270cea51c9e174c75544cf836213fa22dc6bf15810ee68cf83aba6c639b21d0c5c90a3d0a4668c931d05210d8e06a80c305fd0cb617f929086530f6c22d42918cfe0b6468c42478c1a2eea009c1d1002507b613685e881a30cc403d401383b202c42e580b10026173412392f101a232540f6836f0b76261428c8255240a0a420f6c01325e203440588363065617341238219113a087c68c820f0b76094c98981c503da09cc145832904960b1a194c519075507b621c83a081a30d8c009832b0622091c978889d043e346405881ed01a20da4194814d082e22d2194c6750d02070479540d181620d8c123821f00264bc4195889d1a320c440f686750cfe1a0406880d501b2053419688b481a3105c0e281d50a1a479a009c0b10b96004c068824706520ee406692f51ed10ee61238013024a034405885cd0a320ca41c48387156a0eae1ed84ce8653092c75940d1875602c4123820f00260ca41c385bb07121aac11083250d120cc41dc80d10b0200ac41384cf99de116e12a842481a3091c19480130162083c10f85bb06620c9411081fd01a10ee612383290162083c10f8013024a0e1c2dd833104321d7c1928689077210f67a68b80875702c4123820f043e004c0928329070e16ec10c83890d560c941108331087a37c2068c3630d122e041d580d0887b1d7c058868909be13841dc83c90b020a2c01581d519de18b21dcc5f505cd0cc635f828b04a602b2194c0130d56091c192830f84960d32173c57d0d2607cc31942d988723012148c9a313423f144ce40d191fe23e47b98902802702c42e58329048e227410782e7043e004c0688e4103160d02009c329192a091c44e820f05ce0a441878325022a02c41fa83630d120b642e689850d5a0f6c198934906d226441ac819700262e7479a8743103d0cc61d883310d860f1a1d0c57d08790cc6989819708bd0b6616c83298652091c44e820f05ce10dc0c588c2865302c42e68b9d01620ca412382210432227410782e71f060a440fe83a106620ee2194c0b10652142c5ce443d8bce17b415f8864865302c427782470432227410782e704420e8479a8817094e0ca433884ef07730ee41ed91e687733cd440b87f5084e0cba194c247041e087c44e8df5061e0c9411083290e460da438784ec86530d8c34483b10d860ca434143a1848e087c44e820f024a1bc41dc80b105220c3c10c83a106d21d7c1ac8cfa87434c4c38081c5074213947808bdf08790e8620b841d0bb90d06869852686631d248489288861f094c12340d18972060c06842478162172c0588f0d0cea17341d091f3113a0d043448363066219ec33f830f048e3d2c03f80810d0216ec12780bd027a0f2c4c285190bba10c41ac83ee874302c478691f3048e108c0f6434184ae091a197cb952432312c5cc42478162172c0588f0d0b9a47cc187868106c60cc419782590b764d243a9824526260a4c06a80d90316065c1238519130a151c6c385271421091e12381ed082e1182197c0b11e1a0cbc8f9889d061e45e42e689850a320ba417685bb048a0be433f868106820a2c1d083cb08260fba1d0c3c1084a07146ea434184da19fc0b0432fa3e60ba40588f0d113a45e417c867f0d0207b420b83cb0862071406d42d99e2202c2148c5bb0161091e33a841d232d085e68f8085009a0cc208fc291053617dc96d40b181620d8c7828efe8163076410b92f123e6047c12986c306c6065c058411f821e085c98a821722a2085c1a086ab061a3cdc344882b0cf2047a0b0c5f50bd1047e10b8f37061a0d04355868910564bc4092811523e60ccc26591a10bb20ecc8808fb50afa473c14587690dca385c12384ef04a6092c1c38351032e07540c5813105b2137c4198463023e194472f8e831ab239e474580e5187d047e145864d1ede3db4150811f08b6058419787b31eb210b411c85971c850cbe7b7832f1a9a351c6848d50865f0e8403382a1065e039438884af1f2a37ec6ce8dfc88b71d042538329a2562e5208fc11f06521f443d987ff1c850cbe5fd859d07f636bc9958dac865310ac08f421783b2085c33d836306560ca4361819704a602c2157c51f09f5085e44e8217255e0abc10b4225a2f2084c1129166855f0d041b191a1043223f41768031005e12d433a84ce842f2274157821706c6) (q (ReplayFast.packedGroup 6 0x47da006c007061a004c00686a90482420c008834d037a15dc2d38629072100360038013001a0b64180805b061a1a24609820f01360f1c3a484fd186246840148b4a878f1a240098007061a003402d82d90602304c10781fd01360f1c8488ba8878f004c003800d05b20c3460981fd06021aac3578287256a4a248d080290b9d0a1e7e49223050d026e3d783c9187230b4296928701364594403928880b7016c00343018d5e45b48af8e6b0f8245ec3068300877349ec00342d99882001a006c007061a004c620836b182600343548241210600441a681bd18fe1afc42b85d8801b004c003830d182607f4006805b07722c541b990471ea9016e1868c13041e33240968125065a17d478e805b05b10036009800719920c34609820f025a00341e38f35102e20543fa8ed507962cb44f58b2926522caa1e5c3cb178e489c5e443cba2f624345e68e4102690f1e003830d1826083c664812d024a31041e386730ce247f416c43c7861a004c34488370192215c71f814f069d003600981fd078e003435887e3102e2084253879b17ea2f4c515870516610f1e10781fd0d1a1ac440b84a70b0e157c7a682d985b23fda1dcc3b9001b196400643b98d621f8c40b84a717ea2e9a1d5d04519f50e562419358868718ec19dc487046d0cb61b5801302521432195c37325990ca621d8fa51c710c9612d817f26710c467d7843b26b10c0678990f085ff03142ef81f885cf14b4302883a858f39ac5c940b58c4602d2148d25f233e1c8496890030d1a140c858421980a20212003c36b000d085e2bf805a840f476417f415185b200ca09dc25f145101ee41583e50ce20b62036d06d08bd016e37882e7012a1a4a003c01300b61a2400390c10dce0e3403685fb26323bac938807b234217241e082b30b96146a036c0070b96004c02d8689000e4c940058c5d233e0e3486086e70bf64c6477584a124e201ec39391a108623ee462240298a0a0ca2003c06d00260e34103800b0516001c2e683b8800f016c00391a11df6045401488b103a602fc103801300160e34036821702a2170c62e813b0af2032c05f8029065a07f438e82910aae16720a8d19f071a0eaa003c013040e002c00385cd233e0e3403683aa800f016c18886e3000e12e40a8832b0cea10dc35e854d0a49054600384b9086e062c295413b843204ec19d400780b6074c02d8311005e001c1958fe30cf640fc22784570729001e02d8311000e004c1c68c5d0dc6103c03682070b8623f408a8c1303fa0864393903f04a600c4139828b04960b1c192802f02a20c041a186bd0ce619c434583cb08a2157429686dd105a129c4c98bf513290d0e2e1840f0e4e1ae41a18557051610142764325805610c462f4301805616742a6855718be10c4242400780b60c4462e86e3081e00bc0a885c3006201b41038013071a0c0433a83250d7a15e498e84ff1dae075c19680d90a920cec0cb85570bde10141e0800686774b4492f864d11764102003cc431bb637e40818006862301b4103828b0026002c1c683b8840f016c35f82070bea40fa10cd2d120820f4c2c44207843201b402d820706221ab435f8689104e0f1c3a0420780b6081c188cf1d23410a4642d88551f922142103c05b040e0864609821f0656049401586bf04421da210cc06d0cfe3d348d0801f043201b433f8f4d2342007c02d831114aa0a42188c06d0cfe3d348d085bf00b601b433f8f4d2342081c2e7421984320a42103c3db0bea10e419d406d80da133c47e8c130b5e241c2e9821f00260e342dc85bb04aa092c103857b0a360304270800b06220f9419f44e1871a467c2ce8962862300ac02d81d7038e1d32036c68100b6004c2d785b90b76074c18891a10032032c06691fd07ca3c74756800b0c6201b2188c4cf002616e42dd838d0af6146c188849100161392188c5b9099e16ec28d857b06220544009838d0b4a0304270800b19a2467c4b182170b391386015805b0c4e18a462f44cf899e0cac0928c13043e083c2d786a700b6317400985bb04aa138404a80970196033462e873b0cfa307486a44e1871a1a2427187690016467c39344cf80b6074c34086a7099e168a197c0d920c5016e009805b0c8101b604a838d123a21bc491919f1975016e036805b002617242da85c10922002c19783cd07820f0c5dc8bbf20061f8476a8b9d0a4a14b4655432f80da17ec009805b0b961244005832f0b821724103838d0d122ee41e98cf5088646dc5ce432f802617248cf8491001501b602d849100da0cbc009838d1cda091e4128ec3048d0cbe018805b092215e403680130016467c2e1832f079a0f0c270432f8026016c248800b233e1734197457984322b52270d2d124be400c3f08ed50f62226444f8373026a2c8a197c01300b601b424886470b864b4492f856120820f4c1978c33072a304c80182550fc240643d288d30c1a1ce440283ff1ad10cbe00f802f0062109c21b88a1002a400c3f087b1065d01b6009805b0922002c2dc919f0b761bb41c686890af20f041e1807b24124c7403690d10a2a13845e1406d8b7616e400f802f00561684036824b232515e62dc8579003e00ac0188723079639045ce47238b721c8a387d21b1b291626326872109ea16221cac6810729191e009800b071a467c2e79363224a147c86d8eaa8c834684094d2b92191) (ReplayFast.packedGroup 6 0x1bb428182770156482424e8ce9183215545f7807d19b11276055827702ae0fd404184cf0939140e23a8127877a002c195828e80bf049c02f4415a122422c54242258bea47fc619843904490ef600383bc861f45dc187433b8c12221420a833b105913fe2fa80d9086a07e427dc5f5086a11f422c44f19d2e3ebc0a143118bea0c4207ac0f501090ef62c183bd09e20d9c30180ab05da37847be81fd04b640a440b84a71cb2003c80d8115033e05fc25387891cb2316400744f186ce074489f84ed83aa071430180ab05da37847be826701b610d461992c309263644248909c89cb41248f5906689c700744bb44cf882e1074804449d98061f94613440f8bf61ba478d43bd877a07640e884e309e21274267840f2416275a24ec1d9077a074427184f103aa22741b386af0bf61ba42728369074e1d2c32b849d09d913c635792cb12b612d4183910c89db147c675921089cb0d9c68b44e3801e1a3485b8137126d133e2678a8881eb03d47a444e184b204f422f845908423ee2267d0b7144512de35792cb216e12d62808946889f17d42a28bdf25450ef60ec844f113a07140e883bd08ea19f42fa843b18fa324c0c691cd1f1211743ad8c7923bd0ef60ea81c503b2113c1de85f50876404497990450002365c9ac87b70a5212960c68f80892f17d421d9011090a41149ac43bd877a2b3a242c43b030614a223aca77216e2842227c1d906ce1d5435785cb03a20acc218c51f19d10b9e374836508610a3e7aa82e70cb50a3651b8a450e0a26e2054c0a907c9061e410879b102a3b5451e8ab31499028e77584a10dce17d421d84311e2a117402b80a3051e0a3432b93390eca061c31142378c0a08da218c6030876414c33586690a4a14ac80881bb0c4a188c2528c8a88530c144c3440fa052205c3c484a7216e003c2b18e5904624414522440581520f847c443cba0a619ac33483c7a02231f43029198877b40a440b87891dda49b4302825b19f50ee612d91888723096c3f4434786da245a198c0070dfd0cb60228346861f3d94429430987ea13c2180c51919d10b662c58bf5150a40a440b84c51f210ace35790d9216e3a8a143c36724e1090e1b6830882931aac0a484b709d108d600c8d3c844312b4307421f81b21e12107c273046a090a056c2ed015906f620984170ab90646326904107d2497a0a8d1d91de104d60f1926900e504a635f884a824b31b475440d18aee169a009c4291cb100461ed8ef2801b0034566869b15dd003634e869f171d001e00885b90022034435380130d12001c186824121060d340a5901d001a12cc23a885700220c3434480130d4e09041a690830296407466a8ff6801b0044003830d0d12034400986a704820d34841814b203a335400688f5234103460038c410022001c354830d048247040138ff280230044009812518ba0dac09491a1003e00c435185c90b861a24003830d181e034470b85cd0d961b0c125813517020d347ed83bf1de5034634480110b860494351801318ba0dac09491a1000e0c346648c0f0a16034400f8c4102a2172425a824b06a20d340a584df077e0cc41c88fb501b214942548383169103462e4932f07820342092c01106d6001c18686a5188233246078125044104b61f291fe80b733f422e401180261a241b58011000e0c346208cc9223e303c355812d024a083c02d85fb043e04a47fb8df50b96147c0a884fb1702337c7da813509d23f6c22f849702960ef202dc36b000e303c0fe911f00221aac186800d00b62f145dc8287177d016e009800d00b60dac0038c0f03fa4c5488f820f061a004434481bd05b1016e003805b00230dac0068013000e4c546208cc9223e303c096812503fa083c00882b30bf60c0409491a1173a390421b852b0a4a461c0c891df08b90c062fd8cc9024a0dac6078c41061a41ac125866f23810ace9b182b3167628d45e88bd922ae0dcc55d42b3856627cc5978b3516722fd412f8cb726590ace9b182b306020c3c5ea915706e63732187cbf50fc23b548bd430185660dcc7918fc904be2f52159cbcb14520acc5e742d9963a2ec45d58a1b175e0ace1688d2a80b7016c93d424987c6164a0a8c24902a20212157c2c50051088612591c0827708f411f81ec80f704ec5e7400d801a4c54003400d801a08841dc400d801a16d403d4151877e0d3203dc00d000e01ec0a886ab043f17ec18680130dce1284609906b188e3d3c1874151800e01ec355800d0bf60c3435780130d123104664836b024a304c86488410b960544709864f0269054612a82ae826b3ed45b4407b801a01ec3578013026a087c37384a103a6054210fc5cb21a104d600685fb000e0c34357801305b2087c28d81350dce12847ea8d6319920494609824b237104d616c807b000e0c340098cc9182604b4864820f061a304c0fe868d0d62205476a88170fea0acc5d98b951c8204d45da42b38d1a1ac440b84a71cb22fd45dd421f8b9600320dec7af079230b20a8c6af09de45b48af87c122de26242ae83730c2e097c2968f7480f70ee4003807b00b7092c0a840118022016a03dc2d90772087c00686bf000e0c3435786890b9601ec28d832d09423c541594151843e083c35f830d00261a24355843d06a20d342be814910ae328204dd0e10a4d016e3788150805341548f885268023032442b8f4d029e)))) (q (q (ReplayFast.packedGroup 6 0xdc2318fd7054a0a7c74a8e490bc2496a05bcd551cba03946f282d7240a02dc0d590891d261c5c97a847b09063f0c47b82de852b04b42e6829523220d2c12c81b70362053c0fe834122fe26143458b9d1c1e29da14ac12d0b9a0fd411f8295130a14647348e5d1aaa379407282a303520b5c0ea818b1c02071406d81970116118c93a8da085af37946aa8333240a370c19380ff1c050a562e681b718e206c40a781110682261428c8dc30473264408d8a76825b0764096422d805a006c116412d8a1614748688367025a0a542e785950d5209040778e2d070e0e5c19983a71cba0a8411c8f590ee60b0c7dc92a710250b0e7168e5d0542355412c80e505ae09dc69280551b190a561c48387072e0bec0ea8e5d01b60a546aa8fb9254e368470d87a90fe60b0c14f8e48852b118c72e86e90c6e33a41cb82951c924824161c6e90a063dc214ac0e500c60ccc04682c3053e490c71687710ede319480787cb1bca0a540d18da1031a3802096c12d260d142e0ec850a8b3f10fc29241e980ce07a2153c1d9130907a60f482a70ec113de22291e089b712ac1e58b7885231a4427b86b1102a1f3c40e87b907d23f1430684db0522167a024c0490db516fe35f85f31dbd1696304856726523b243fb87bd02fe1f6c41884ab1ec232345ce45a19e6a205c3fa87890b41168e3028589048d156621b85588b4338cc304852d06c1167627c803320f20f8c97245898ae240422becb1305a228422bcc3dd07c633da2acc4b9236e477c29245499ec64bfc2ea43298bea0ca2148c36f0521140e0e28367076207541c385028a8b1c3c54e40138c0e004a286d0e714d104ae7be80ab002e30cc0f7819f043604aa0b0c5f502c204ec69282588a17145c792429786ce0d2c98981f5031a0a5a281c5f101b6188c83a81f889c3081400944c1836e0d0225bc5f5098212dc0dd43e187c2029c7c444cf8bea10ec00e80a70bba117433e840f0eb631f20fdc6bf062608f40f88dd103f513062fa8311096f324c0c28216893f1a94342849d8cfa1a043fc44918d363e3c48a908e88eb3764801409ba2fe0d2c0db809a882b0c54082839487d70814182912287ab177c33c41bb98fa40449798c93192e06ec00043cb8bea31f421d8126872b0904841434580b208b21a1c43503f103c60688f151f1213ec07842f784d20c3a16cc49f07c90ace04a8091052d0a46117912e845707f408a822a851b1afc17b4207a38a07d41a6420186de46420c3c25704aa005a096c2410d523b8c8bf92c6805718241a14019803200ac0964163870e036a077c02d062608f48e0405f81de02ac1b6827700be0ef400586bf05e2005c1c681630c6e190c221825519e233045f78c1919ae0ac401b874e82c703bc02f82f1002e07f42c19009079a172c12a81190d1a0fac98f40ef877a002c02f80ef2052205c253816308761afc32190110cfa157c334852b088606546378f8882c7001c02f80ef094211d205ac1c703ae02d2077c007040e017c2e581630b060ef400580ef00be001c2e584f9072a17d408c838d0d1a1b9c31b85d10d62205c0c38789253a4b3c70787331cce398c1008be307fe394c12b8d4a840f074c07741518de24042077c151000e12dc0a886af00be03bc28f85b5040d08d602883e4840f0ef43578583071a046473483d30521054602f83bd0016160c2fa85cb02a200ac06580cd046a47fa0a8c05f077a002c2e581c3039e02d400385f502a102d62fa86cd0336117404b8435016905460a8801b014e443c22e843b1dad05461de800b00be188c248858307ca0ef40058f1508e903be2e5805e815f029c6e7405f82a202bc02f83bd0016160c077849b09fa0462077cf1d258610d40e380ee82a302bc00382d902a2058e8b490b7169d054616c85bb015e0ef434686b310421e6c40b84a702a2130480141519336497c1ce40af82a202bc055836d00be0ef400585f50d7e3c746749209038e3ba47c080ee82a302bc02f83bd00163c740e38557258610d4077cc5f2026099c7be40af877a1abc0b1800b015e160c08c80ef0aee17d42c184f9071a39a496783d31cea0f9484e80a702a2474a0b1c3bd00161abc02f82d9015e03bc2bb85f51ef6001c28d8ca90d1a0acc35a88210f36071c2ab81d7208a081c9708cfb086a31ec66992cf216e37b2077c5830b9d02be2dd8583077a002c2fa8007015e10ec02f849b1e2a0f840b182d908ba02841e686b7102e129c2c2855f25e603bc3a984e082c708b40f78344815f16ec0038163077a1adc410879b102e1e24253838d1cd24b3c92f90b717ea2934057828c82c70ef402f849b001617d435f85590a9a0f2c0ce816287970fd46728ced08d2105c2118cdb25be2fba1cac43b0bea217211ac23507c90b660e9805e8567286485b8a7e824f0e542f3405f800e017c1de812701561abc00582b308763e2496182d908260f52159c2b300be0ef4093800b0d5e0f2c1eac6bf0a3e33a43769208879716ec09383cb03fa10521e5c3f5015609dc26783d51c3636846aa80411a01049e23a805f096e049a02fc49d00be0b661b683bd0d5e002c15986ed07950ace5678a77098638da02fc49d0566020c2dd83bd0d1a11d481488170ef2140c005843b1186061477c8d1b05660b6418881fd00be1bc2281ca6b158641f4502449d82ae0ef400586bf0d5e) (ReplayFast.packedGroup 6 0xc0c1bb910882333174068800714ce483c4c0811b060a0c7c3bb90190dc61a1434b8b510d8248245008119160622cc1b38b6b18ee0fac5b04119860a30ec8c4817f04b6097c99c8b6a81a3034408c40bd8d0e02f2157c37d1ce103460688af703b22cf214cc25f0e523c22068c0d121ea0a6459f830506e60abc7e586db03fa20b441a87890f364624828825b059209e44fa860100dd0abe14c8b3f01a22d04302860d0c2e2d145a18fcd04b616f43f48b46853303445a08299269e2d1414c914b0b922d1a14cc30501a243d45a088c7118a2bdc14c8b470d66191485b8817103a07f44fa87890e120d9414f8b451a2e4c5c30e429f9fc2183431d838f1e1642ea14cc30501a22d0437285c9168a18347f3820513ea31447c588a284db0814465903081a316e40684119800e296a068c26d168a046413b80d10c0a231c4628b470d1a42ec1c78dc90d660a8c0d6881d0e1218ec1b98f6684db04642d78b3f01a218143108b430b622d1c3468299071e1acc0fe88170fea444412d861d06e62bda08cc9f5000e296c2d78b3f216e16e45a340d18b5e16e45a3826d02321aa412080d084db16e45a3826d053216bc59f4299a10a2d0a136c5b9168e2d0c0038a5b0b5e2cfc10289f50d1a40a440b881d21421fd438483cd0c0616d45a286090c7621e443a914c84530dcc58242158452085401942398542237a0d0c45d08b2029c1f24125973a0ef45ca40a383b22b82006cae10876049457a888715de17d435f8ca90dce028c5328acd001a384c4f083cd148e12b42e08ae9041e158430787e0824b2b84092823882cb19841dc8f40824b0e5c8cf8007148e0594296812515c105960b28007148e0c148c286df04b620b441a87890f3630ec0bf93390342278479e8f7c83432bcc570860904ee2b5c0038a4703420496092823983b22ac211bc4a10dce17ec11b8656841f08145ff41a193c2068441686c10fea1e24182825f231244445588ae906ce06a63758c76834314b429a91390db104960b28397024a20b40d0918b15e632a489c4125860a45dc45287890fea30ec8c4817f04b6149c29493390cd619cc33e8681084e2bcc8a6836115d227846e58893042a04920d0cab1233e462c36f91390a5a3eaa0b2c6050c1218345798d6f15dd04c61b79312825b0fdc99e410ba302177c7448632804b37a4012410784ce0a6207ac38d0e4e064439740f1a3023eda04dc929127e42dc4b6407b86663ee412b82551b4239744048e1a80a706c42604029821602dc1998517005216542dc90d11c5a01ec20a812f1022014c01a8e1b1b42026c91d8d5481374a7c06f880a80f716e48688dc301363ee409685b50b7243445ce8ce90d5203bc90480f501e239d41078e4900f60f4c28640f580a248b404f83e5010a0fbc27c8cd0813716e48688b9d0d5203bc2da8dc31aaa00e42dc8ce91c5a0ccc3769209013601549168da11f12037c04e820f0e3e1ffc724409b84b20d8c9aa40298a2e042c05b8029013643442e793330bf62d6c19f804d01e9026e28b810b016e127c78286a521f639fc9998e75076a38b4199833f0c263a545a482af013500a601490d1026239fa014c6a5093e1af436680291f7204b2014d0fb1b8608e476281070696397415b80288217042c357851d218a093c1268e5d049609042e780b702ca17f41b6829b032e041a0b2c10b0d5e1474862824f0496093412085cf0c6e08fc11e8d551c3600ec72e8e7f04da39248d4829f1fca1d3c19f83ff1b42114c746410b821602dc0b2824f0b92147486882f11cba09dc5ce8637047e08f46aa80e50342408472080291cd20a8c16d877318364ccc73a833f007a01da0d0c36d020d0596127810b0b92090411e8164826304c46e14165a1a2147473f81311b860d149998e1b067e3ac45b141318a1a26c41f4898e8217042c126824b002d04b6366819f035e48e2085c2410b9e1a9405b824f049a092c28b90fb0d7a3974366810726660cfc9a887572351041e7628de505ae06840d48e071cd103ae23e8632816f01fc2e281d9016e01fc2e183970a3a43440758fb904ae095440940eb80fe02dc2ff80eb043a235a075c5c321a214746aa858301d6096472e85911cea00f473f833f076a0f6448040eb8d0e0d9c38a83a905bd02de12780b6817b0d9c38a40b780fe171403f85c3072e146c2bd8d55016e09341258e5d1c36005c34687571c9246a414f9273026e3b0205bc5c30af6146c120823f047a170419a85710be607b4040c2ed226501fe0ec812d0b9a02dc4c2807f022a48ec18a810b020a041c127834b06a20e243458341173a3d0c53b407f816e095c09685cd0a3226146e18ce9016e01c4161849d026217344c28519071208e4040838701b601fc1cb8255017a204c1f780eb0a8104c6674849d069646bc09881b703620d0426c8b9d0d161ac44c8881f0e160592161c24f016f04b42e680b705da0b0c4c28519074e0b7e1a58e69036e38041ab8e4923ae06c45ee42c3849a02da14ac9ab127502de09685cd07ea0a541c38389064e09644c285191cba355405b85111022379401682de816f355472e8387072e02dc6e18349007203bc480908d05851276339849c864f0a541c48387025a17341fa8397047a31944c285191cba35546f280b705bf039467483f50316065c0ea8e011b42036c1d2808b0346)) (q (ReplayFast.packedGroup 6 0xc6e1d7801685ef19fc338857f0bc6337c449411f81563e24036843b0d82180c8088b650bd619f433f86690ce2099c649802319be047a15ac015030a02040b4812484eb05a400a8275077a2f0c0c282b502d200541de8ae10d32180c1be926d0676096c7be82f517890ad62b1878b0f1a1f543de86f284eb00540c2808102d22ee456c868d04ea1d2435888170f121b04301837d0cb614b49368f4504b605fc7be85270cd60eb213ac1d10029090e2c48605024106160c280071385061600a81d102d228943468137126105a600a83670d0a22cc3728185142228840b486c114461c5450e85630b72287c00389c3060a1a5412142658d3a158c121d207094e203c25e8584830b005445988a3015b16e42e48fbd051602b205cc19f04b6413a00ac015030a02e4593836d0692083205cc015030a090c055914b162609943469029102e129c3fa833d164610ec7c48887079a02e4590426584862c4c3608603000e293c84581fd002e0b24592836d0dda23bc85d92091646181433490108487007c58f8177000e2a0a10ac01705924852106c0071515073e1b88352838739048b98032825704ac6194185802a28948a589e882270c141b986950c2e159c69a8e71105a1e244078c3b09564292052c6970d1a283a00ac0150b7227a42e48a1f269e288a036c1850976324a00ac1cf0b923be42dc80a5000e0db43608685003e180c055801500da3c1c80492c3086604ac8098017041a343c0898581030a151c0cf86a3021104ae055836d03063a5c0cf917d038645dc8f5406d81563be4003836d092601b406a81831d2e067c8be81c3209245dc687812f1126007413a406d892633bc8098f7d002e099403684f707b60614687406d802e086c720801f06da1b043428c33025610dc1e48d0f030a04243518340802b02ac3018ef9014a0db43428015042a3d1c8ef9177043a01b42ac8d0f16f908760558603003e0db436084450a4a19cc3408d1509c620aa10ac01f06da402496187ed078210cc68783e51126005c5be90f3035e319a00ac01f1df2029436086851d2e12cc7d786a320263df400b8dd125b6086c06284a920121fb400a40a58b72085410e80a50436083418740a58bee0db414d831b014a0bda10ecef905de087433e843b1076125c23e92c2843b14948da843f202508562fb843b2586049c23d867d096e10147db41f38c12005c7be81fd04b64cb46e68ecf0fed073e5088b1306e60d4c0c3c00714ed05de1b9835282d328442fd927082431a641be86db105a1e2493683251e8900be21a8339190100b663a910680474b0c15a8524803f0db400f80230b821a1c22d80810b861bb2011c01f25561a1c1b6845b0d7e02ac3008ee909d63e041338c5e803f180400f81c3039e008c016821d06da02ac0cf845d1126005c63384330aca25da016c01f02d205dc0e780ab0c02008c22e900907ba40f40908215112635dc00a82651a52070c00b8c670902410c0e985c3237a07ca011c5c3030e007c0e985c11c8a00b40e781570156180413b802f0046005c12685c500da15e4894851521a24652011c0810016007c0e985c11c8a00b40e18157015609dc0178893002e09342d783351b2e008c6ac85551b45008e9108555004500be055836d0b2208548f48eac805b0f742b98e868047366c2cb8d88803f02ac1b68007004600bc00f93610711008e003824301560db43008687004612547748f9f2385008e10e8023005a02ac300836d12ed07ce12683ee804702ac300845d048635dc81e802308660db40f984e50aca067a011c1d7038e0db43008687188a49c42a99177042a008a121d135010246041b180ab06da1a1c2e180070dda4824121910b21be00bc1c4c12f1fc50d8e96180f906c50dde7f88f5086c74b0c61983df09510d8637883ca86a70d4c08a8f090eee1de480c8795120a1cca1a9c0ab06da226c0cf4335866a0c361868b3506e60c641b082c906c640c47fd877d0eee096c3da8ed51efa0d4c51786d304be0b445ea8bd71e8217042c38bca86c70d8418c830d166a0d8c517915305a22f2c2e08bd686c7139c1b0c30d166a0dcc1cd8afb0f2a1e24399887f02fe096c0fe8893145e097c1b04353861a2cd41b98a9906920d4c1cd87950ef22efc78481d313610d4e1868b3506e62a6451782d117ae0d4c7fd8c532366096c0bf836197aa4ce45d54353a2a617045e5434986e602ac8dd87950ef21e24784900d10fd0d1667792c2867f1a1c2df430d83b22efa0fac1f5061a4bc48f981ef040e47143558eb2866b001c54c42f9a33e017c968426b9ef64112012c0251bd507ee003800e82c30edc995871b013901be2fe806e82931a3c454907e806302042e292ab000e1afc0e880b71e1e167495580070d7e074405b85c10b5e3c3c35585c30ae21a1c0ec801d00620c4c8fa823d03f60be413584dd21b638b403d814902c10be60198cf7229d05260e282f91c7207640a486bf0de2113c7c2866b0d0210f411e8f9306a50c9e0e880b685af12d43a490b72595046616b8b030162299c08c8b6f0d1a04dc0e8898085af0dcc16b430387c64b9486f42d7823234bc5b7411996b20b5c08c8abd060e0c0c06881d916060c9c0e98980864f3b743c1879707390c0e34286e30a0e2d4416fc6c1185a14d471e91630ab90b5e16b837d15790b5e08c8b588587) (q (ReplayFast.packedGroup 6 0x17d40038013005f00bc03f82ff0b9a10ec008827709f217d40d08ef3095211f441d407f80da17d400986ed0102085c1f0807f015d020621d85f520220f2c09393590cd614a423e839f08b500be21d85f50d0e15c42e1812726b21bb4294802f032a116a011c01100ba001c0098129021e008c04081310b722c9c85b85a1163e16b48c6413180262c82040c01104ee0174094800700460c14087860904be1b042ca86950ace4ca4688828b01021fdc34286a50fb63934255902c82530dcc029c01105a2001c1cd87931daa3654094800f04be221432e805282530e6c3ca878900222bec399820504be2ed42d78bba80bb2e6c02e8b9d0026004413b857d000e29dc58985c3172a081457d405d8026004413b857d000e29dc85d90b70c1a0172087c013164502be0098011163e2ee45418ff90986382a051c011002617242e080070b6a172c03f8b1f17722a0c3168e0a80ff004403f833504da2a2a040c013164e0cd40898a8a80ff004485b90d9266e008a03dc5af066901765ca85af172d008e527801380ba16d4094808100263be436080070046074403f40238102004c77c8e971f5e13c403d86c9004501ee1b381d502c60ec2011c05d010216ec0098ef909e23ebc2598e970482001c09486a90046004413b86af0d82074416b851f03aa38b406d84a900f60e1c12c9313015e0cc2040c05d0b5e004c02e80811ade181401183bd0145020601183bd010204a4051c0a315b1020601180810dd20ef402e85af021d04a62d7805c821f2edc3048bb48103008c1de805d0026004435786c106ce31dc56c80a30c0a35bc5da860925f22edc80c85b3102a18b479a405d8026017437483670bf649c401186c1021e17e400882770d5e07442e582d7086101760098ef9026201740038081004600440948a85216e2eca094c0110d1e1acc40b87f51dca00445da9093001d02060988129000e004c77c801104ee1b0403680810de20c441934131804604c400985a31dd904c6098815102d3001c51f41518022008c018800715122a143f3800e8263004c2d180230d5e04c4018828b0b8a22fc74a81d10a3d04c600985a30bfe008c56f81510262004456e825f1a222b6a0a8c68700261b0400882770cfa19c42b8902d05162b7412f8e4c826310ec346831125e6049c2948ac304b605fc6b2412b84be014a094c023077a2b6444e80a300bb004c008827700b9028e009801106fa008c87c8121105a2ed43c492f880bb1814123806d01020542011c023041a001c00983670d8223ac2ff88cf1166008c008800f1512182412f8a8320be0f4c2e68a5e8047004c36080230bf201745e280a31786090c018800c81470044011805d060a16bc18686950b49017600986c10d0e0d9c37287148047008c5dc83050026004413b88b3176a097c36088cf176e1b941b3860900a60dbc1d891db078a3932029c60906b639c43c78659106a2212011c36700261b0401188eb0022014c7ff8bc280a7014c01181d500b902061f084ce80bb004c1b386c111d601b4040809500ba404498283e10de1020603692f3267219f433f86690ce24c1404983e102510176302801306ce1b04475843b002209dc18280950eae0afc3b5870d1c7207dc02e9187090a19cc0e0834d0242028a02ec011040a09ac19a84db0d2a244a029c36700261b0401188eb00221ba42078ee123fa3ffc5e190110376189432183288047004410280230bea333c5e140239166008c008820520621df43da8e590b160f4c5dd85b716ad008e00882050bf61b2c1b380231ee62f02011c011040a2fd43f09019060a097c430835b059204c2009c01104ee001c53b80230bea17ec2ff8b9924322e6c5ca820500a62e742dc8013172d014e85b80108047001c53b801100ba2e740118b970b5e42dc5ca4023800e29dc02e8b9d0022008c5cc9093172a17040188b9b1a622b3a011c00714ee01745ce801104ee174490c80231a2242dc5cd85f91729008e02e8b9d00a6001c53b8011004608145ca83030b8216bc2e2828b048e1cf40ea81d1010901760038a77002209dc45985b9173248642e485c3048e13845ca405386ce004413b8053173a22cc47591cf2432197a029c1fd0047001c3228a76802b09c406c91c28023001c0b48011173a00540c28081172a02ac3018a7711a2422a008c2b5002a061477c80110cd61b24055860306ce071402982e505e63ebc21980230681014e7cc83b080230ad413a80150d820614301836724e2004433e867f0ce2089c0f88207075e3df2008c015030a180c1b392711df20ad4374801101b2031c06b8433068a4b0c6198ef30439004600a818504ea1b0477c82b5002210dc02e80530d56348c10d822680a7180c36081d1038a0e941d68053052e0d0202ec60306ce1b0405584b30a46067c1d28c712619004677c82b504ea061400a80110ce61a0425d805d23e6005c09582f280bb061461986c1002a337c10981ef02560bcc7be401198664b0c301836724e21ba477c86c10a4a461c2a382f30d561ebc7be80171ba2303402e80c50022070a15ac015030a020477c84ec84eb0614301801506ce0ad413a843b25863be4173811f08fa0bdc3358669230e30f46e242f788764b0c1b38ef9023e11f417380ab1f1201b4360860324e20bdc979935904d249e418d805d19be070c18b83db0161) (ReplayFast.packedGroup 6 0x3fc06e404b82d236240b08023009605ec050416b82c638940b08009030a1c4490b8d4302f605aa0c2c4cb02c638947ca88ed1c4d05ae0b48d89021e05820b4c16102d200fc0bd84790aae107c1d08fb682d3350c0178db502c6389402380091eda01720b1c44d02c63622086c10d14e105860b48d8902c205aa0bcc18d1b1105ae2268e2482d305847128163888a00fa0b0ce2d005e13146da40519c5a00bc6da802302de021402880a281c7350c12b8e20807f38ac713846702c238b40b180e3005e36d401f904b0139058e1fe8e2682c338ac071802f1b6a00fc00481510ea2350a0a8c419005e36d42638e2482631d8c03a404f89360042017c02f032e3622017c1311a8600dc0178e25002200240c581c703b237dc0a88dd318e2132c027872d00b9013e0048557088a38b4714804f1c4d054600481a302a215442ab8e2f1c5a3f0439b8f9d24ad05466a180df00c60224715816102a2119c71341619a8600dc06f8c0082a3068c00487350f961dd414e837b06660e2c7114131805e3894008802303a604f2021ce31054a3882017c011005e038c06f8e2b1a86126c782402f8022008c0218e2d02a222240988e2b1c4e0fd4233802e82a300246a18c0b0aae38aa021c1511ba6010c0268d428087010c004840700b905460a884d11c4d05460218d0500123c0c09f818b1bed017652180df10190136082804d02d60172098c179242504862e48ef2813f00244c8407f973a017c5ca404f88021d1452140098046055c04f8d4300fe38b43e3815f036236d438081210012077c79290da8013001c64d804f1c5601fc04f8d430f8e38b40af8db502ae04140cc8c990aa238bc2ad80091b1200dc06f91eb1c4a05848b18e288243013c715849b0046055c0278e2b0012362404f8d4300fe1f1c0d88e2d02be36d40908e210e0204140ef818b072e37dc0988e2323720d5c70f8d971c6220449848e048263027c6a1807f1c5a057c6da802302ae1f1c0d8818b03be1c040048d89006e037c0278e2b1932326c1c383a51baa47847148ee71c5e05842288e248243013c715849b013e350c03f87c71c5a057c6da8c710e021aac0d8804f1c56055c0118c250316388c8c88df70556319c1ab8e1e80ff013c71585570012362404f8d43006e037c0ab8c99193604840cc81311c4a110c03f83f51a1501fe0048d89013e350c01b80df009e38ac0118ef3095238bc23c807e8263001c2ab841126663bdc1d085ff11d603c2094c007016e054a090c09f1a8636d40ac8dd3009e38ac004815700461074053ca7d06ce029c086819e813f00240278e2b02ae008c04f841f11123bf400d80a78aae0e840788ef309523d1c1b38479033e3b5c61c8516813f013c7158157013e389405381211b69029e0278e2b014e055c24d92bc814f013c7158157014e36d421092bc814f055c08a8e2d02b6374c01181b11fba2234004819f021a47340db8f2509963f8c86d84b307ea3e1471384d31d5e38a2004c04f1c56065c6da80a708a638940048d431dfa04862628e2c8013013c71584491c521154094818d1bee065c6da810102ae326464d815902be374c7168a7d024203b41d283ad1c5e388c710846f0546039400441298336013c7158c99193618d2076c1b101d904860ab81b1034e38bc076d06f09be0444260853e809f013c0cb8db501da350c01c84870e5a487c713410f88463ee2076c04f02ae3ee4211804f02ae065c6da80af9c5a008c09e80a3898a3892027c04f1c4a055c011813d009e38946a180a31b1200dc75a8713201e33e2051c48702ae008c09e872c809f013c1fb8e26809f36240278d4325d61c4c80791d0809f3624051804f015e381206eca711ba502be07182571c420bac39287a11c4e119c24540a39b12055c0118085084638b40b68e268143108c042407f82c238a202ec007025d00be82591d0804703cc0768d891a86008c06e894d006e2032011c0f901e61cb2009c563015632e424385488023004402980130b92001c544401380460ccc009802f00160832008c05300460ccc009802f001600440508bc08023028c02e8053002200bc01183330026002c46c878b1e4241f403f8bb6814701740118307002600bc008810f221a2c7a050c5c9178501fe2e48bb880bb170402980230666004c017800b0b862f12029c02f004601741b8805280bb008c1838011005e043c1be812a805f008c017805d172a061c011869900262c4c1b8801100fe096c7e686051e5a09e47ec407f8046004c58980111e660b442e08b9a80bb004c011801100ba2c4c1b88307000e04cc53b405d804600be21d85f506fa0484302883b0bd614b412d8f31209a49b2011c02302d2004403f8023005e2b7c1688acf00260284570800b00be10ec56c8c810b5e18146db805c814302842dc805c8143008c0088305252e170c56c407f8046004c553405d80462b6a017c0230b822b6402f85c915c1008e009801104ee028c003805d00462c94544807f177a044c5e085f5087600ba03fc007151200440098b2500fe2f048d982050b5e2eda03fc007151200440098b250aee16bc9798bb704b6468a011c05d1df2004413b80230bea13e421d807f048215dc2d792f30bba00740fb80af0142117416c8f88815f35bc31385770d5217d41358497037e07041aa407f80ba008c21d801104ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7407191cb16bd038e09088cd01c504c62e4812196aa04840ec8afc82430484008412d800e2982094c36f18a1048608c8373024227ec16890510f321e5c306881916ba40a42dc8b6282430dcc08c827702422d8c003838f14c2185430486450fd234cc7fc412194aa2d7c00385b914c22d740898b4a821f1584306882d105e20c425387d90e12400c39c83f70c75038e37480e2821b23940074047840a158c182825f2062392c659877d0eee011c36387bd203223a475d85d70bb61ccc07082b108e2069480340ed91ca081477a40e385f6140a06fc17f190d0376372832a81a70dcc59d40b99276046c4e640b7907a1322053c36505190286003804a80a3143c008404b80a202844a780a7128617344a080b712920f4c455804a816f029c00885cd0dc616ac4a289411286028405b80818ae2020205bc94b07d202844a7860d05163a0a057c6e30021029e02886850022141c37182df1289028605085c912a1028e30480d281431abc028c0512296254204fc00714d1024e1b989f281231a1c853405d89420042009c6090c06004a006c00d15ad015e53f80570bfe1b043438a891dbe452c52b4057911e2244548805d14e613cc256869105ba205c40a84a70fea024400780570ac6396419e83d707a219944e581e704be409c185911d0bb5024653f807514ae017453984f306e60a3a03ac1d9002101765488a8900be0174280894f028e29fa02eca911512017408c85bb152e29fc6168ca9084e35ac007405d89fa1adc40b84a71f1e21c453f4057a142003a028c93f03b2251a025c5b91295010e6548010807f0db405580b9112500be34782fd0b35009e07282630076219a011d2211ab100262b386170011006e1b9879e8013097c18382ae800700bc0118003004e002400d842100a1006e0b7841f0c96029a004c027000606c47138c991936350c00484011eda38b40b8855720020fc4718845101da0e9471786d71c4500260178db50072006c0258e291c4e002494d40278036389c0258e29005e36d40048e2b00860fb43d58719004e350c01c8192804f010c01381d3005e36d4057803f1b12010c01381d3021d010e01f8d890336063400183f50e5a01447f48cd8804f38ac01380e701d2038a013c04b1c52006c71383ed0f561c6401f8d890122000c0d8802f1b6a002464d91b11a8605bc4468129000600240178db5009638a400d8e2707da1eac38c91b11a8605bc3d190ad23f638bc26f80ae8037132c00181b1005e36d400480271a8600e400d8a7102e2028408681111bee027c2a685571c5e38ac39681a701ce3efa00dc0271a86132c0018e271c5a13347178043003643840e980030362024c8ef8d891c56015c06e8e248087389c71684cd1c5e009c6a184cb000606c4021805d03a6054c8ac857a80bb389c7168401000606c402e8003022200bc6da80390362012c7148e27077601a4047800901263624048818d23be37dc715810101ce037403a8e250e220f0c37781e100650176716802321a2048429f803f02f20d02021ce271c5a133471780270996000c0d88c991936010c02e81d102a606dc24e809f8682027a02ec4cb004e389c71684cd1c5e010c00181b1009601749268ccb0a5638b42668e2f099614fa02ec0030362008c26580271c4e38b42668e2f0086077c6a18401005e36d401c804b1c520eec034808f0012051402e80931b1202440c68df70202477c715842501ce0f0c03a88470065024e00181b123be00fa02ece271c5a009c6a18401005e36d401c8009012601746c44093805e389c71684cd1c5e009c6a184011b6a00e4265804b1c5211b4004818d0a5610bc71580e70261010e64c8c9b0aa2154c01f80930849009e26580030362389c01780231932326c0b78153029e3324013801b010a02dc44684231c5a13347178553152a010c01f8093a4ee3622021ce2d005e028c6da40039c4e374c001804309a2054471640439c4e012c71480430e6e42b45434043809638a47138dd3077611b4001802f1b6a03fc034808f001205040ee813f251e0ccc7178df71c4609547028045008610ac3d986f703ca312470f40438046024c5f8804b18923daa001cdd31c4e012c714802f1b6a00246a1803902c2010c00183ec80870584096802f1b6a350c01c8dd301fe012c7148e27077611b4034808f00120fd439684011c5a0fc471880431c5e06ac0ee86fb0e6e1cfc0f090ad0f5610ac1f985d11ed6186c67180e501be38846c4828904dd010e0048c9919361d6c22984430086362406f8d85031e37da0b0c12d1a86374c71384cb09aa13447178e2d036a15340b091df0e5905860178db50072012c7148e270012058471580e700ea1c443ce8a8682c3389c0258e290012114c5438d890f66306c521412d805e36d46a18039009638a471380091eda2a1c3d98c1b00f103760258e290012485c388879d0c3d000e3d387ab1e061c6400191c88087194c3218042809705a46c484491c56389c00481631c4a012c6a192170e321e843888f951836039c031816b02c22f9c06e8dd3021a06c46fb808b025a069c717847f18e504b623381631c4a025c0118ffd053a036c2408e310c2204b206ec46702c205ac050800902c638940258d43242e1c4439a8c1b01ce018c01181dd1c5e15342908d291bee0a7404581a31ff902860178db501fa) (ReplayFast.packedGroup 6 0x2bec10281ba82d32d4c04f801102d2280c2e0806f040a076458291b31ff635d41928b6c82d305a42e0800714d20c140378b6d0f7e362a0b4c169160a001c0bb8a68841f06ac26a820e812f088c1244095812a025c602400d801a2bca110c5970005071646e81c51b02364a0cac69b044103460ca8b83003e03420cac00714de09bc5858195066a422c0fe902910421e6c7a980d0832b03445bd8b7306da1b04301903e81a306540688b83141208141378b0b04e22e3413ac2d115f509c62e480d11706282419a8007216e29ba068ca090b860cd4068819484df07645bd40d18b8a034427e85ff0d0e00445b986c11dbe382c585416382c6317a132c13d1ff1089e3068561066640a40178fe1268242441c7881d04721ee43848f590e7242e423380e9044d098e33486872541021e043832c8167021c0594247810e0b82121c0870df908de0438c2a8453021c2474227810e341a10ec08720c9086e04387ca842f021c81d4213810e1bda107c0870df108360dc8ce881d70a2c075847d088a30f2103d281066907ce1028f1883e3170c4c941ef8b862e8a0f3c5b914f500de01b8d9883bb29fc50c90b71745075609e8f08807f045401f87871ea5071646e827b04fa38320dcc4c3186905ae34c8d3a808f021c0234089802202240ec8974811302244cc413d822a00fa044c0070096022449d813d136e170414a8d751ff646cc0bf825b267226d209ec93b000e012c168905115f61e4c14a8ed522f601ea044c373000e0d4c0254087810e0224653408b8bea10d427d85e681131e24044808a811f3b7c008408b80ea022a046c35105820d3a045c08d102e1e24045408da052021a045c007182221ca043c0870ece406403a813d11820226045808d1949021e09e808710da01d44608089011a316c49085c1122223a40e24087827a0db403a88c1010e023c04481dd0f1a1ef447983730156007c4888c57123610ec08f8da5037235ea09ec0110d0a1b8c09e8a552412023c044808d0d8224640558c1502d6308a09ec089011a04f448c902b190904f603a800703aa04f4439885f03ce171c448413d8dc61a140f781d510e60a0c43b885f207e04f40f38890827b022c04484a1031e06740e981d71afa11846bf813d081234b20eac1d303a907be2898507011602340ea887310f6217c0f388910b82220c43e8697194a0d7c8c7878d0a5a18143de883b1071079e0458089011a316c3b39019194907560ea8089011a210c41f8c110f1a1b1c4748c5b109e170442c41d5823607520b5d05902d5077660881c483ab324460841c5800e22520e1c0d90685070628f90db19d106fe2fd90328197025404b80cb019a2fb20ddc13114d1069e2828010834b30d461b86d48347164468a41a19d722f220cac00714dd064e0038164831b13f427980d10b8a063400881d313110636008916b22e106160ec800a828b074c008410f9cb2003a076d29d222900a635286af0b9a170c01486c30d79038e1b6828c815b0bc411b405380a6180c07680e3015a4182071cc5d0b720dbc01080e306a625ba076c0531f7a317401085b901c605dc4b740e3814e4d3c4b340a787a622aa050c10f1b29014e37180531eba24b2029c0210b9224e41e988ab0b7224d2010c0210232051402980a7125602844b280b1009642dc4c140a781422594058804b0042046402989832052205c322878903fa038a050d14b1306014e0c380218142029c4c1805300de40a4410879b103a1c24010897f216e24ac2fb877b1092211484581fd2376259414f88d7048225f2029c02112fe17cc34380a713061afc02989791952007c76f857b1256382c4b240a78b861a1407686e5004225fc053892b0162012c182806f252e27da076c96501da24ac1688007009624ac4b28afb040a04c2076c36d004225fc2fb86bf207e0042010c0210b86001c02580210ba201bc0768185072e1b942dc85c906ca3ef4176897d0516194408c836f1cbe1a542a290bf1b9a03a411d830504c9061601081850d2a27da0c2c96506e6001c025806f12ca061408c860901da3f6416481f2830f172408c40ed9256001c025806f030a03b408c41858b9200860508021023217044c1806f205242dc40e892b06da17f417885b51f2e185c4be4021930600b403785631aae42dc87f81fd004224aa0bcc323041d037637180dc82d71b041bb40ad8d7e02b2083c5f7020d05a676682e682cb015c54f41638c4e4bb20b0c3f5088d0546631837304be3e8c29691d502fe455429441478236330a0a2c5c100dd04fe1b98164826300b4037412d960a0b44501402d8b86004409685c1026216bc2e09029102e207440a87890e123b546088119027e0e3c37a901506fe229c57f9341005a42e209fc1190c0a18343288fcd07222bfa098c11906ce1bac19f85af0ca21922096c5c102320c1434385ff003e280c5a986c11dbe2c1411482d1025641445b687950ae24bcc3c483b8825301bc090c5c10b8616bc08c8abf157240a440e8709024100b6074846900590486306801f13a243c455b8aa080df01bc09640e38dd2187412d81290e6501be09080e315fa0dcc0988b630d1a19143f4870703fa096c164827900de27ea071c1210b92038c09086e916c61a3435986450252205c0fe8789244a1872071c12113f604c45b184770d1a1acc40b87f50b6a)) (q (ReplayFast.packedGroup 6 0x33c42e8828a80831a1c34285cf07ea08bc037823f1982320c61087190f42010402a8279195a11ac678935708c6122a02acc210e321e8438987030e223e5401d806f1982015401d806f198219a4367863919e24bbc2f28ce119ba431c01781490ad6082a020c6870d0a173c1fa8c8318421c643d087110f3a00ec0378cc1047a08fc33486c90d9e01042e885e900c2015431c8cf126ae179424180cd19c24b5c66d81bd1739018633486cf04ee07b202acfe501761232027c6870d9e1a24916805508c10106342816880332fbc0028018807b00ec48087190f4211aa00cc5bb01590016008849b007a00143438685004201042e78595009e300c75b8be1180601bc5f580210d0e1b4434286cf08a6006414d8bdb002209fc17584950946058438f81cb1eb2036c94a82c117c9013e00280410042013c03f8ce880831a14020403d8d0a00f420e80418aae01040b8851e80831a143ad855700c2145201ec03d0b760014010804f19d20084002806f00fe2fac5f98bf9054601a41fc8bf7088a114c5fe8bdb08da0104070827f0fe206b43ad8c0680ff008403786d10d0a1b3c20384011a06331c229829b183e09fc2aa815702c1013e5f08c890802323a01ec6870d0a013c2e74005849600f466d8bef0006104c002802119ba10041f88ce8807b00f45f7824b000600160378cc101ca33c434386690cce1a1486a8cdd07ea001201ec06f0496199c3368cc117de000c66e80e5007a0fec01089010b7610743888ce91f2a222c67687fd069a335c03f862f195a15a419b8c4d0e02083203fcce917de01bc66080e50cd6338461f84cb09a23134665852b085d01be07d8cdd00de00841ff8ce500de027c32992a900fe21aa07bccdb08a6306204fc06f0d0e1b3c00c407999da1354626406f813e03dc0ab83f500de020c126825317de000c64181e3007601e43888fa10caa335c54d8c4d02e231c4106409f81ee076c0e48667074e055c1fa806f0cda19ac66b80fd17de0934129834d0006320c0f1803b00f21c447d08a9b189a332c1a0809e81fb108c0ba820c81ef03dc03782c90d0a095c08c85cb0b760934129807f17de000c64181df01fa33a409082c70f824d0404440fd80760fd420e84170a9a054466e8ce519b633b426a80e7076a313411b80fd14e1048636886c90d9e05740af8c4d18e2069208cc06f0d0a046203fc6670cda19ac0d981b5036206bc1a78527038e01fa08cc1d9054e0c02066c66b0b3d01fe343868500fd027e3438685024901be333866d019a027c037834c81f7095c5f7406f874e01ba04fc0cd0482027a066c24d04ae027c2dd802101f6033406b8119021903ee03780fb113a050a07dc09f0b76008412b80fb00de04840ed8f470219048604f85bb00de073434281c081f70bec037c09f0b6a04843438685029604c407d8c1700dd04c604f85bb026200820a5c14b024206cc171839282970484343868500dd0486090814b013e19b41ca4121813e09042dd8021024204c612b810c82431a1c3678019023319a4333886b0b4d027e0908167049a0464098809f002105a6145936319e104c633486670cda1a1436782b723b20ae41a6919f26c633fa04fc6850d0e04841298167013e04c42e741198d0a1a1c090825302ce027c12685cf02320044098c5050a7204c477841198cd2199c33686cf056e04620b3c6850d0e04842e786d10d120ba40e88011227e36c20a8c41d082e3374672820919b504c617782e3093104a630b8128825b2f1c3048bc8825318345e6412184ae2fbc32985cb015b02b46724119a3b20d3400541158a120042056c0ad004104365f780af99ca02b61ff8cdc813f1b44367818902cd01be17c8cd6805b099c8ec88e08057180c055843707b6117a010c00700ea02b40168aff00de027c0158147004100ae0088fc70055027e016806f002200ac3528ab90586046c090406f805a02b45314031822a0d1a016c02d00de00c44fc934f03b2278a018c60d0c6e1654018802b0d0a027c1b680e30daa0a2c679409f815e00aa037c06f04da04c2037c007013e0464306869500de03b6168920080df01d452440318c0600c4037807501da001c52489bd06e604b408c82d107361e542fa87f5021903b60768128825b1b4c36286e1005503b6301807501da278c2fa8fff160103b6362802b0da603b4370811881db180c076802b0b7227f434a80ed0c0617d44ff8609226d04a62ff806e815b16e4015409f8b9200aa018c5c3005500b60c3802b813e00c40038011005a01bc8148817094e1e243fa802b021e003c346856314ba45ac19e89bd0462046481381510bf61284302862b149100ae04f8031002200b4037868d211642dc8148815005610a44ff402b83fa01bc814881d0e12205c015902910421e6c05586031bc23d4c580402b8c0600ac0568118805b027c0188011005a0764003801f137a003c2e0811914920b440358128806300440ec809f000e00c48a58a488063027c018806f216e04b4037908b03fa40a440b87890ef20752096c09f2296278a090c1d3004100c62c181310b8204640908007025a00c4524412d813e40a440a8ed522f604a62d78a628243170404f812911aa0482094c129102a3b540088119067e16bc57f90411b2904a604f8583202e04a204fc09f063205a403a8b0502320dcc1a98a03025a) (q (ReplayFast.packedGroup 6 0x1dc4f38a170c121bd203bc01500ea42dc58a90ed174101be03780152052205c3bc903100b901be00a803f003201d481488151daa207438488170fea1a3403785af0b8a008403b89e710c6285c8058a15059e0b5444290bd0c16045c1bc80b280ef0b4413c8b1921ba2c5a037c015268243fc2d78ba680bb00fc00a80750032001c526800f21da270202cc10f14f100fe01f800714fd00fe03a801500320c640ee8bad001640a440a8ed5103a1ee440b87f5066617142d7802117520e1444090dd0c2e2a7484d846f085a0e3c0d687910a65006600a800700b200640ee8007003229fc03a8b1b002a40a440b8779060a0c740fe803e803301d400a801900d242dc03089e72052205c3c4805d04c901a6003807500c2293200cc059000e29e403a8b150ba200541b980190fd101760fe805d00c3452c00a405d802a01640038075162a422c526405980ea017458d8075002a22b400385af0b8a2c5c010868f09fa40a47e28d0d1fc218349a08817103a03a424481ad05461de43dc821701664c2c02c8f7906fa08e202ec015003e001c02e8a7f1432171401084fd1c15017600a801f0b5e40a440a88211daa1e6c382917b1429016603a9031149900c6807821c802b00545d880310b822e92018c03115ae016458e805d1436073c030405d80b22c740188ad7002a2ec402e92f91d962ebc12d8e11066a158400381f3150101763c58f2120fa018202cc00500622b5c1be801517620d9c3aa8baf00b2286c97c80090f160cd43ea85b3004202c454082051a81016600286e90bf60d9c36a80ab0f520bd47cd82550e4d00c60028015176217ec01883670dd21b5402c8a1b01560bd47cd8c5080b30014018801517620d9c3aa8baf0dd217ec36a825f1ffe2a040fa8cae80632c741b980311436001c5408305026500c61b9835300c100560188ba500ba007c02c83dd0bfe2ebc3048a1b0c6e097c03485af05163e2c00a8cbe80d3001430480111dbe2c74031c3730256197489d4059800a01745d78031174a007c50d85ff00b219dc2b9856f20ce0cd404c932904be1fec3b6801118b63b7c58e405980622e9400f8a1b00ba2ebc12f85ff0b26473c0fe800700b20d9c0188ba504aa1cac0d48b9c80bb001435f8031174a007c50d85ff00223b7c58e82d106e61e64306807a80b30174540403180b21fd40188baf11ca004c50d403180b21e243bc84a70062286c003929d150100c6018806103fa0c14034403181560db42fa80630b0e162c540855f079a0c84016803080d302ac449878104b6462458e40638b160f34112405d84ea2c7202cc00500ba01641b68013186640245d78439086a442c8b1855b0021016600288031436001c540830500c644345d786bf0bea01648788b1d1dbe2e72031ca811436096c0028305040a44347fd8baf163a1afc2fa808e80bb0f3402e8a1b1f5a018202ec06300262ebc133880300ba4b0c21a88f518be2e72031c3cd00c607f40038d211501018e1e688931436028c5d785f5100601648788b1d03b22e72030c007150101761e68487088a439431d8805175e1814970833480b318143068206807f00fc10a405587a60082027c5cd004101362e08a7880832dc462e8b94807b001c5284037800e290200cc68d071e3fe432287070c2a011413c881a800b0014020804d000a00f4041803709de006433386850cd616ec1278cf119ba13a411087c0808306e401b403d806e13bc0028f05041900de01b800508421a1c342803d0b9e0064364806f037e004201ec595000a00dc12a8421049e00f403e8efd19d100f6002806f1f72320c6608003079e306201bc01900de1b243678657000a199c3428ce90846093c1314019802200f4010801919ca001466e83fd07ee00dc674403d803233940378cc10c0a001436886c90d0a1b3c3448423083633747ea8ce90aba336c07980fd000214b46568dc9011205b460c819704aa0694641829304f202e200cc49b000a00640378cc10d0e1a1401082550b9e320c66e824f0b2a000c1e79295183203dc3ae8fb908920ed41fc87ab19c233a4236854b02e601e41f940198942337400280190846008467283f7006f106466d401999ca33a400c8cdc804f100c010401987fa0062002c00500ba00142e5810d004100662e58020800b00dc037800517de333401e8021004e006434386670cda1a2412c85bb028a33940018639054233c402a804f0e221c4c39a900f008233b43fe834d00b220440cb822d0fbe306202cc6d10d921b3c0d28059248a0832020c4690081016600186670cda31341a880ff02b230bc66b81b31045013e002803d17de01bc66686d10d921b3c0274055804201bc36886c90d9e0ec43fe8ced08d20104388804f929a01dc60c8039032e0692020c0630da21b2436784af043631a40d5818b189a06940db80390996054410640378d0a1a240b2806f000a2fbc666803d0042009c00c868704b207f42dd8003054200dc0ab90890e221c5c7d08fc305b609dc0208bd1066a013c2b081e103e63e1a020cfd3046640a479f81ea806f1a1434481650d0e1b4436486cf006e069401c92831b3242dc08d89a8806f1a1c3448059025e08b40cb8277006e306201ecbef000a02ba013c06f198100660028ce5049601bc0028bef199a006434386850b9e0fd402087531982320c656803d004e) (ReplayFast.packedGroup 6 0x273201bc00b03b22f0a019c04d02c900be2938014805b04a4096400b805a007c005402d8066051403a802d005e25b40bb800a805f00cc34681368017004400a802f0a5a002c02b85c1006d00be02b800b0ae235b46e4400b80ae00bc04a800a805f015c04a80152052205c40a87790d1a015c2e0803320623c248a581fd097e130c2e285af0c1e00842ff855f012e164c1ee806b00ee027c04d89ef005e27b204fcb330ace2cda04dc5a105222cc204ac6eb002a1b0405e405780220764019801100ae046c00381d32296026a02bd029102e1de47848033802a004404f8007012a015c019852d2262003c2b88d6d013e004404a91990067001c02b8037001e00cc0c684fd0a020764259802100963cec0054037a2ee3d9400f85f30ae20cfc2e28097061e084486685af006e15e41b0813b0b1212143398b75069900ce79a881d0e12205c3fa878922ee3d9400385d10c1218ec24381d9001635dc06785af006615d412d926b18aa19848c48a52813f00440168007012a015c04f80a914a20dcc09c8a8d002a029c6b740a9813e1bac057409f800e015c016800f0c120e3c0ec837314a1025601680110b821b9c00380150bf6027c8a58a5080f315dc04a80c501aa099c1d5406b9c7e46ac636806a80db4b2400a405f8c0611740548458805b017c03c802c80570f84015826900da00ca016c0072052205c253802d021e07f43fa800f00be158c101402d80be1afc05886af005a064c045c083002100b6814881d0e12205c253863700be1afc03f80ab06da180c35780cb0dda00b40fe8017020e0b2431f84871f02317a016c0ab06da180c2c3858b0abe0f34016808b18bd02c60039029102e129c02f86030b060d9417682b3002e07f4276810e815f0d9c04c40618a4a005202fc075000e017c0578061205242dc410911300ad017e00380af002a02c402f9029102e1fd40308057044e2394529800f0aee35bc1e386050d020e3c059c36f210102c685b80afa296279c8a580071376017c81488170ef23c24030881513e2089c4f682410162130c2bb828f04020f1a030c0af00c240a440a8007229602c64dd89ef0d1a10a2057c0070022329c94e80610fea129c0078f8d079a2994213902280c300442f886bf00c2128405a40a78c0a1bd2021cba5000e2a4c0538b2f25a60d4c51480a7165e001c5498373060a010c5e7812b02262f442da83348087010c5c48697014e2cbc1b980af10521b72057c00715260c140538b2f06e61a5c487852d0a6202bc3bc8789063e0c748c4835d020201140f2817f0302149c29487470956084c407856d08762f3a057c0a711f62cba053c1d917710166301805880a724cc0298938814308140bc405d81422c3c2e4805c8143004402e80a7004201dc58480af241e16e405080d0815f259c02e86e3014e00840038a4b00ee2c24331820513ca02b600a86c100fd028632680a0814f173402e40778b86017603b8021000e292c58880a7102e20543bc8ed500ba2c242e085ff003e2c3c4f28309002a40c42d081fd161a16bc01b8571193a0a3c09d820080bb2c4405388170f121de40038a4b216e01744f240a780ee008458883091e6901de58885c51612001c52590b7205201dc4f24005800a068a051c00501c5027e00282868133001422d408f800a3b7a041c00508950206002931880ff0014904407b800a0672035c0051a4501a6002810880c3001464f4059800a32d2027c0050a85011e00286d480830014341403d808e0a62017c5672052207438483331a22181c981806b005e03a411d4037806e06140084037802a00dc2d7803d006e15c4972843b002217fc9ac8537202203ac2528080807b170401bc05f028a01d401084fd008200dc03a802109fa010401e802109fa416a020c68d026e257482d896c80330e0c010401580ea005402c8021003201a458b85c91636010458385c3014e2c52020c019002a31745894019800e0064027804114f1013e0038019002a079c00c80150b9201ec53f404d8c12003a01fd20f0021006600881d3007e00640268015040a198c0274019802201040308a13002a01a450a8019143201ee0278373014101a62dc801480c3005402c85b9002a1b8c7ae8005007e018400a86e301c617240108bad175212445bb4061800a005437180e30c6e0a2c0308013174d0186002860d19e6482202cc5cd002901360bb892f002a01341028afb05a217244cb404d83e20052020c5c3002900fe00a85c3007e05dc509403f8022006400a81ef002a170c1688015003209dc1cb803f009e00543718f5d16e200542dc8b9f07d2395a01fc0150b7217340208b9f07aa00841f4860d1d0500662e48015802a013400c90b700d1006600c85c1009a00fc12f801500ea2c5400387e914f1013603080152052205c3bc801900b201ec003804d003101ee030803f002a40a440b87f5094e1a3419e406180ea01844f3403f802a01d403d803f2296279a01fc0152052006404185c100fe17c435f8075002242dc835803e8107005403a914b163101fe03a88db162901ee03480152052205c3bc801900b340c41158f08807f452c5264019807e007c03d803f002a006481488170fea129c003800f00b2186453c407b802a00fc03cd02900ef205c037c7890ef201768188f0903fa04f201fc01500ea006401f805d00de)))) (q (q (ReplayFast.packedGroup 6 0x3a3c0d58e7d076a11cc12782570006396c7ef81e30542090a019c00102ae48fc000815701e600cc01a85cd010900ce019824f000500ce03a8001111a378c0198e8d02b637042e68112806701d44468de302ae48e40d98e67066e0ab48c080f323de360c6ff8103036a3a3c20c8e73006638641288fdf011639f2019c337048e0ed473e40318d2a1a5c068402f8b9a0002015c5c30001007e73c8e91027e3a0a00bc1b30725004e00980171aba04bc7504017825a04dc6b040139d3a356c0988e98801b352c73481311cc5002e2dc800080131724000c01103b200ac003800d011e003400985f500560c140058001012e024c08f806d0f76320402b825b0c0a1a5c69c91888003002c00680130bea00ac000800920621df43bb87790d8e3b5480c87950e0a02f408f806d0b8a05843dd8c8100ba03941e6825b0c0a12b434b80b7050a0a0439986d9023a038404e82cd070214bc01840098026002c2b8800d005617d4065800903fa4b942bc85af023e04ec00a81270f76415c03086730699002e006800b002e0814049802b060a004c000801f01d6005423a817f098e321a00fc00d0022024c009802f014a012200bc00d00160c14009800920623f9c3bb80eb203215dc08f8c050bba096c18980b30e650036009802b0bea032c0038017003e028c182800b0dda00cc0fe8fe7001a03aa019c0ab003e0db42fa8107023e4b0c02d849b0232013a009c001006e004c01b800700020024199802b008600cc026803d0ac603da01ec0010c12018c05e803d01ed0136182803704be03ac067856726524a5c7388ec90fee1fd40058f210fb2200c81881ff0b8a18f431d82d3027a30a454e4043806e001c0008097009a0c1402180eb0ace1a548bd882d0ef2203c25f8f0880870004003804d060a024c021802f0021010e2d78057001612b434b856301f500be0498007009a00244e480c5021a02e406f802e801b01e40b140018056064c01580b501a6003401b83050bea00048c491e504b605fc08f8be9002900061a9800d006e0c1418c878b1e4240c40718001022e002a006c30506320d4c04d91b323aa097c071878d00161ef486e8042801303340158081060a01bc041800d00d6026c34c8001006e0024053810080030c6402485f5023e0bfc00a817f0002314c071800a802b047c2fa8015024219f4093400d8056020418280cd00de017c03b812b0019017e18280cd0106017c8dd4083816a027c04b8699025600dc2fa8049023e03ac306909502d6002c0bf8571024e0052037c0cd005602041828083016a027c34c806f105a048c44280eb009200da041c0cd06a602060038080809317d408f857725c217b4302825b0091017e34c87950f261e2476a9249154a22140bf852d00bd02060158165016202bc00b8149009a1a64076402b802200ac0038083002e01341b98081011214b408680bb095a1a5c04886dd105e1f4c26b85cb024a0252044c4a10bf61704005819b031e46ec22e80150f2a109c01b87f52045020e01580830ef223ea041cf0902360222015c0070162042400885c1001600ac0418fad012d04262e085cb02b1024627a808881030044015808080bf005401b404f823e005435f8109009e017a036c5710d7e047c03687bb0bba049c0fb809082c3047c64085710bda0afc692859282bf047c9ac415d82661fbc6de4091818a024208bc6950085044e6f18e8d02ba3c146a940fd9ce6354c09b8e7c800315c40bf811f02323014640825b0c0a0004135918f00da455a047c165009a023c05882d106e605243cc408f809a00cc2fa80fd011e0042050c11b0141042608481170241043e062802f021e044c6df415980aa002a0a8ce79026e3a0a0a5cd9f1cb609fc70c40fd809a1afc019c03301f905260b2860500661834075811f25c1005608f8014804310340104145881600820a1c3e7004104fe1fb8020827b1224010413987fa008209bc3fb004104ce1ff802082631004010412f880e0082096c3f9004104a62048020824b0fa401040158a520052090c52b0029047e21d80148233060c00a411788820052089c53b0029043e29e8014821b14d400a410989720052062c4b30029022e239820e80b317d40e14017802e0594045802b8d82005200bc015018a04342fb81090c0a1b0431b801f001602ac21d8f8925860f34243847d100a03ac3ee802b0c76200c40084a70f123b542c5858503fa04fc00b80b100b23af2084c109021b00dc009c01f0026002a084c36d002a031408f40fd806e03f400841018086002a07ec16500c6076405840fb8fb620bc44240a9804219340c8854f25a1029e48f88d8812b16d4075408983a60222021c5af01d500de0218095002a00dc054801106e61b0401b80a901f6029c2e0808100160dac007820523f103ee01b80a905a20e6c3c98ed51b2a03ac003800f15f6081407bc5af0015010e0fd803702ee02a2005c00b00850036005800c8113002c04440d38016034a05cc00b0171024e005809281d7002c19a40e58016478a071c00b2279036e005933a819f002c9b140cd8016467a062c00b112d02f600588bc8177002c53a40b580162cea058c00b14b102be0058a468153002c59c40a780162f6204fc00b1561026e0058a34812f002c4f94095801628ca03bc00b13c101ae0058af480af002c507404d8016) (ReplayFast.packedGroup 6 0x6c076800f0c0a005a010c06f001a01a4003860d004203b40244021a00615843f084a70f4a200c2cc90f1024a015a00cc0110016008c015800700322a440258a97200623243f5401980de0034032806900c2001c00c80890002036c51685610236491c0ca8776803301bc018800d00ca008408d8019034100867d689a8803301bc006806909de046c050890900a22e1c256812509921f243e287cd0f5a1f3c3cd81450042213423480e70a6208a416583a2802f008c02c85f50022002c037800d00ca047c00b801503f219fc0db80188047004403080ac803b027c1ac40198026017c046401380120034015801d004604540d38063002600bc0a687ed012e0062017c00d003a008c08a91cd00c60354061810e8047003401180650021008e802801c8027004c006801d007605cc91b401d80220034037806900c2001c005801d012600bc01592bb00fe48b42ab8041000a1c7401c8033004609343a981c50101008e0038061001a01a40328557000a00ac00e806f001600bc0498037257601fc916871d007200cc0eb825900d6020c043815d004500e61b48c61269500ce00680691cc604cc6a5402f801a155c00e80690031007600e80298832003200ec257001a155c00e4027801a01940348ddd1cee1354013401d800a00e4006806500d23ee4030900920ba33649538099003a09cc0e280811cc204fc73140259d0600cc737400d814a0044006836901ae031c06c802f0056002c004800700c201bc021866f03a6054c02d8245004a00a473a9333043201fc047839880530034063802f092a001409c8129004f39bc10c8d4e804b00341b4802f001200940968027000a1d6c23e8e811d061b5c7314025801a00bc1b4802b00a639a2006c00d005e002401281d31f6d00960068157005e0014012816f02ea095c12a824f005239746e180e91bca0014005800907de39fc1ac935708ce39a406082a91c9100a6005802f000a0094127800300ce0954006817502de01f4014802b004e04e47378ddf1b7a38543f680ff008a078c02e82351a6e0ecc73d821308ca446a014c03f001900960128d55026639fa012c1290272353a006c00d002701bc008400d805e002c00480070026009404a809d21f6003406481b3036200a402e8245018205f456d400d805e001c0278079017e00a4802800c804b004c005802f0056001c048900503ae00e40519333043202149028082802701b4004802f01f23edc04890050eb6002c01580070072071c006825500f6086412b824f013601d46cb80251a26015c4968147137d003601c802b0016001c006933300ea004a04dc091007200bc015800b043201d401280d1115e000a036c02f00123edc03080430cde01fa006d2050106003202ec05d00d9021604d8085025204e46ae409b9abe3a7c0988ea6810b35840998ea080db00ac01c808500ea026c03640a581220042051c075010b02147508ea7027e3a72042c0851d3e04b474d4085804e04e474c405d80564aea02dc02b25760074051805b00ba017c01c80750026074c0eb808481470184021408980fe289a029c05501110006029800080eb01d4054403f807e000204fc075043d027603a91ee805300a4000409b81ba000204bc07501e1025603a810a812701d407a4091a2b20002047c0751de1022e0aa8000811301d4968408780ea497a041c0750e41020603a92ce80f748fc000407980ea48e203bc075077d01ce8c1800080df3174000406d9c2e0002035c07504c101a6287800080cb144c00040638a0e0002030c6e30001017e352800080bb1a8c000405b8d42000202bc07500b9014603a8b2c809f01d40ef404d80ea294a025c07514ad012603a8a50808f01d459440438d7a000201ec075137500ee0288000807301d41c640178bea057a002c0010b9a0004002803f0071001601d8255000200ec00b8ce7000e1ae42e18019000a4ac484e403b807a005c70c8d530076010c00c403d802e05ec01c4017800216e400b403380aa00b200bce8d007239f4098812d1aa639cc12b8e5b007a093c12a844d000638647428017008e399c16282bd1d22391c25885971ae5005e03a8e8d0262354c01c8033066605bc00b85a880673a340988d5304ae396c001803904721d64781803302de05d46f18dc109a20502023c3bb02de05d46f180871b8100f60008e8d0262354c2e482571fbe367c72d803904aa38640a5824f00060a840f183cf24d2237c03981431d220a2c2e8803d057e0b147238e6703d20dd4434403d80ea0ccc319832f02de16a201cc00100723a340058e7d026204b46a98e731f72086412b8d9f0b92093c12a85df1cb6000c70c81351d2100e600085c30072006412a8001007200cc80485c9000e012c7dc82570296014c0084039807a370420c8d530072010e00084191aa6339c01986bb00821cc46cf404188ae01ea01ec00719ce00dc7828018806f47ac99980010d72163403440338002001c017803700664c3c0898ce702ae066435d80470032163c9994037800200dc62e8010806f06c40ab814f200a044400086a519ce0c54020802f006603f42c687ec806b041491d4033800200cc19981570b9a4a9c7dc824f04ae38646cf80031012396a019c00101e6055c0198c5d0b9a401495392131f72021410c8de31c32370401a8e7300ca056c07f8e8d0a9a)) (q (ReplayFast.packedGroup 3 0x6009825d00460034008806500de017c077802b0016006400780011f5a006c3068015002e0084139811b1c9a097c4d340158022008c009800d00ca01bc02f80ef00160a2c00e811f002a17740db91f6804300340328069000e39e49998dc6803700440068065001600ac01180011f5a01bc27780d1095a011c4d2811b0992444c3e6400180de00c4006806500d213bc000811b003603442568edb0991006e037800d00d213bc306801b140e12b409284c90f921f343dc877f1b66166200dc2bb2005003e00c80230056002c003800f138e271401e837308e9003e00c801100de002c018802b000e0084068804d05a2) (q (ReplayFast.packedGroup 2 0x1947dc806f000e00d40db819f0aae4172001c0130022002c006806900de00ac012824f000601c41a580770aae1534002801f027e165c01380d080030044011800d00d200041e68055001e13fc00b80110026002c037801d0c66035411f834b00e6022a007c3cd002200ac005800d00d20a2c01681511ab1) (ReplayFast.packedGroup 0 0x480130022002c000824f005200141a5801d002e000a002c00d00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35107 : (runProg 6 (evenMask 217) (s35107,get4 s35107 0) p35107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h63 h64 h78 h80 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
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
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have good : Claims4 f s35107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,Z5255,Z873,Z873⟩,⟨Z1827,Z6012,Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R (R Z7358 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4287 u48 48),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5395 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6360,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4662 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5594,Z1235,Z1235⟩,⟨(R u42 Z2258 42),Z6600,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3326⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4846,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5800 u48 48),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2556,(R (R Z6949 u28 28) u92 92),Z2556,Z2556⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R Z5294 u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1863 116),(R Z6076 u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2852,(R (R Z7578 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4359,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1135 7),Z5431,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2070 102),Z6428,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3046 121),(R Z7778 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4723,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5633 u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z6674,Z2336,Z2336⟩,Z3376⟩,⟨⟨Z705,(R Z4886 u48 48),Z705,Z705⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5824 u45 45),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u116 Z2640 116),(R (R Z6997 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z5321,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,Z6168,Z1914,Z1914⟩,⟨(R u116 Z2909 116),(R (R Z7644 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4463,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5473 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z6494 u28 28) u92 92),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7826 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z517,Z4787,Z517,Z517⟩,⟨(R Z1365 u28 28),Z5675,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2449,(R (R Z6796 u28 28) u92 92),Z2449,Z2449⟩,Z3433⟩,⟨⟨(R u71 Z751 71),(R Z5200 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5847 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7132 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3694⟩⟩,⟨⟨⟨Z88,Z4206,Z88,Z88⟩,⟨(R u29 Z1038 29),Z5357,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6240,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z2946 57),(R (R Z7733 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4603,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1208 u20 20),(R Z5492 u48 48),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2225,(R (R Z6546 u28 28) u92 92),Z2225,Z2225⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4810,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5695,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6852,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3519⟩,⟨⟨Z811,Z5220,Z811,Z811⟩,⟨(R u102 Z1751 102),Z5974,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2749,(R (R Z7251 u28 28) u92 92),Z2749,Z2749⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z886 u20 20),Z5280,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1836,Z6020,Z1836,Z1836⟩,⟨(R u63 Z2827 63),Z7503,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4298,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5400 u48 48),Z1105,Z1105⟩,⟨Z2036,(R Z6374 u99 99),Z2036,Z2036⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7756 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4681,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),Z5619,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2275,Z6616,Z2275,Z2275⟩,Z3335⟩,⟨⟨(R Z651 u93 93),Z4871,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1585,Z5805,Z1585,Z1585⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6961 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,Z5301,Z909,Z909⟩,⟨(R (R Z1893 u38 38) u45 45),Z6092,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2864,(R (R Z7591 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨(R u102 Z292 102),Z4422,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1143 7),Z5437,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2081,Z6448,Z2081,Z2081⟩,⟨(R u121 Z3059 121),Z7791,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4771,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1336 u92 92),Z5638,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2345 u110 110),Z6700,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3384⟩,⟨⟨(R u7 Z722 7),Z4891,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,(R Z5829 u45 45),Z1641,Z1641⟩,⟨(R u116 Z2693 116),Z7010,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),Z5340,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1954 102),Z6188,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 Z2916 116),(R (R Z7648 u28 28) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4486 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5477,Z1182,Z1182⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6508 u99 99),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R u126 Z3200 126)⟩,⟨⟨Z535,Z4793,Z535,Z535⟩,⟨Z1386,(R (R Z5680 u45 45) u48 48),Z1386,Z1386⟩,⟨(R Z2453 u127 127),(R (R Z6829 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3446⟩,⟨⟨(R u80 Z790 80),Z5204,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1704 65),Z5854,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7163,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4240,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,Z5361,Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R (R Z6254 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R (R Z7737 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4630 u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),Z5497,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2239 u99 99),(R (R Z6554 u28 28) u92 92),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u80 Z573 80),(R Z4830 u45 45),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u126 Z1544 126),Z5700,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2521 57),Z6862,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3528⟩,⟨⟨(R u1 Z823 1),(R Z5240 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z5984,Z1773,Z1773⟩,⟨Z2767,(R Z7258 u99 99),Z2767,Z2767⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R (R Z5285 u45 45) u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1855,Z6048,Z1855,Z1855⟩,⟨Z2832,Z7518,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4303,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,Z5405,Z1123,Z1123⟩,⟨(R Z2055 u48 48),Z6392,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3021 57),(R (R Z7762 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4687,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5623,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2286,(R Z6640 u99 99),Z2286,Z2286⟩,Z3351⟩,⟨⟨(R u78 Z683 78),(R (R Z4876 u45 45) u48 48),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5811,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2602 116),Z6978,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z5307,Z935,Z935⟩,⟨(R u102 Z1898 102),Z6124,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2875 u127 127),(R (R Z7596 u28 28) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4444 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z5441,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),Z6460,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7800 u99 99),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4777 u48 48),Z493,Z493⟩,⟨(R Z1340 u92 92),Z5643,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u63 Z2420 63),Z6725,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3390⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4896,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1654 u92 92),(R Z5835 u45 45),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 Z2697 116),(R (R Z7043 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z5346,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1962 102),Z6200,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u116 Z2922 116),Z7659,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4498,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R Z5483 u45 45),Z1197,Z1197⟩,⟨Z2198,Z6520,Z2198,Z2198⟩,(R u126 Z3206 126)⟩,⟨⟨Z543,Z4797,Z543,Z543⟩,⟨(R Z1391 u92 92),(R Z5684 u45 45),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u80 Z2489 80),(R (R Z6842 u28 28) u92 92),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3491⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5210,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u42 Z1720 42),Z5860,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2719,Z7185,Z2719,Z2719⟩,Z3718⟩⟩,⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨(R Z1073 u93 93),Z5386,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1993 7),(R Z6268 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R (R Z7742 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4642 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),Z5503,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u42 Z2244 42),(R (R Z6566 u28 28) u92 92),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3318⟩,⟨⟨(R u80 Z579 80),Z4834,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u29 Z1554 29),(R Z5790 u45 45),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u121 Z2538 121),(R Z6868 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3546⟩,⟨⟨(R u65 Z845 65),Z5244,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R (R Z5992 u28 28) u92 92),Z1790,Z1790⟩,⟨(R u126 Z2800 126),(R Z7274 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R Z5289 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1859,(R (R Z6062 u28 28) u92 92),Z1859,Z1859⟩,⟨Z2837,(R (R Z7526 u28 28) u92 92),Z2837,Z2837⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨Z1127,Z5410,Z1127,Z1127⟩,⟨Z2061,(R (R Z6410 u28 28) u92 92),Z2061,Z2061⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7769 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u42 Z455 42),Z4703,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨Z1288,(R Z5628 u45 45),Z1288,Z1288⟩,⟨(R Z2291 u106 106),Z6656,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3359⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4881 u45 45),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5819 u45 45) u48 48),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2634 u52 52),(R (R Z6992 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3915,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z5315,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1903 102),Z6136,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2888,(R (R Z7633 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z315 7),Z4455,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5449,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6476,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3105 116),Z7812,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z500,Z4781,Z500,Z500⟩,⟨Z1361,Z5648,Z1361,Z1361⟩,⟨Z2432,Z6758,Z2432,Z2432⟩,Z3425⟩,⟨⟨(R u71 Z745 71),Z5193,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z5841 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7128 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5350,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6216,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2939 57),(R (R Z7691 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4590 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1204 u20 20),(R Z5488 u48 48),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2212,(R (R Z6536 u28 28) u92 92),Z2212,Z2212⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z548,(R Z4805 u45 45),Z548,Z548⟩,⟨(R u29 Z1464 29),(R Z5690 u48 48),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u80 Z2499 80),(R (R Z6847 u28 28) u92 92),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3503⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5216,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R Z1735 u38 38),Z5869,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7238 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3754⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4278,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1077,(R Z5391 u45 45),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6284,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),(R (R Z7747 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4652 u48 48),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1225 84),(R Z5590 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2251,Z6580,Z2251,Z2251⟩,Z3322⟩,⟨⟨Z587,(R Z4841 u45 45),Z587,Z587⟩,⟨(R u63 Z1563 63),(R Z5794 u45 45),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),(R (R Z6907 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3564⟩,⟨⟨(R u65 Z856 65),(R Z5251 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z6002 u99 99),Z1820,Z1820⟩,⟨(R u126 Z2809 126),(R (R Z7353 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z881,Z5256,Z881,Z881⟩,⟨Z1829,Z6014,Z1829,Z1829⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7367,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u84 Z187 84),Z4291,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5397 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R (R Z6362 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4664 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5595,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,(R Z6602 u99 99),Z2262,Z2262⟩,Z3327⟩,⟨⟨(R u78 Z629 78),Z4847,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u63 Z1571 63),Z5802,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2560,Z6950,Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R Z5295 u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 Z1864 116),Z6080,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2854,(R (R Z7588 u28 28) u92 92),Z2854,Z2854⟩⟩,⟨⟨(R u102 Z289 102),Z4362,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1137 7),Z5434,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2071 102),Z6432,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3047 121),(R Z7779 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z469,Z4724,Z469,Z469⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5634 u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6676,Z2339,Z2339⟩,Z3378⟩,⟨⟨(R u7 Z716 7),(R Z4887 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5825 u45 45),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),(R (R Z7000 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3999,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z5323,Z958,Z958⟩,⟨Z1923,Z6172,Z1923,Z1923⟩,⟨(R u116 Z2910 116),(R (R (R Z7645 u28 28) u92 92) u99 99),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4464,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5474 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6496 u28 28) u92 92),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3195 126),(R Z7827 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z519,Z4790,Z519,Z519⟩,⟨(R Z1366 u28 28),Z5676,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2450 u127 127),(R (R Z6808 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3437⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5201 u48 48),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u65 Z1694 65),(R Z5848 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7133 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4221 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5358,Z1046,Z1046⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4614,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),Z5494,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2236 u99 99),(R (R Z6548 u28 28) u92 92),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z570 u28 28),Z4811,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u126 Z1539 126),Z5696,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2512 57),(R Z6856 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3521⟩,⟨⟨(R u1 Z814 1),Z5235,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1757 102),Z5976,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2758,(R (R Z7252 u28 28) u92 92),Z2758,Z2758⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z5281,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u52 52),Z6028,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2828,Z7508,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4299,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5401 u48 48),Z1108,Z1108⟩,⟨(R (R Z2052 u38 38) u48 48),Z6380,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3018,(R (R Z7758 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5620,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2276,Z6628,Z2276,Z2276⟩,Z3337⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4872,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1600 u93 93),Z5807,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6972 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,Z5303,Z910,Z910⟩,⟨(R Z1894 u38 38),Z6100,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2872 u127 127),(R (R Z7592 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4434,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1145 7),Z5438,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z7793,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z480,Z4772,Z480,Z480⟩,⟨(R Z1337 u92 92),Z5639,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2346 u110 110),Z6708,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3385⟩,⟨⟨(R u7 Z723 7),Z4892,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1642 80),(R Z5830 u45 45),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2694 116),Z7015,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5343,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1956 102),Z6192,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u116 Z2917 116),(R (R Z7649 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4490,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,Z5478,Z1184,Z1184⟩,⟨Z2189,Z6512,Z2189,Z2189⟩,(R u126 Z3201 126)⟩,⟨⟨Z538,Z4794,Z538,Z538⟩,⟨(R Z1388 u92 92),(R Z5681 u45 45),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2485,(R (R Z6839 u28 28) u92 92),Z2485,Z2485⟩,Z3449⟩,⟨⟨(R u80 Z791 80),Z5205,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R Z1706 u99 99),Z5855,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7164,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4244,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,(R Z5383 u48 48),Z1062,Z1062⟩,⟨(R u7 Z1987 7),(R (R Z6256 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R (R Z7738 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4631 u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),Z5499,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2240 u99 99),(R (R Z6556 u28 28) u92 92),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u126 Z3306 126)⟩,⟨⟨Z574,(R Z4831 u48 48),Z574,Z574⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5702,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u57 Z2522 57),(R Z6863 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3531⟩,⟨⟨(R u1 Z825 1),Z5241,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1782,Z5986,Z1782,Z1782⟩,⟨Z2769,Z7261,Z2769,Z2769⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z5286 u45 45),Z895,Z895⟩,⟨(R u116 Z1856 116),Z6052,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u63 Z2833 63),(R (R Z7522 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4306,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,Z5406,Z1124,Z1124⟩,⟨(R u102 Z2057 102),Z6400,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3022 57),(R (R Z7763 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4695,Z436,Z436⟩,⟨(R u121 Z1276 121),(R (R Z5625 u45 45) u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2287,(R Z6642 u99 99),Z2287,Z2287⟩,Z3352⟩,⟨⟨(R u78 Z684 78),(R Z4877 u45 45),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1604 u127 127),Z5814,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2611,(R (R Z6982 u28 28) u92 92),Z2611,Z2611⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z5308,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1899 102),Z6128,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2876 u127 127),Z7608,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4450,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5446 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z6464,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7802 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z496,Z4778,Z496,Z496⟩,⟨Z1341,Z5644,Z1341,Z1341⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6738 u28 28) u92 92),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3413⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4898,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1659,(R Z5838 u48 48),Z1659,Z1659⟩,⟨(R u116 Z2698 116),(R (R Z7085 u28 28) u92 92),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5347,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1963 102),Z6204,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u116 Z2923 116),(R (R Z7688 u28 28) u92 92),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4500,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1198,(R Z5484 u45 45),Z1198,Z1198⟩,⟨Z2204,Z6524,Z2204,Z2204⟩,(R u126 Z3208 126)⟩,⟨⟨Z544,Z4800,Z544,Z544⟩,⟨(R Z1392 u92 92),(R Z5685 u45 45),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u80 Z2490 80),(R (R Z6843 u28 28) u92 92),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3498⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5213,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u42 Z1726 42),Z5863,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2735,(R (R Z7217 u28 28) u92 92),Z2735,Z2735⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4263,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1074 u93 93),Z5387,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1995 7),Z6272,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R (R Z7743 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4643 u45 45),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1222,Z5504,Z1222,Z1222⟩,⟨(R u42 Z2245 42),(R (R Z6568 u28 28) u92 92),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3319⟩,⟨⟨Z581,Z4835,Z581,Z581⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5791 u45 45),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u121 Z2541 121),Z6874,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩,⟨⟨(R u65 Z847 65),Z5245,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z5994,Z1791,Z1791⟩,⟨(R u126 Z2803 126),Z7286,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R Z5290 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1860 116),(R (R Z6064 u28 28) u92 92),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2838,(R (R Z7527 u28 28) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R Z268 u14 14),(R Z4342 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1128,Z5412,Z1128,Z1128⟩,⟨(R u102 Z2067 102),(R (R Z6412 u28 28) u92 92),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3032 57),Z7771,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4715,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1296,(R Z5629 u45 45),Z1296,Z1296⟩,⟨(R Z2292 u106 106),Z6660,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3372⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4883 u48 48),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5820 u45 45) u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R (R (R Z6994 u28 28) u92 92) u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5318,Z943,Z943⟩,⟨(R u102 Z1905 102),(R Z6144 u99 99),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7634,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4458,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5450,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6480,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3114 116),Z7814,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z503,Z4782,Z503,Z503⟩,⟨(R Z1362 u28 28),Z5650,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2438,Z6760,Z2438,Z2438⟩,Z3427⟩,⟨⟨(R u71 Z746 71),Z5195,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5843 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7129 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5354,Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u110 110),Z6220,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2940 57),(R (R Z7692 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4594 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),(R Z5489 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2213,(R (R Z6538 u28 28) u92 92),Z2213,Z2213⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z550,(R Z4806 u48 48),Z550,Z550⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5691 u48 48),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u80 Z2500 80),Z6848,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3505⟩,⟨⟨(R u80 Z803 80),Z5217,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u102 Z1739 102),Z5954,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7248 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3756⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4279,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1079,(R Z5392 u45 45),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6292,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4654 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1226 84),(R Z5591 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2252,Z6584,Z2252,Z2252⟩,Z3323⟩,⟨⟨(R u80 Z590 80),(R Z4842 u48 48),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u29 Z1564 29),(R Z5797 u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3566⟩,⟨⟨Z859,Z5252,Z859,Z859⟩,⟨Z1822,(R Z6004 u99 99),Z1822,Z1822⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R (R Z7355 u28 28) u92 92) u99 99),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z5278 u48 48),Z882,Z882⟩,⟨Z1831,Z6016,Z1831,Z1831⟩,⟨Z2825,(R (R Z7491 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨Z189,Z4295,Z189,Z189⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5398 u48 48),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2024 u99 99),(R (R Z6364 u28 28) u92 92),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7754 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4666 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5596,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2273,Z6612,Z2273,Z2273⟩,Z3328⟩,⟨⟨(R u78 Z632 78),(R Z4869 u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u63 Z1572 63),Z5803,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6953,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z5296 u48 48),Z907,Z907⟩,⟨(R Z1866 u99 99),Z6084,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2855,(R (R Z7589 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u78 Z290 78),Z4364,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1139 7),(R Z5435 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2072 102),Z6436,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3048 121),Z7783,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4768,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R Z5635 u48 48),Z1322,Z1322⟩,⟨(R Z2342 u110 110),Z6680,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3380⟩,⟨⟨(R u7 Z719 7),Z4889,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1635 80),(R Z5826 u45 45),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2646 116),Z7003,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5324,Z969,Z969⟩,⟨(R u102 Z1951 102),Z6180,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 Z2911 116),(R (R Z7646 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4477,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5475,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u42 Z2151 42),Z6500,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3197 126),(R Z7829 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z522,(R Z4791 u45 45),Z522,Z522⟩,⟨Z1379,Z5677,Z1379,Z1379⟩,⟨(R Z2451 u127 127),Z6814,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3443⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z5202,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u65 Z1695 65),(R Z5850 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z7134 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4235,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,Z5359,Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z6248,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7735 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4622 u45 45) u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,Z5495,Z1210,Z1210⟩,⟨(R Z2237 u99 99),(R (R Z6550 u28 28) u92 92),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4826,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u126 Z1541 126),Z5698,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2516 57),Z6858,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3524⟩,⟨⟨(R u1 Z817 1),Z5238,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u106 106),Z5978,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2761,(R (R Z7253 u28 28) u92 92),Z2761,Z2761⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),Z5282,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1842 u52 52),Z6036,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u63 Z2830 63),(R (R Z7512 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4300,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,Z5403,Z1110,Z1110⟩,⟨(R Z2053 u38 38),Z6384,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7759 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4684,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5621,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2277,(R Z6632 u99 99),Z2277,Z2277⟩,Z3339⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4873,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5808,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2589 116),Z6973,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,Z5304,Z915,Z915⟩,⟨(R (R Z1895 u38 38) u45 45),Z6104,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R Z2873 u127 127),(R (R Z7593 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4437 u45 45),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),Z5439,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6454 u28 28) u92 92),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z3069 u127 127),(R Z7798 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z483 78),Z4775,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1338 u92 92),Z5640,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2401,Z6715,Z2401,Z2401⟩,Z3386⟩,⟨⟨(R u7 Z725 7),Z4894,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1646 80),(R Z5832 u45 45),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2695 116),(R Z7016 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4022 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5344 u45 45),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1957 102),(R (R Z6194 u28 28) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2920,(R (R Z7651 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z326 71),Z4492,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1186,Z5479,Z1186,Z1186⟩,⟨Z2194,Z6514,Z2194,Z2194⟩,(R u126 Z3203 126)⟩,⟨⟨Z540,Z4795,Z540,Z540⟩,⟨(R Z1389 u92 92),(R Z5682 u45 45),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u80 Z2487 80),(R (R Z6840 u28 28) u92 92),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3488⟩,⟨⟨(R u80 Z794 80),Z5206,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1712,Z5857,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7167,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4247,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),Z5384,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z6260,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R (R Z7740 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4632 u45 45),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1219 84),Z5500,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2241 u99 99),(R (R Z6558 u28 28) u92 92),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R Z3315 u127 127)⟩,⟨⟨Z576,Z4832,Z576,Z576⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5703,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2524 57),(R Z6864 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3534⟩,⟨⟨(R u1 Z828 1),Z5242,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,Z5988,Z1787,Z1787⟩,⟨Z2770,Z7262,Z2770,Z2770⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z5287 u45 45),Z897,Z897⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨(R u63 Z2834 63),(R (R (R Z7524 u28 28) u92 92) u99 99),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4307,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,Z5408,Z1125,Z1125⟩,⟨(R u102 Z2058 102),Z6404,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7765 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z440,Z4699,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5626 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2289 u106 106),(R Z6644 u99 99),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3353⟩,⟨⟨(R u78 Z686 78),(R Z4878 u45 45),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5817 u45 45) u48 48),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,Z6983,Z2613,Z2613⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1900 102),(R (R Z6130 u28 28) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2877 u127 127),(R Z7617 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z311 7),Z4451,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1161 71),(R Z5447 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R Z6468 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7808,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z497,Z4779,Z497,Z497⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨Z2428,Z6742,Z2428,Z2428⟩,Z3422⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4899,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1663 1),(R Z5839 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7097 u28 28) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5348,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u102 Z1966 102),(R Z6208 u99 99),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2924,(R (R Z7689 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z330 71),Z4502,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1202,(R Z5485 u45 45),Z1202,Z1202⟩,⟨Z2207,Z6532,Z2207,Z2207⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨Z545,Z4801,Z545,Z545⟩,⟨Z1393,(R Z5687 u48 48),Z1393,Z1393⟩,⟨Z2497,(R (R Z6844 u28 28) u92 92),Z2497,Z2497⟩,Z3500⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5214 u45 45),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1728,Z5864,Z1728,Z1728⟩,⟨(R (R Z2740 u54 54) u61 61),Z7226,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3722⟩⟩,⟨⟨⟨Z163,Z4266,Z163,Z163⟩,⟨(R Z1075 u93 93),Z5388,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1996 7),Z6276,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R (R Z7744 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4644 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1223,Z5506,Z1223,Z1223⟩,⟨(R u42 Z2246 42),Z6572,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3320⟩,⟨⟨(R u80 Z583 80),Z4836,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1559,(R Z5792 u45 45),Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z6880,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩,⟨⟨(R u65 Z849 65),Z5249,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7289,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z5292 u48 48),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1861 116),Z6068,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u63 Z2842 63),Z7538,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4344 u48 48),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1129,Z5413,Z1129,Z1129⟩,⟨(R u102 Z2068 102),Z6416,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3033 57),Z7772,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u42 Z460 42),Z4716,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5630 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2293,Z6664,Z2293,Z2293⟩,Z3373⟩,⟨⟨(R u78 Z695 78),(R Z4884 u48 48),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5821 u45 45) u48 48),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R (R Z6995 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3939,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R Z5319 u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1909,Z6148,Z1909,Z1909⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7639,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4461,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5451,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6484,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R Z3120 u92 92),(R Z7823 u99 99),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z514,Z4784,Z514,Z514⟩,⟨(R Z1363 u28 28),(R Z5673 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2440,Z6763,Z2440,Z2440⟩,Z3428⟩,⟨⟨(R u71 Z748 71),Z5196,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),(R Z5844 u48 48),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2703 116),(R (R (R Z7130 u28 28) u92 92) u99 99),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R Z5355 u45 45),Z1027,Z1027⟩,⟨(R (R u102 Z1974 102) u110 110),Z6224,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2941 57),(R (R Z7693 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R Z4596 u48 48),Z334,Z334⟩,⟨Z1206,(R Z5490 u48 48),Z1206,Z1206⟩,⟨Z2219,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2219,Z2219⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z555,Z4807,Z555,Z555⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5693,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2501 u110 110),(R Z6849 u99 99),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3506⟩,⟨⟨(R u80 Z804 80),Z5218,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u102 Z1744 102),Z5956,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2745 u61 61),(R (R Z7249 u28 28) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3757⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4283 u45 45),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1082,(R Z5393 u45 45),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z6352,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R (R (R Z7749 u28 28) u92 92) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4655 u48 48),Z387,Z387⟩,⟨(R u84 Z1227 84),Z5592,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u42 Z2256 42),Z6592,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3324⟩,⟨⟨(R Z596 u92 92),Z4844,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5798 u48 48),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u121 Z2550 121),Z6927,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3568⟩,⟨⟨Z864,Z5253,Z864,Z864⟩,⟨Z1823,Z6006,Z1823,Z1823⟩,⟨(R u126 Z2813 126),(R (R Z7356 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z5279,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,Z6018,Z1833,Z1833⟩,⟨Z2826,(R (R Z7502 u28 28) u92 92),Z2826,Z2826⟩⟩,⟨⟨Z194,Z4297,Z194,Z194⟩,⟨Z1103,(R Z5399 u48 48),Z1103,Z1103⟩,⟨Z2030,Z6368,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7755 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4675,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5617 u45 45),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2274,Z6614,Z2274,Z2274⟩,Z3333⟩,⟨⟨Z638,Z4870,Z638,Z638⟩,⟨Z1584,Z5804,Z1584,Z1584⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6955,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z5300,Z908,Z908⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨Z2863,(R (R (R Z7590 u28 28) u92 92) u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4421,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1141 7),(R Z5436 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,Z6440,Z2074,Z2074⟩,⟨(R u121 Z3058 121),Z7787,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4769,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1331,(R Z5636 u48 48),Z1331,Z1331⟩,⟨(R Z2344 u110 110),Z6688,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3382⟩,⟨⟨(R u7 Z720 7),Z4890,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1640 80),(R Z5828 u45 45),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2665 u99 99),Z7008,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5325,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1953 102),Z6184,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2914,(R (R Z7647 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z322 71),Z4479,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z5476,Z1177,Z1177⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6506 u99 99),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3199 126),Z7843,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z529,(R Z4792 u48 48),Z529,Z529⟩,⟨Z1384,Z5678,Z1384,Z1384⟩,⟨(R Z2452 u127 127),(R (R Z6819 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3445⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5203,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u65 Z1703 65),Z5853,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2709 116),(R (R Z7136 u28 28) u92 92),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,Z5360,Z1053,Z1053⟩,⟨(R u7 Z1984 7),Z6252,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R (R Z7736 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4624 u45 45) u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,Z5496,Z1212,Z1212⟩,⟨Z2238,(R (R Z6552 u28 28) u92 92),Z2238,Z2238⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4829,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5699,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u57 Z2518 57),Z6859,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3527⟩,⟨⟨(R u1 Z819 1),(R Z5239 u45 45),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1771,Z5980,Z1771,Z1771⟩,⟨Z2766,(R (R Z7256 u28 28) u92 92),Z2766,Z2766⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z5283,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1843 u52 52),Z6040,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2831,Z7513,Z2831,Z2831⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4301,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,Z5404,Z1116,Z1116⟩,⟨(R (R Z2054 u38 38) u48 48),Z6386,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z3020 57),(R (R Z7760 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4685,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5622,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2285,(R Z6636 u99 99),Z2285,Z2285⟩,Z3341⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4874,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5809,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2598 116),Z6974,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5305,Z917,Z917⟩,⟨(R Z1897 u45 45),Z6120,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2874,(R (R Z7594 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z304 7),(R Z4442 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z5440,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6456 u28 28) u92 92),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3071,(R Z7799 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R Z490 u106 106),(R Z4776 u45 45),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,Z5641,Z1339,Z1339⟩,⟨(R u63 Z2418 63),(R (R Z6721 u28 28) u92 92),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3388⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4895,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1652 80),(R Z5833 u45 45),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7019 u99 99),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5345 u48 48),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1960 102),(R (R Z6196 u28 28) u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u116 Z2921 116),Z7656,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4494,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,(R (R Z5481 u45 45) u48 48),Z1191,Z1191⟩,⟨Z2196,Z6516,Z2196,Z2196⟩,(R u126 Z3204 126)⟩,⟨⟨Z541,Z4796,Z541,Z541⟩,⟨(R Z1390 u92 92),(R Z5683 u45 45),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2488,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2488,Z2488⟩,Z3489⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5209,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u42 Z1714 42),Z5858,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u116 Z2713 116),Z7179,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5385,Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z6264,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4636 u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z5501,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,(R (R Z6560 u28 28) u92 92),Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u80 Z577 80),Z4833,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1553,Z5705,Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6865 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩,⟨⟨(R u65 Z843 65),Z5243,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5990 u28 28) u92 92),Z1788,Z1788⟩,⟨Z2771,Z7271,Z2771,Z2771⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R Z5288 u45 45),Z899,Z899⟩,⟨(R u116 Z1858 116),Z6060,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u63 Z2836 63),(R (R Z7525 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4308,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,Z5409,Z1126,Z1126⟩,⟨(R u102 Z2059 102),Z6408,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7767 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z443,Z4702,Z443,Z443⟩,⟨(R Z1282 u93 93),(R Z5627 u45 45),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2290 u106 106),(R Z6652 u99 99),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3357⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4880 u45 45),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1606,(R (R Z5818 u45 45) u48 48),Z1606,Z1606⟩,⟨Z2632,Z6988,Z2632,Z2632⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3895,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z5314,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1902 102),(R (R Z6132 u28 28) u92 92),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2878,Z7623,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z314 7),Z4453,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5448,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z6472,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7809,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z499,Z4780,Z499,Z499⟩,⟨Z1358,Z5647,Z1358,Z1358⟩,⟨Z2429,(R (R Z6754 u28 28) u92 92),Z2429,Z2429⟩,Z3424⟩,⟨⟨(R u71 Z742 71),Z4901,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5840 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2700 116),(R (R Z7118 u28 28) u92 92),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5349,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u102 Z1969 102),Z6212,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2928,(R (R (R Z7690 u28 28) u92 92) u99 99),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),(R Z5486 u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2210,(R (R Z6534 u28 28) u92 92),Z2210,Z2210⟩,(R u63 Z3231 63)⟩,⟨⟨Z546,Z4804,Z546,Z546⟩,⟨(R u29 Z1461 29),(R Z5689 u48 48),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u80 Z2498 80),(R (R Z6845 u28 28) u92 92),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3501⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5215 u48 48),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u42 Z1732 42),Z5866,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7228 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3752⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4267,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R (R Z5390 u45 45) u48 48),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6280,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4650 u48 48),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1224,Z5589,Z1224,Z1224⟩,⟨Z2250,(R Z6576 u99 99),Z2250,Z2250⟩,Z3321⟩,⟨⟨(R u80 Z585 80),Z4840,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u63 Z1560 63),(R Z5793 u45 45),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2544 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3563⟩,⟨⟨(R u65 Z854 65),(R Z5250 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z5998,Z1819,Z1819⟩,⟨(R u126 Z2807 126),(R (R Z7322 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z5293 u48 48),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1862,(R Z6074 u99 99),Z1862,Z1862⟩,⟨Z2848,(R (R Z7568 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R Z270 u38 38),Z4357,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1132 7),Z5415,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2069 102),(R Z6424 u99 99),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z3034 57),(R Z7777 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4722,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5632 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2294 u106 106),Z6672,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3375⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4885 u48 48),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5823 u45 45),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2638 u52 52),(R (R Z6996 u28 28) u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3983,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R Z5320 u48 48),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,Z6152,Z1911,Z1911⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7643 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4462,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6492,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7824 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z515,Z4786,Z515,Z515⟩,⟨(R Z1364 u28 28),Z5674,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2448 u127 127),(R (R Z6769 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3430⟩,⟨⟨(R u71 Z749 71),Z5199,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),(R Z5845 u48 48),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2704 116),(R (R Z7131 u28 28) u92 92),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3691⟩⟩,⟨⟨⟨Z87,Z4191,Z87,Z87⟩,⟨(R u29 Z1032 29),(R Z5356 u48 48),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6232,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2945 57),(R (R Z7696 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4602,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),(R Z5491 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2222,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2222,Z2222⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z561,Z4809,Z561,Z561⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5694,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2507,Z6851,Z2507,Z2507⟩,Z3517⟩,⟨⟨(R u80 Z809 80),Z5219,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u102 Z1750 102),Z5964,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2746,(R (R (R Z7250 u28 28) u92 92) u99 99),Z2746,Z2746⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4286 u48 48),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1088,(R Z5394 u45 45),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6356,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4656 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,Z5593,Z1232,Z1232⟩,⟨(R u42 Z2257 42),Z6598,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3325⟩,⟨⟨Z599,Z4845,Z599,Z599⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5799 u48 48),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u121 Z2551 121),Z6928,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3570⟩,⟨⟨Z869,Z5254,Z869,Z869⟩,⟨Z1825,Z6008,Z1825,Z1825⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7357 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35107 ok35107)
