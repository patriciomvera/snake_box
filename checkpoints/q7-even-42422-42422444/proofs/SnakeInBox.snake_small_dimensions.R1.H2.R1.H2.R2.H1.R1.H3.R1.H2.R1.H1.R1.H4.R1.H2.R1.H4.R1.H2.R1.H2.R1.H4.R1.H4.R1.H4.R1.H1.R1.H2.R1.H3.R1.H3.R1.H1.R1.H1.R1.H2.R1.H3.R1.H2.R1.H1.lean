import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s39099 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080962876816883736) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 1035951071141085280) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531272257522516036) (lf 1130512368456482842) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007253) (lf 999910174259544138) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 1080956280015552552) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1035953270701211748) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 138001997496390) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 47832447000599) (lf 918828893258481704) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235326147) (lf 8412679184486756958292) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 8191264172823892541452) (lf 123710025179297) (lf 123710025179297)) (lf 3359079)) (node (node (lf 2080595991) (lf 8855464068462118993960) (lf 2080595991) (lf 2080595991)) (node (lf 129206509461699) (lf 1130488177992351752) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642281) (lf 999903581887512612) (lf 66528037642281) (lf 66528037642281)) (lf 954863185621057590))) (node (node (node (lf 873787397950718084) (lf 8043699234030272217112) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 1008906384169500726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232641372183) (lf 134704671227992) (lf 52232641372183) (lf 52232641372183)) (lf 16577781943)) (node (node (lf 1433735) (lf 116560313417812) (lf 1433735) (lf 1433735)) (node (lf 132503030833321) (lf 8412670160794827784246) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510733373595) (lf 138003205652568) (lf 121510733373595) (lf 121510733373595)) (lf 3260711)) (node (node (lf 6715326495144419672198) (lf 1116991674909655080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15369609413) (lf 8634112170965712289876) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 999903580947988502) (lf 15369789603) (lf 15369789603)) (lf 3457393)) (node (node (lf 123705863954585) (lf 126455918198886) (lf 123705863954585) (lf 123705863954585)) (node (lf 121509793849541) (lf 1103500665089097736) (lf 121509793849541) (lf 121509793849541)) (node (lf 1126029114627145898) (lf 999890383721447462) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 1117015861950873696))) (node (node (node (lf 13221798021) (lf 8634040080386325397528) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 981896881033134156) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 118211661586583) (lf 137999850012710) (lf 118211661586583) (lf 118211661586583)) (lf 2105595)) (node (node (lf 792721505079361672) (lf 1080963976596946998) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 135252682399910) (lf 9150639002936354357302) (lf 135252682399910) (lf 135252682399910)) (node (lf 15101304989) (lf 87970057879560) (lf 15101304989) (lf 15101304989)) (lf 3457357)) (node (node (lf 10805780617) (lf 8265060171711282511912) (lf 10805780617) (lf 10805780617)) (node (lf 13893165251) (lf 8634112172065223917654) (lf 13893165251) (lf 13893165251)) (node (lf 1099004218327990436) (lf 972868789715271718) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441023)) (node (node (lf 11476967587) (lf 126456320852070) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 138000521592844) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913796782) (lf 118759067811928) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 7822176175558769311768))) (node (node (node (lf 10268778629) (lf 8855464059666025971736) (lf 10268778629) (lf 10268778629)) (node (lf 837765199746654370) (lf 1026938374865059926) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 66526426882073) (lf 138003206242392) (lf 66526426882073) (lf 66526426882073)) (lf 3219847)) (node (node (lf 12147990681) (lf 1117010365802020950) (lf 12147990681) (lf 12147990681)) (node (lf 1126004372998013082) (lf 9150539935839179931724) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025162911) (lf 882780299124572168) (lf 123710025162911) (lf 123710025162911)) (lf 3440987)) (node (node (lf 120409073901723) (lf 8634040089182418419752) (lf 120409073901723) (lf 120409073901723)) (node (lf 118760544960648) (lf 9150612004428334268512) (lf 118760544960648) (lf 118760544960648)) (node (lf 135805189808295) (lf 108862389223494) (lf 135805189808295) (lf 135805189808295)) (lf 1008898684568207400)) (node (node (lf 125905692598437) (lf 1035944474071318612) (lf 125905692598437) (lf 125905692598437)) (node (lf 12396716473473078771728) (lf 137999447932950) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974947) (lf 118760007204944) (lf 974947) (lf 974947)) (lf 1008900884732313624)))) (node (node (node (node (lf 548883) (lf 7896026202248525037592) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 1053967668673855588) (lf 100616656707747) (lf 100616656707747)) (node (lf 186922882998340) (lf 137999044902938) (lf 186922882998340) (lf 186922882998340)) (node (lf 8121147495) (lf 999917870841004112) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 12483657884) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 1053968768722354278) (lf 12819243183) (lf 12819243183)) (node (lf 15101272217) (lf 1130534361642156102) (lf 15101272217) (lf 15101272217)) (lf 3162391)) (node (node (lf 84023517546408279848181766) (lf 1116987276863143976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161633475) (lf 9150548947436481200212) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764448) (lf 96767761891350) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178857)) (node (node (lf 10805829783) (lf 9150620980841263448104) (lf 10805829783) (lf 10805829783)) (node (lf 1053955576194228418) (lf 1103473177297993736) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076604459) (lf 972874287676063782) (lf 61030076604459) (lf 61030076604459)) (lf 1008918475777507404))) (node (node (node (lf 2483134469) (lf 9150503878454858579992) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 1080963978207559734) (lf 57727112241189) (lf 57727112241189)) (node (lf 103367511432038939215052822) (lf 16845635688) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121147497)) (node (node (lf 1695919) (lf 125356406440036) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328744) (lf 8043744286519220420662) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 120410684874907) (lf 134706147213416) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 7896026205551422750854) (lf 8043600163634562908200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369543813) (lf 9150666041026793046100) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 882787995705966614) (lf 15772442819) (lf 15772442819)) (lf 3375481)) (node (node (lf 123705863905425) (lf 102266796605494) (lf 123705863905425) (lf 123705863905425)) (node (lf 990904631520952460) (lf 134699302060040) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211051) (lf 118760007925848) (lf 7584211051) (lf 7584211051)) (lf 954848893110747160))) (node (node (node (lf 581639) (lf 8412697165899917639704) (lf 581639) (lf 581639)) (node (lf 96768366002312) (lf 1080976072835465292) (lf 96768366002312) (lf 96768366002312)) (node (lf 9076798002144061571270) (lf 1130512369530224682) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007261)) (node (node (lf 1269907) (lf 125356809093220) (lf 1269907) (lf 1269907)) (node (lf 450601) (lf 963886880972783700) (lf 450601) (lf 450601)) (node (lf 8265136760400524181660) (lf 738665112659066888) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342673)) (node (node (lf 972865490711134344) (lf 7896161319033439420456) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15503843527) (lf 9150666042126304673878) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 111062486876234) (lf 61029942616103) (lf 61029942616103)) (lf 94568201642008)) (node (node (lf 15235113123) (lf 954875282731991116) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 1103490769752735756) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 130853695766632) (lf 1974385) (lf 1974385)) (lf 8412471985918548705304))) (node (node (node (lf 11342585993) (lf 9150620972045170425880) (lf 11342585993) (lf 11342585993)) (node (lf 1053944579064422562) (lf 1117010367412633686) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526963769369) (lf 134706147754094) (lf 66526963769369) (lf 66526963769369)) (lf 3514795)) (node (node (lf 14295670937) (lf 1035951070067343456) (lf 14295670937) (lf 14295670937)) (node (lf 105015844192430) (lf 8634058123372137234508) (lf 105015844192430) (lf 105015844192430)) (node (lf 1008928926708973726) (lf 8191327221019652587528) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3318163)) (node (node (lf 981886983952629915) (lf 8412697174696010661928) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 50032947060803) (lf 9150639026026098540640) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108012517094375590) (lf 10738270288) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 123156846141536)) (node (node (lf 99517413499013) (lf 981902378054402134) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107619411) (lf 1130512368188047382) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 118760007336024) (lf 2056437) (lf 2056437)) (lf 1080958478770372632)))) (node (node (node (node (lf 1335429) (lf 8486322012608304431128) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 1117019162968784998) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832836821) (lf 138000119103530) (lf 14832836821) (lf 14832836821)) (node (lf 974903) (lf 1071975465952804952) (lf 974903) (lf 974903))) (node (node (lf 918820095555379332) (lf 125355869569124) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452267) (lf 1117021362528911466) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 134703731245130) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 118207768879251) (lf 954862088324022312) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042086981) (lf 8412724220483030745172) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430691488) (lf 999887088273571862) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3391851)) (node (node (lf 12819095707) (lf 100067639132214) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 134701986676744) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 104464745365542) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981902375571374166))) (node (node (node (lf 1122437) (lf 8486457120597125791768) (lf 1122437) (lf 1122437)) (node (lf 2751766537) (lf 123157786034272) (lf 2751766537) (lf 2751766537)) (node (lf 122610110881991) (lf 138001461313572) (lf 122610110881991) (lf 122610110881991)) (lf 1153058410315284696)) (node (node (lf 5435957261) (lf 136351522717816) (lf 5435957261) (lf 5435957261)) (node (lf 16376045732) (lf 8634058111277509328950) (lf 16376045732) (lf 16376045732)) (node (lf 9224362949183415074970) (lf 630578719991365640) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227975)) (node (node (lf 5972893719) (lf 8855256902879259574312) (lf 5972893719) (lf 5972893719)) (node (lf 125908377182341) (lf 8855419057754612645974) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 8781623039076013375510) (lf 57731139018789) (lf 57731139018789)) (lf 3473785)) (node (node (lf 1008894837821505680) (lf 981884785868357686) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120960037978252) (lf 1103466580496564236) (lf 120960037978252) (lf 120960037978252)) (node (lf 132507192090855) (lf 909835988191756358) (lf 132507192090855) (lf 132507192090855)) (lf 1035913686403563544))) (node (node (node (lf 1630343) (lf 9150566928849641881624) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 1008922876843917396) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798002144061472918) (lf 16845881520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25636552798)) (node (node (lf 14161240211) (lf 963882480913006668) (lf 14161240211) (lf 14161240211)) (node (lf 8120623129) (lf 1053962172055240794) (lf 8120623129) (lf 8120623129)) (node (lf 6510338135) (lf 8781397851398063046664) (lf 6510338135) (lf 6510338135)) (lf 3473749)) (node (node (lf 10404368998033136959498) (lf 8486457129393218813992) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8486466157489704943750) (lf 9150593986731289870426) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 130853696176238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 981868290710913048)) (node (node (lf 95119098552483) (lf 1035940076024807500) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040714439) (lf 137998105182220) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713616) (lf 1071964476205285444) (lf 202317723713616) (lf 202317723713616)) (lf 9150341748868272947224))) (node (node (node (lf 221195) (lf 94569275555880) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 1053962171652587610) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441764505) (lf 138002266832970) (lf 119311441764505) (lf 119311441764505)) (lf 3227913)) (node (node (lf 14295670917) (lf 1117018062383415396) (lf 14295670917) (lf 14295670917)) (node (lf 860289795624386718) (lf 8855464088253328293964) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 675616915288408076) (lf 1843297) (lf 1843297)) (lf 3473761)) (node (node (lf 88521223397517) (lf 9150566937645734903848) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291233317385788735498) (lf 9150639028225121796196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 122056528953438) (lf 66527500755045) (lf 66527500755045)) (lf 117659824873558)) (node (node (lf 6641602578041397330052) (lf 1080981569856733270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916691) (lf 1130534358420930582) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 130854635290728) (lf 2023651) (lf 2023651)) (lf 918833290231250968)))) (node (node (node (node (lf 1597575) (lf 954865385785163800) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 918834391621926966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1761367) (lf 138001998151750) (lf 1761367) (lf 1761367)) (lf 16712130791)) (node (node (lf 1302673) (lf 136350985846904) (lf 1302673) (lf 1302673)) (node (lf 97318524526761) (lf 9150503894947532996662) (lf 97318524526761) (lf 97318524526761)) (node (lf 1558297154224209946) (lf 134705073340496) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195173)) (node (node (lf 100615985488019) (lf 1026919682362081320) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111747289283) (lf 8486529211176512684116) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 972874286602321942) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 14966841503) (lf 117659825176662) (lf 14966841503) (lf 14966841503)) (node (lf 44535388872717) (lf 1103490769484300296) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 7969885243834116915238) (lf 129207851638955) (lf 129207851638955)) (lf 1117012563415990362))) (node (node (node (lf 11074117765) (lf 8043744270026546003992) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 131953879056496) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311441649815) (lf 138000521805862) (lf 119311441649815) (lf 119311441649815)) (lf 140754200461528)) (node (node (lf 11879456909) (lf 1008906382558887990) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 8486529194683838267446) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 675614717875765256) (lf 14832853197) (lf 14832853197)) (lf 3195211)) (node (node (lf 14563877015) (lf 1026922980896964648) (lf 14563877015) (lf 14563877015)) (node (lf 12027736546106338197510) (lf 8855446079352376918102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603338648727093284) (lf 104463940255770) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3416479)) (node (node (lf 2617548835) (lf 112162669690956) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 1130493675819008012) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 118759067680848) (lf 132507192058031) (lf 132507192058031)) (lf 810740302104297496))) (node (node (node (lf 9740061023700435124228) (lf 8855446045267516456984) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 1080980470881976404) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426882133) (lf 134703731834954) (lf 66526426882133) (lf 66526426882133)) (lf 17248952545)) (node (node (lf 12147990675) (lf 1026937273742819412) (lf 12147990675) (lf 12147990675)) (node (lf 8120508441) (lf 1053968769125007462) (lf 8120508441) (lf 8120508441)) (node (lf 123710025195735) (lf 1071953477465128968) (lf 123710025195735) (lf 123710025195735)) (lf 3424599)) (node (node (lf 120407060603027) (lf 8043744278822639026216) (lf 120407060603027) (lf 120407060603027)) (node (lf 14564237449) (lf 9150621008329054142554) (lf 14564237449) (lf 14564237449)) (node (lf 127008828350631) (lf 122058542678110) (lf 127008828350631) (lf 127008828350631)) (lf 100066028216374)) (node (node (lf 125905692565667) (lf 963886880033259604) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396716473473078771788) (lf 134699570495500) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 140753663541424) (lf 108864402686022) (lf 140753663541424) (lf 140753663541424)) (lf 918828892184739864))) (node (node (node (lf 1206973497100812292) (lf 981877088213221416) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 95119165653132) (lf 1035951071677956192) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711885015) (lf 16845881448) (lf 16711885015) (lf 16711885015)) (lf 3195149)) (node (node (lf 954862087250788484) (lf 1117024659453182064) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 5033746499) (lf 9150621000632472748108) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818512) (lf 909831587729326092) (lf 193520556818512) (lf 193520556818512)) (lf 3391845)) (node (node (lf 14832378013) (lf 8855446054063609479208) (lf 14832378013) (lf 14832378013)) (node (lf 120410282221763) (lf 9150666053121420951658) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500754985) (lf 747687705076613156) (lf 66527500754985) (lf 66527500754985)) (lf 126455917895782)) (node (node (lf 8412526040113556504708) (lf 1053962171115716698) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698569923) (lf 1130496975293464602) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 8191264204709729747014) (lf 1859795) (lf 1859795)) (lf 1008905282778824728))))) (node (node (node (node (node (lf 286725) (lf 1116991673835913240) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1053965469650600032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 186922882998354) (lf 1130514567479771162) (lf 186922882998354) (lf 186922882998354)) (node (lf 2007221) (lf 8191327257303536304202) (lf 2007221) (lf 2007221))) (node (node (lf 112710479126669) (lf 1116985077034582056) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 1053967669210726500) (lf 7449468967) (lf 7449468967)) (node (lf 14564368537) (lf 1103503967784779846) (lf 14564368537) (lf 14564368537)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 981879288041783336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 8486466160781729382484) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 8191327223218675843084) (lf 123709890961569) (lf 123709890961569)) (lf 3408231)) (node (node (lf 6375596059) (lf 9150611973642008690728) (lf 6375596059) (lf 6375596059)) (node (lf 129207314800843) (lf 134700912934920) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282160193960349040680) (lf 1071961175925571620) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 963870384875814966))) (node (node (node (lf 872488965) (lf 8265060162915189489688) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 1026920782679015478) (lf 1384489) (lf 1384489)) (node (lf 103367511432038939215151174) (lf 134705073881182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577650871)) (node (node (lf 1695879) (lf 117659825045590) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 8486457137089800208438) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 134705073422430) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 7895918115861830975622) (lf 7527091329569755938856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13758931077) (lf 8855473099850629562452) (lf 13758931077) (lf 13758931077)) (node (lf 15772475619) (lf 104463671820310) (lf 15772475619) (lf 15772475619)) (lf 3482023)) (node (node (lf 88521223381137) (lf 128654941454442) (lf 88521223381137) (lf 88521223381137)) (node (lf 112713566560397) (lf 1130522262853320712) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444022773874507946) (lf 8781650069469870669862) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 756690509506084888))) (node (node (node (lf 73735) (lf 8855401009271242670104) (lf 73735) (lf 73735)) (node (lf 96768366002340) (lf 1008918478797406284) (lf 96768366002340) (lf 96768366002340)) (node (lf 135804653068487) (lf 134701315325990) (lf 135804653068487) (lf 135804653068487)) (lf 2056413)) (node (node (lf 1204243) (lf 1116992773615976502) (lf 1204243) (lf 1204243)) (node (lf 135252682399894) (lf 9150666024534118629430) (lf 135252682399894) (lf 135252682399894)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (lf 3490125)) (node (node (lf 14563942553) (lf 8412634124301227360296) (lf 14563942553) (lf 14563942553)) (node (lf 14430036163) (lf 8855473100950141190230) (lf 14430036163) (lf 14430036163)) (node (lf 134155788124324) (lf 12752126112) (lf 134155788124324) (lf 134155788124324)) (lf 3473791)) (node (node (lf 15235063971) (lf 128655344107626) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 134702926233612) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913600174) (lf 1071975470382039128) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 7895963151853741735960))) (node (node (node (lf 11342520453) (lf 9150611964845915668504) (lf 11342520453) (lf 11342520453)) (node (lf 1053937981860438178) (lf 1035945574119817302) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 66526963769429) (lf 138003608895582) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 14295474329) (lf 1008926173768187994) (lf 14295474329) (lf 14295474329)) (node (lf 137451504222362) (lf 8043744298613848326220) (lf 137451504222362) (lf 137451504222362)) (node (lf 122610245099727) (lf 8191246156226359771144) (lf 122610245099727) (lf 122610245099727)) (lf 3473755)) (node (node (lf 120409073868947) (lf 8855401018067335692328) (lf 120409073868947) (lf 120409073868947)) (node (lf 14497136776) (lf 8634112177562782056544) (lf 14497136776) (lf 14497136776)) (node (lf 1108016365720846534) (lf 108862389420102) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116985075625295912)) (node (node (lf 99517145063557) (lf 1053958872580833364) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728595) (lf 138000521674774) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 122058542137424) (lf 974931) (lf 974931)) (lf 1026915283241828376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043600154838469885976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 1080989266438127716) (lf 127004935774371) (lf 127004935774371)) (node (lf 119311307530437) (lf 1130534358689366042) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 122052770775120) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835717) (lf 112161730035788) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 1080990366486626406) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930329) (lf 138002265931850) (lf 136904298930329) (lf 136904298930329)) (lf 3211543)) (node (node (lf 84023517546408279781031942) (lf 819754099502661672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 8265123246295321624660) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191840) (lf 104464343285782) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309929)) (node (node (lf 12819112095) (lf 8855491090059883266088) (lf 12819112095) (lf 12819112095)) (node (lf 1053962173398221003) (lf 1130494775062216712) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1630363545429098570) (lf 96768164167718) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 963886877550231636))) (node (node (node (lf 4630618117) (lf 7896161310237346398232) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 1116992775226589238) (lf 2751782921) (lf 2751782921)) (node (lf 122610110882003) (lf 138004682506350) (lf 122610110882003) (lf 122610110882003)) (lf 8121032793)) (node (node (lf 927837191354318982) (lf 126455918067814) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1080961229026328720) (lf 8634040096878999814198) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956933029675210) (lf 138004682096744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3350935)) (node (node (lf 1253401) (lf 8264961092519480180776) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 8412697199984778100822) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 909809593470238742) (lf 15772442787) (lf 15772442787)) (lf 3408249)) (node (node (lf 725166411895472272) (lf 918834391085056054) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 112713499443340) (lf 137997836943368) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211047) (lf 122058542809182) (lf 7584211047) (lf 7584211047)) (lf 963856092365504536))) (node (node (node (lf 1122439) (lf 8486484142194890063896) (lf 1122439) (lf 1122439)) (node (lf 96768365985928) (lf 1117004869854494796) (lf 96768365985928) (lf 96768365985928)) (node (lf 8191327264458147414166) (lf 138000118448170) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140754267570396)) (node (node (lf 1728659) (lf 126456320720998) (lf 1728659) (lf 1728659)) (node (lf 450585) (lf 1035944475010842708) (lf 450585) (lf 450585)) (node (lf 1826911) (lf 792724803009429512) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 1269787) (lf 8043735271623384268840) (lf 1269787) (lf 1269787)) (node (lf 15503909063) (lf 8412724223781565628506) (lf 15503909063) (lf 15503909063)) (node (lf 57731273252903) (lf 11812470864) (lf 57731273252903) (lf 57731273252903)) (lf 98966248153112)) (node (node (lf 1017906985415508131) (lf 963882481986748492) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14966972619) (lf 1130512367516958732) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 909834889619652676) (lf 62129856913489) (lf 62129856913489)) (lf 8486258962213521129496))) (node (node (node (lf 11342651529) (lf 8855491081263790243864) (lf 11342651529) (lf 11342651529)) (node (lf 97318390292645) (lf 1008926175378800730) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709622509781) (lf 138004682637422) (lf 123709622509781) (lf 123709622509781)) (lf 3383707)) (node (node (lf 12147990661) (lf 1117015863360159840) (lf 12147990661) (lf 12147990661)) (node (lf 105015844192414) (lf 9150566957436944203852) (lf 105015844192414) (lf 105015844192414)) (node (lf 1008928926708908190) (lf 972852293282758664) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375457)) (node (node (lf 981886983818403986) (lf 8486484150990983086120) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 58829979623499) (lf 9150666047623862812768) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720617126) (lf 999917875270238296) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 136350985674872)) (node (node (lf 125906229502117) (lf 1008923975818674262) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430150867) (lf 1130514567211335702) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 1071975471321563224) (lf 2007267) (lf 2007267)) (lf 1116987275789402136)))) (node (node (node (node (lf 1597573) (lf 8633895965198249279512) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 1080992564973011050) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564368581) (lf 16845766816) (lf 14564368581) (lf 14564368581)) (node (lf 7986798679) (lf 1071978764487688286) (lf 7986798679) (lf 7986798679))) (node (node (lf 918828891648401540) (lf 126455381196902) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 1117024661063794800) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1130534361910591562) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 100615985504407) (lf 963869287578779688) (lf 100615985504407) (lf 100615985504407)) (node (lf 13758931139) (lf 8486511196778003169364) (lf 13758931139) (lf 13758931139)) (node (lf 1859683) (lf 87970997403670) (lf 1859683) (lf 1859683)) (lf 3441003)) (node (node (lf 14966579355) (lf 12483723436) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 138000521560072) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 972881984257458214) (lf 131407411962059) (lf 131407411962059)) (lf 1008923973335646294))) (node (node (node (lf 11074084997) (lf 8634031073187070640152) (lf 11074084997) (lf 11074084997)) (node (lf 7046766629) (lf 125356809289828) (lf 7046766629) (lf 7046766629)) (node (lf 135804653084887) (lf 1103490771363348516) (lf 135804653084887) (lf 135804653084887)) (lf 140754200477940)) (node (node (lf 5435957257) (lf 102266796474422) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 720658412878348296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260743)) (node (node (lf 5972893705) (lf 9150404808059149271080) (lf 5972893705) (lf 5972893705)) (node (lf 8412670172895966150788) (lf 9150566962934502342742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339076) (lf 96767761924122) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506553)) (node (node (lf 1008894837821472912) (lf 1008906383632629814) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1695823) (lf 134700912967692) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 108863462965318) (lf 132507192090831) (lf 132507192090831)) (lf 1080949682677350424))) (node (node (node (lf 1122313) (lf 8412724187497681911832) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 1026937275353432148) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798001593970114710) (lf 138001864065092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 25636487262)) (node (node (lf 10537345171) (lf 1008918477186793548) (lf 10537345171) (lf 10537345171)) (node (lf 335897) (lf 1026943872825852000) (lf 335897) (lf 335897)) (node (lf 53332690001951) (lf 972874285662797832) (lf 53332690001951) (lf 53332690001951)) (lf 3490133)) (node (node (lf 102815008792731) (lf 8634031081983163662376) (lf 102815008792731) (lf 102815008792731)) (node (lf 14564253893) (lf 9150612001129799385178) (lf 14564253893) (lf 14564253893)) (node (lf 108203214782563297027211302) (lf 107764891516996) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1008889888475185176)) (node (node (lf 99517145063587) (lf 1053954474534322252) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040845519) (lf 1103500665357533196) (lf 16040845519) (lf 16040845519)) (node (lf 202317723664464) (lf 108864402489414) (lf 202317723664464) (lf 202317723664464)) (lf 98967590469656))) (node (node (node (lf 352267) (lf 98967322066984) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 1080983769416859738) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101272279) (lf 16845881424) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 810733705035399300) (lf 1080990364876013670) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1597507) (lf 9150611993433217990732) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 7305604284502109274124) (lf 53332690018385) (lf 53332690018385)) (lf 3490145)) (node (node (lf 10537361549) (lf 8412724196293774934056) (lf 10537361549) (lf 10537361549)) (node (lf 113813212455107) (lf 9150666049822886068324) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498665) (lf 1071978767843180638) (lf 57731273498665) (lf 57731273498665)) (lf 119858848129114)) (node (node (lf 8412526040113757855906) (lf 1117010366875762774) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698602707) (lf 134700913082394) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8781560013969997512772) (lf 2023635) (lf 2023635)) (lf 954862087250280472)))) (node (node (node (node (lf 1335443) (lf 963872585039921176) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 954863188640956470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232775721031) (lf 138002266587210) (lf 52232775721031) (lf 52232775721031)) (lf 16712130775)) (node (node (lf 1433745) (lf 100067639001142) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 7896161326730020814902) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558295504352788506) (lf 138003608223824) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 118208171532435) (lf 1035926881616838696) (lf 118208171532435) (lf 118208171532435)) (node (lf 125907840311491) (lf 8634103163766457532500) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 891817189890899990) (lf 15504023779) (lf 15504023779)) (lf 3375473)) (node (node (lf 8191210140627843104918) (lf 119858848432218) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495239061920104516) (lf 1130512367248523272) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1126030764498763978) (lf 8191246172719034187814) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1026943869403299936))) (node (node (node (lf 13221601413) (lf 8265105198911463276568) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 136351925567608) (lf 92919941079177) (lf 92919941079177)) (node (lf 135804250415255) (lf 138001461329958) (lf 135804250415255) (lf 135804250415255)) (lf 2056427)) (node (node (lf 10805715081) (lf 1026920781068402742) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 9150611981338590085174) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 104464343171080) (lf 14832853149) (lf 14832853149)) (lf 3244363)) (node (node (lf 88520954929289) (lf 1053944578661236776) (lf 88520954929289) (lf 88520954929289)) (node (lf 12027736550504384708614) (lf 9150593984532266614870) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 125909316706469) (lf 1071961175254482970) (lf 125909316706469) (lf 125909316706469)) (lf 3359103)) (node (node (lf 2885984291) (lf 116560716202068) (lf 2885984291) (lf 2885984291)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 122057602613328) (lf 131407411994831) (lf 131407411994831)) (lf 6715371531134182948888))) (node (node (node (lf 9740061028098481635332) (lf 9150593950447406153752) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816082649251) (lf 1117009267901005908) (lf 102816082649251) (lf 102816082649251)) (node (lf 48934106603545) (lf 138002266718282) (lf 48934106603545) (lf 48934106603545)) (lf 141303889133792)) (node (node (lf 14295474323) (lf 1053958871507091540) (lf 14295474323) (lf 14295474323)) (node (lf 105015911211163) (lf 1080990366889279590) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 104462732296200) (lf 123710025195727) (lf 123710025195727)) (lf 3490135)) (node (node (lf 120409073885339) (lf 8265105207707556298792) (lf 120409073885339) (lf 120409073885339)) (node (lf 14497136836) (lf 8855491117547673960538) (lf 14497136836) (lf 14497136836)) (node (lf 135805726941383) (lf 12751994984) (lf 135805726941383) (lf 135805726941383)) (lf 116558702633044)) (node (node (lf 125906229436579) (lf 981901278542774356) (lf 125906229436579) (lf 125906229436579)) (node (lf 12396644407632502292496) (lf 1103512759985618956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175186096) (lf 1071965575716913222) (lf 16175186096) (lf 16175186096)) (lf 954857689203769368))) (node (node (node (lf 9887797105876965343236) (lf 1008898685977493544) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96768634421388) (lf 1053965470187470944) (lf 96768634421388) (lf 96768634421388)) (node (lf 14564384921) (lf 134706147868782) (lf 14564384921) (lf 14564384921)) (lf 3244301)) (node (node (lf 954862087519223940) (lf 98967590600744) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 13356277955) (lf 9150666036628746534988) (lf 13356277955) (lf 13356277955)) (node (lf 193520556769360) (lf 972881982512627724) (lf 193520556769360) (lf 193520556769360)) (lf 3424613)) (node (node (lf 14832345229) (lf 9150593959243499175976) (lf 14832345229) (lf 14832345229)) (node (lf 129206375243971) (lf 1103458883646619656) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642341) (lf 96768029949988) (lf 66528037642341) (lf 66528037642341)) (lf 128654941151338)) (node (node (lf 8412526040113757855876) (lf 1080983768879988826) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698569875) (lf 138000521707546) (lf 14698569875) (lf 14698569875)) (node (lf 1126035163149254866) (lf 8191327255104513048646) (lf 1126035163149254866) (lf 1126035163149254866)) (lf 1026919681288339480))))) (node (node (node (node (node (lf 548869) (lf 7527091320773662916632) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 1080987067414872160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1531272257522516036) (lf 1130522264061280282) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023543) (lf 8781623067663315697738) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 12081004700) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 1080989266974998628) (lf 11879702699) (lf 11879702699)) (node (lf 136903762026649) (lf 1130525565549002822) (lf 136903762026649) (lf 136903762026649)) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 1008900885806055464) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 8634040113371674230868) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441441) (lf 972854492306014220) (lf 141302345441441) (lf 141302345441441)) (lf 3424615)) (node (node (lf 6375596055) (lf 8634112146776456478760) (lf 6375596055) (lf 6375596055)) (node (lf 129207314768067) (lf 137999447818248) (lf 129207314768067) (lf 129207314768067)) (node (lf 13282196226605860044840) (lf 8781623046772594769956) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 1008906381149601846))) (node (node (node (lf 2483101701) (lf 8486421091800106762264) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 1035927981933772854) (lf 2751782949) (lf 2751782949)) (node (lf 103367511432038939215151126) (lf 138003608764510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1117028512710705334)) (node (node (lf 1433759) (lf 119858848301146) (lf 1433759) (lf 1433759)) (node (lf 132503030800529) (lf 8855392018564662329398) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610245066907) (lf 1103512765488545886) (lf 122610245066907) (lf 122610245066907)) (lf 3326247)) (node (node (lf 7896026202252887867526) (lf 7822239234749645635624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15369674949) (lf 9150621005030519259220) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 1071961174986047510) (lf 15504007363) (lf 15504007363)) (lf 3506545)) (node (node (lf 123705863938201) (lf 131953476337776) (lf 123705863938201) (lf 123705863938201)) (node (lf 121509793849485) (lf 1103503963624030216) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 972881984525893674) (lf 1957999) (lf 1957999)) (lf 94568470216728))) (node (node (node (lf 188423) (lf 9150548914451132366872) (lf 188423) (lf 188423)) (node (lf 792726454291169416) (lf 1035940076561678412) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 122609976533143) (lf 138000521838634) (lf 122609976533143) (lf 122609976533143)) (lf 2105589)) (node (node (lf 1812127763) (lf 116560716070996) (lf 1812127763) (lf 1812127763)) (node (lf 135252212498582) (lf 1035940076964331596) (lf 135252212498582) (lf 135252212498582)) (node (lf 14832803997) (lf 792723703497785352) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 14563877001) (lf 8633995053186144632872) (lf 14563877001) (lf 14563877001)) (node (lf 15503777987) (lf 9150621006130030886998) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 107763951992900) (lf 1892455) (lf 1892455)) (lf 3506559)) (node (node (lf 11476983971) (lf 131953878990960) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 138001461116940) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317645164718) (lf 122057602695262) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 8043537104443686584344))) (node (node (node (lf 92919001391241) (lf 8634112137980363456536) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053944579064430763) (lf 1053959972629332054) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 53332287332377) (lf 16443113576) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 12147957893) (lf 1117012564825276506) (lf 12147957893) (lf 12147957893)) (node (lf 105015911309487) (lf 9150548943038434689100) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099679) (lf 8781541966586139164680) (lf 122610245099679) (lf 122610245099679)) (lf 3490139)) (node (node (lf 837756402579759250) (lf 9150548923247225389096) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14497120392) (lf 8855473106447699329120) (lf 14497120392) (lf 14497120392)) (node (lf 1108016365720846502) (lf 1071967772726902858) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 12081004679)) (node (node (lf 125906229469349) (lf 1080980470345105492) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839167571) (lf 138001461198870) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 12751536208) (lf 811091) (lf 811091)) (lf 1035922482496585752)))) (node (node (node (node (lf 1106053) (lf 8264961083723387158552) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 1117018063457157220) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564368595) (lf 134701181567012) (lf 14564368595) (lf 14564368595)) (node (lf 974951) (lf 999917871512141912) (lf 974951) (lf 974951))) (node (node (lf 112711552966797) (lf 116559776546900) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 1117019163505655910) (lf 11745452199) (lf 11745452199)) (node (lf 16711884953) (lf 1103503968053215306) (lf 16711884953) (lf 16711884953)) (lf 3227927)) (node (node (lf 87421443301523) (lf 102266662354984) (lf 87421443301523) (lf 87421443301523)) (node (lf 8338874188302428700867) (lf 8486484175180238897236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564941984) (lf 891800697216483350) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342697)) (node (node (lf 14966595743) (lf 9150638995239772962856) (lf 14966595743) (lf 14966595743)) (node (lf 1053962173263995074) (lf 1103475376321282056) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1630363545429098538) (lf 891817190964641830) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008922873824018516))) (node (node (node (lf 4630814725) (lf 8265096191712208519192) (lf 4630814725) (lf 4630814725)) (node (lf 7046766631) (lf 116560716267604) (lf 7046766631) (lf 7046766631)) (node (lf 119311441748167) (lf 138000521789476) (lf 119311441748167) (lf 119311441748167)) (lf 1693419988264484952)) (node (node (lf 1187857) (lf 128654941323370) (lf 1187857) (lf 1187857)) (node (lf 1080961229026295952) (lf 8855401025763917086774) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9224371956933029675162) (lf 7231754255613330292744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162439)) (node (node (lf 1677910025) (lf 8412535045109425029160) (lf 1677910025) (lf 1677910025)) (node (lf 117111747289221) (lf 8486484176279750525014) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 8191327228716233981974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424633)) (node (node (lf 8264866511433774596240) (lf 954863188104085558) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 120960038027404) (lf 1103464381473275916) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856897071) (lf 130854635831406) (lf 62129856897071) (lf 62129856897071)) (lf 981870490875019288))) (node (node (node (lf 1237127) (lf 8634058094784834912280) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 963886880570130516) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 134701583761450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640652382)) (node (node (lf 10403111059) (lf 136351925371000) (lf 10403111059) (lf 10403111059)) (node (lf 991287) (lf 1008923976758198358) (lf 991287) (lf 991287)) (node (lf 53332690034775) (lf 7305658325498614562824) (lf 53332690034775) (lf 53332690034775)) (lf 3391829)) (node (node (lf 1270031589404983306) (lf 8265096200508301541416) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 127008023044291) (lf 8486511200076538052698) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 118759068270680) (lf 61029808136231) (lf 61029808136231)) (lf 819738704125280280)) (node (node (lf 1351717) (lf 1008918478260535372) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 1103492968776024076) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138960) (lf 999906882167226436) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 8633832914803465977880))) (node (node (node (lf 6198790635083801870468) (lf 9150638986443679940632) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292621) (lf 1026940573888315482) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564384981) (lf 138001864179780) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 14295474309) (lf 1035953269090599012) (lf 14295474309) (lf 14295474309)) (node (lf 105015844126878) (lf 9150593979034708475980) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926440472734) (lf 7231799293808627335180) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408225)) (node (node (lf 981886983952621714) (lf 8634058103580927934504) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99739700883462732043010058) (lf 8855473108646722584676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 118757994070104) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100067638829110)) (node (node (lf 125905692565637) (lf 1035945573582946390) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 137998776270870) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 122058542219358) (lf 2007251) (lf 2007251)) (lf 819754098428919832)))) (node (node (node (node (lf 1204359) (lf 8855256894083166552088) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 1117021361992040554) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832804037) (lf 16845881504) (lf 14832804037) (lf 14832804037)) (lf 7986798647)) (node (node (lf 81605370723245044590002182) (lf 128654404452458) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1008908583326974006) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 134704670638160) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162395)) (node (node (lf 118208171548823) (lf 981883686088294440) (lf 118208171548823) (lf 118208171548823)) (node (lf 14295802051) (lf 8855446078252865290324) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 1071944682311630870) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 12819095703) (lf 112162267037772) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921869) (lf 138001461084168) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 999903582021730342) (lf 131407411962027) (lf 131407411962027)) (lf 1117010364392734806))) (node (node (node (lf 13221568645) (lf 8855392002071987912728) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 126456320917606) (lf 57727112224777) (lf 57727112224777)) (node (lf 122610110881943) (lf 134701181108260) (lf 122610110881943) (lf 122610110881943)) (lf 1153058410315284696)) (node (node (lf 9731940489) (lf 918834390011314230) (lf 9731940489) (lf 9731940489)) (node (lf 3691307031) (lf 8855446061760190873654) (lf 3691307031) (lf 3691307031)) (node (lf 15101305051) (lf 7305586267904576503816) (lf 15101305051) (lf 15101305051)) (lf 3293511)) (node (node (lf 10805780631) (lf 981886984623177768) (lf 10805780631) (lf 10805780631)) (node (lf 1630279) (lf 8412724221582542372950) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339044) (lf 999887088542007322) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3187075)) (node (node (lf 1008894837687255184) (lf 1026920782142144566) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436465227) (lf 137999447851020) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 1071965574777389126) (lf 132507192090799) (lf 132507192090799)) (lf 1116978479696379928))) (node (node (node (lf 79790579942186610048679940) (lf 8486511163792654336024) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 1035944474608189524) (lf 102815948431523) (lf 102815948431523)) (node (lf 1777753) (lf 134703463399494) (lf 1777753) (lf 1777753)) (lf 17249018097)) (node (node (lf 12147957907) (lf 1117004868243882060) (lf 12147957907) (lf 12147957907)) (node (lf 991273) (lf 1035953271103864932) (lf 991273) (lf 991273)) (node (lf 6376087639) (lf 999895883427069960) (lf 6376087639) (lf 6376087639)) (lf 3359063)) (node (node (lf 120407194837147) (lf 8855392010868080934952) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277897) (lf 8634112174264247173210) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526599) (lf 12751994960) (lf 131407143526599) (lf 131407143526599)) (lf 1116976279532273688)) (node (node (lf 125905424130211) (lf 1080976072298594380) (lf 125905424130211) (lf 125905424130211)) (node (lf 1071978770998051014) (lf 1130522263121756172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419363505) (lf 972886383914582086) (lf 141303419363505) (lf 141303419363505)) (lf 819749700382408728))) (node (node (node (lf 614411) (lf 819747501627588648) (lf 614411) (lf 614411)) (node (lf 96768634470564) (lf 1117012566435889242) (lf 96768634470564) (lf 96768634470564)) (node (lf 136904298930391) (lf 138003206357080) (lf 136904298930391) (lf 136904298930391)) (lf 3326217)) (node (node (lf 954848893111255172) (lf 1117019161895043174) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4765294659) (lf 8634112166567665778764) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 96767761809420) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795)) (node (node (lf 14832345243) (lf 8486511172588747358248) (lf 14832345243) (lf 14832345243)) (node (lf 120410416455883) (lf 9150639029324633423974) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 130852622024808) (lf 66528037642343) (lf 66528037642343)) (lf 123157383012448)) (node (node (lf 8412490009117514285188) (lf 1008926174841929818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430134467) (lf 137999447965722) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 1071964470836527172) (lf 2056419) (lf 2056419)) (lf 963869286505037848)))) (node (node (node (node (lf 1597587) (lf 1026922979823222808) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 963870387895713846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 52232775720983) (lf 16442982480) (lf 52232775720983) (lf 52232775720983)) (lf 16712130743)) (node (node (lf 1695889) (lf 12483723420) (lf 1695889) (lf 1695889)) (node (lf 132503030849705) (lf 8043735279319965663286) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510733439179) (lf 16442523728) (lf 121510733439179) (lf 121510733439179)) (lf 3211559)) (node (node (lf 118209782145171) (lf 1053941280126353448) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377182403) (lf 8855464092651374805076) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 909831588400414742) (lf 15772459235) (lf 15772459235)) (lf 3408241)) (node (node (lf 88521357631641) (lf 123157383315552) (lf 88521357631641) (lf 88521357631641)) (node (lf 1495237412451287052) (lf 1130514566271811592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1126030764498763946) (lf 8191327237512327004198) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 1035951068658057312))) (node (node (node (lf 1351813) (lf 8412679151501408124952) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 954875283268862028) (lf 97318121824393) (lf 97318121824393)) (node (lf 122609976631495) (lf 1130512369261789222) (lf 122609976631495) (lf 122609976631495)) (lf 2056411)) (node (node (lf 11879456905) (lf 1035927980323160118) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 8634112154473037873206) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 972865489569775624) (lf 15101305045) (lf 15101305045)) (lf 3342667)) (node (node (lf 119307817394327) (lf 1116994973444538408) (lf 119307817394327) (lf 119307817394327)) (node (lf 12027736550504854511622) (lf 8634103164865969160278) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 134155788370116) (lf 8191327230915257237530) (lf 134155788370116) (lf 134155788370116)) (lf 3383707)) (node (node (lf 2886000675) (lf 123157785968736) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 1103475376589717516) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 130853695766608) (lf 131407411994799) (lf 131407411994799)) (lf 837761899868520472))) (node (node (node (lf 9740061028098951421958) (lf 8486529178191163850776) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129205167055019) (lf 981902378591273046) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526963769431) (lf 16443113552) (lf 66526963769431) (lf 66526963769431)) (lf 3187075)) (node (node (lf 14295670931) (lf 1117009266290393172) (lf 14295670931) (lf 14295670931)) (node (lf 137451705688234) (lf 1080992565912535146) (lf 137451705688234) (lf 137451705688234)) (node (lf 123710025195679) (lf 1071961174046523400) (lf 123710025195679) (lf 123710025195679)) (lf 3359067)) (node (node (lf 102815008776339) (lf 8412679160297501147176) (lf 102815008776339) (lf 102815008776339)) (node (lf 118760544960648) (lf 9150639022727563657306) (lf 118760544960648) (lf 118760544960648)) (node (lf 135805726941351) (lf 130854635700334) (lf 135805726941351) (lf 135805726941351)) (lf 117658214260822)) (node (node (lf 99517413531813) (lf 1008922876307046484) (lf 99517413531813) (lf 99517413531813)) (node (lf 12396716465226540220432) (lf 1130488178931875862) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140753663541424) (lf 972888582937837642) (lf 140753663541424) (lf 140753663541424)) (lf 963864888458526744))) (node (node (node (lf 9887797105876965343236) (lf 1026913084487008296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 1080987067951743072) (lf 1433647) (lf 1433647)) (node (lf 136903762043033) (lf 138004682752110) (lf 136903762043033) (lf 136903762043033)) (lf 3326221)) (node (node (lf 954862087519273092) (lf 819749701456150568) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 13624713411) (lf 8043744303011894837332) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 999903580276899852) (lf 123710025212121) (lf 123710025212121)) (lf 3457381)) (node (node (lf 990879889489084556) (lf 8486529186987256873000) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129207314784459) (lf 1103464381204840456) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454227497) (lf 1071953479344177188) (lf 62129454227497) (lf 62129454227497)) (lf 131953476034672)) (node (node (lf 1368103) (lf 1117012565899018330) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 138001461231642) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 999907975907491910) (lf 2040053) (lf 2040053)) (lf 1035926880543096856))))) (node (node (node (node (node (lf 286739) (lf 7822239225953552613400) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1117015864433901664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 186922681647172) (lf 1130525562596212762) (lf 186922681647172) (lf 186922681647172)) (node (lf 991351) (lf 8781650089261079969866) (lf 991351) (lf 991351))) (node (node (lf 95118293049477) (lf 100067102130230) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 1117018063994028132) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 134703462809670) (lf 16711950553) (lf 16711950553)) (lf 3293455)) (node (node (lf 84023517546404981246148614) (lf 1080958479844114472) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15235342531) (lf 8855401042256591503444) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942040) (lf 747685509140365334) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457383)) (node (node (lf 10805829787) (lf 8855473075661373751336) (lf 10805829787) (lf 10805829787)) (node (lf 981897982156300482) (lf 1103472077786349576) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1925227) (lf 104465417158694) (lf 1925227) (lf 1925227)) (lf 954875280248963148))) (node (node (node (lf 4630585349) (lf 8633995044390051610648) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 1053942380443287606) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511405016791359471638) (lf 16442982504) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2039929)) (node (node (lf 1695903) (lf 123157383184480) (lf 1695903) (lf 1695903)) (node (lf 797232803100295312) (lf 9150539923744552026166) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610245001371) (lf 1130534363252768862) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 7896026205551489900678) (lf 7896026211044618059816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14295801989) (lf 9150639019429028773972) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 7453367393773962166294) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 123705863938193) (lf 136351522848888) (lf 123705863938193) (lf 123705863938193)) (node (lf 120960038027460) (lf 1130525561388253192) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129856929895) (lf 104465013997610) (lf 62129856929895) (lf 62129856929895)) (lf 98966516727832))) (node (node (node (lf 319495) (lf 8265123213309972791320) (lf 319495) (lf 319495)) (node (lf 92919873962120) (lf 1053954475071193164) (lf 92919873962120) (lf 92919873962120)) (node (lf 135804116066455) (lf 138001461362730) (lf 135804116066455) (lf 135804116066455)) (lf 2105565)) (node (node (lf 1237139) (lf 117660227698774) (lf 1237139) (lf 1237139)) (node (lf 1107989974220062870) (lf 1053954475473846348) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832738461) (lf 8191093033839028895752) (lf 14832738461) (lf 14832738461)) (lf 3244369)) (node (node (lf 119307817394313) (lf 9150503887250951602216) (lf 119307817394313) (lf 119307817394313)) (node (lf 14430101703) (lf 9150639020528540401750) (lf 14430101703) (lf 14430101703)) (node (lf 61029942616135) (lf 108863463620678) (lf 61029942616135) (lf 61029942616135)) (lf 756688309341978648)) (node (node (lf 15235080355) (lf 136351925502072) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 1103489670241091596) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 1071978768916922462) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 8264898033328603856920))) (node (node (node (lf 10268844169) (lf 8855473066865280729112) (lf 10268844169) (lf 10268844169)) (node (lf 1053944578930204834) (lf 1080981570393604182) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 66526426865689) (lf 16845766760) (lf 66526426865689) (lf 66526426865689)) (lf 3482023)) (node (node (lf 14295441541) (lf 1026943870812586080) (lf 14295441541) (lf 14295441541)) (node (lf 105015911309471) (lf 8486484170782192386124) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708973774) (lf 909801896888844296) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211615)) (node (node (lf 981871590655615122) (lf 8265123222106065813544) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1663051) (lf 9150621011627589025888) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 122056528871504) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 112161729863756)) (node (node (lf 125905424130181) (lf 1117009267364134996) (lf 125905424130181) (lf 125905424130181)) (node (lf 6107603027) (lf 1130511268676403222) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 130854635290704) (lf 2023669) (lf 2023669)) (lf 1053936881006100504)))) (node (node (node (node (lf 1204357) (lf 8412535036313332006936) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 1080990365949755494) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295916741) (lf 137999850668070) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 8781650096957661364312) (lf 974935) (lf 974935))) (node (node (lf 774704907479523460) (lf 117659288174678) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226795) (lf 1080992565509881962) (lf 12819226795) (lf 12819226795)) (node (lf 9150593986187843240088) (lf 1130525565817438282) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3277079)) (node (node (lf 100615582834835) (lf 918833291304992808) (lf 100615582834835) (lf 100615582834835)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 972865490509299734) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359083)) (node (node (lf 10671579287) (lf 9150666016837537234984) (lf 10671579287) (lf 10671579287)) (node (lf 1053962173398212802) (lf 1130496974085505032) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1630363545428901930) (lf 909831589474156582) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1117009264881107028))) (node (node (node (lf 9463472261) (lf 8412670144302153367576) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 119859251150938) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441748119) (lf 134702926430244) (lf 119311441748119) (lf 119311441748119)) (lf 141303956299993)) (node (node (lf 1140957193) (lf 131953476206704) (lf 1140957193) (lf 1140957193)) (node (lf 1080961228892078224) (lf 9150548930943806783542) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9224371956933029609626) (lf 7453115184498247565320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211591)) (node (node (lf 48929945346057) (lf 8486322021404397453352) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840311429) (lf 8634058128869695373398) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 972859989864153110) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 1008894837821505688) (lf 963870387358842934) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 990904631520952460) (lf 1130485979237498892) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960551) (lf 891820490170613828) (lf 7449960551) (lf 7449960551)) (lf 1026906487148806168))) (node (node (node (lf 1368199) (lf 8855419023669752184856) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 981901279079645268) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076770979996205891734) (lf 1130534359763107882) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25636552814)) (node (node (lf 14161207443) (lf 954875281658249292) (lf 14161207443) (lf 14161207443)) (node (lf 8120623145) (lf 1035947773545726042) (lf 8120623145) (lf 8120623145)) (node (lf 6510338139) (lf 747672311913824264) (lf 6510338139) (lf 6510338139)) (lf 3424597)) (node (node (lf 1270064574955216906) (lf 8412670153098246389800) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 127008023109831) (lf 8855446081551400173658) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 11812470888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 963853892201398296)) (node (node (lf 10773348921001831055364) (lf 1026932876770050124) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14966972615) (lf 134699570298892) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713640) (lf 107764891058244) (lf 202317723713640) (lf 202317723713640)) (lf 8855193843688383250456))) (node (node (node (lf 106507) (lf 9150666008041444212760) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 1035947773143072858) (lf 95119232770189) (lf 95119232770189)) (node (lf 136903762043093) (lf 138001998397510) (lf 136903762043093) (lf 136903762043093)) (lf 3211529)) (node (node (lf 14295670941) (lf 1080989265364385892) (lf 14295670941) (lf 14295670941)) (node (lf 105015575691422) (lf 8486529206778466173004) (lf 105015575691422) (lf 105015575691422)) (node (lf 1004422578034032798) (lf 7453160222693544607756) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440993)) (node (node (lf 10805813403) (lf 8855419032465845207080) (lf 10805813403) (lf 10805813403)) (node (lf 99740291179273090748661770) (lf 9150621013826612281444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 1071975469308297304) (lf 62129454243941) (lf 62129454243941)) (lf 112162266734668)) (node (node (lf 125906229436549) (lf 1053959972092461142) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916739) (lf 1130525562327777302) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 1071978769856446558) (lf 2056439) (lf 2056439)) (lf 102266662223896)))) (node (node (node (node (lf 1335431) (lf 9150404799263056248856) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 1117024660526923888) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002018649834406084) (lf 134703329050692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986667575)) (node (node (lf 1187975) (lf 131952939335792) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1053944579600760886) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275482) (lf 138003205521488) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195163)) (node (node (lf 118209782161559) (lf 1008905283852566568) (lf 118209782161559) (lf 118209782161559)) (node (lf 15369543875) (lf 9150593983432754987092) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 7969741119849947774998) (lf 7181475939) (lf 7181475939)) (lf 3506539)) (node (node (lf 14966579351) (lf 116560313548884) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1103489669972656136) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 1071961176059789350) (lf 131407411765419) (lf 131407411765419)) (lf 1008926172358901850))) (node (node (node (lf 1155205) (lf 9150539907251877609496) (lf 1155205) (lf 1155205)) (node (lf 7046766601) (lf 128655344173162) (lf 7046766601) (lf 7046766601)) (node (lf 135804250415303) (lf 1130496976098770982) (lf 135804250415303) (lf 135804250415303)) (lf 136905708437720)) (node (node (lf 10805715085) (lf 954863187030343734) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853205) (lf 8191029983444245594120) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 10268893321) (lf 1008908582387449896) (lf 10268893321) (lf 10268893321)) (node (lf 12027664488512300269574) (lf 8486511197877514797142) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603336999258325028) (lf 1071944682580066330) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3219847)) (node (node (lf 1335331) (lf 1116992774689718326) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 1103472078054785036) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 1071967773800644682) (lf 132507192058063) (lf 132507192058063)) (lf 774711505085333528))) (node (node (node (lf 9739988966106397196292) (lf 8634085116382599184408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 1053958873117704276) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332287348821) (lf 138001998282822) (lf 53332287348821) (lf 53332287348821)) (lf 17249018081)) (node (node (lf 14295441555) (lf 1008922875233304660) (lf 14295441555) (lf 14295441555)) (node (lf 991257) (lf 1117018064396681316) (lf 991257) (lf 991257)) (node (lf 105784551419033653416149022) (lf 96766150901768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408215)) (node (node (lf 102814874558611) (lf 9150539916047970631720) (lf 102814874558611) (lf 102814874558611)) (node (lf 14564253833) (lf 8855473103149164445786) (lf 14564253833) (lf 14564253833)) (node (lf 131407143526567) (lf 118760007794776) (lf 131407143526567) (lf 131407143526567)) (lf 12080873607)) (node (node (lf 99517413499043) (lf 1117004869317623884) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192781) (lf 1103503963892465676) (lf 62128917192781) (lf 62128917192781)) (node (lf 17181843694) (lf 999907981678854214) (lf 17181843694) (lf 17181843694)) (lf 102266125352984))) (node (node (node (lf 1155085) (lf 963862689703706664) (lf 1155085) (lf 1155085)) (node (lf 96768634470540) (lf 1026943872423198816) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709622509721) (lf 138003609010270) (lf 123709622509721) (lf 123709622509721)) (lf 3178765)) (node (node (lf 954862087519273106) (lf 1117021360918298730) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 5033730115) (lf 8855473095452583051340) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818520) (lf 891809492638416908) (lf 193520556818520) (lf 193520556818520)) (lf 3375461)) (node (node (lf 10805813389) (lf 8634085125178692206632) (lf 10805813389) (lf 10805813389)) (node (lf 129206509478091) (lf 9150666050922397696102) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243881) (lf 792724804888477732) (lf 62129454243881) (lf 62129454243881)) (lf 125356406268004)) (node (node (lf 8412526037914533249156) (lf 1026940573351444570) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134419) (lf 1130494776270176282) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 909835981749305414) (lf 2056403) (lf 2056403)) (lf 981883685014552600)))) (node (node (node (node (lf 1597603) (lf 1116994972370796568) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 981884786405228598) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48934106488855) (lf 16845635664) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 1302663) (lf 112162266906700) (lf 1302663) (lf 1302663)) (node (lf 97318390276241) (lf 8265096208204882935862) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510733439131) (lf 134704670769240) (lf 121510733439131) (lf 121510733439131)) (lf 3227943)) (node (node (lf 118209782210711) (lf 1080962877890625576) (lf 118209782210711) (lf 118209782210711)) (node (lf 14295867589) (lf 9150611997831264501844) (lf 14295867589) (lf 14295867589)) (node (lf 15369789635) (lf 972881983183716374) (lf 15369789635) (lf 15369789635)) (lf 3441009)) (node (node (lf 123705863954589) (lf 125356406571108) (lf 123705863954589) (lf 123705863954589)) (node (lf 1495239061920055308) (lf 134699301863432) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1126030764498567338) (lf 8781623047872106397734) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 1053965467167572064))) (node (node (node (lf 1613957) (lf 8486466127796380549144) (lf 1613957) (lf 1613957)) (node (lf 97318121808009) (lf 963882482523619404) (lf 97318121808009) (lf 97318121808009)) (node (lf 122609976631447) (lf 1130514568285077542) (lf 122609976631447) (lf 122609976631447)) (lf 2056379)) (node (node (lf 11879587985) (lf 1053942378832674870) (lf 11879587985) (lf 11879587985)) (node (lf 104465886920854) (lf 9150620988537844842550) (lf 104465886920854) (lf 104465886920854)) (node (lf 15101305037) (lf 999887087334047752) (lf 15101305037) (lf 15101305037)) (lf 3375437)) (node (node (lf 119307280507017) (lf 8043699242826365239336) (lf 119307280507017) (lf 119307280507017)) (node (lf 98531217821735768159698950) (lf 9150611998930776129622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788370084) (lf 104464746020902) (lf 134155788370084) (lf 134155788370084)) (lf 3408255)) (node (node (lf 11208532131) (lf 125356809224292) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 134701986709516) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317913796814) (lf 999917876343980120) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 7527028270378879615000))) (node (node (node (lf 9731907717) (lf 8634103130781108699160) (lf 9731907717) (lf 9731907717)) (node (lf 129205167022243) (lf 1008923976355545174) (lf 129205167022243) (lf 129205167022243)) (node (lf 53332287348761) (lf 16845766736) (lf 53332287348761) (lf 53332287348761)) (lf 3195139)) (node (node (lf 10537345157) (lf 1026938373254447190) (lf 10537345157) (lf 10537345157)) (node (lf 137451705688218) (lf 1117024661466447984) (lf 137451705688218) (lf 137451705688218)) (node (lf 123710025162959) (lf 7453367386077380771848) (lf 123710025162959) (lf 123710025162959)) (lf 3391835)) (node (node (lf 120407194820755) (lf 8486466136592473571368) (lf 120407194820755) (lf 120407194820755)) (node (lf 13289160840) (lf 9150666044325327929434) (lf 13289160840) (lf 13289160840)) (node (lf 131407143297191) (lf 999906880153960516) (lf 131407143297191) (lf 131407143297191)) (lf 136349911933048)) (node (node (lf 95119098552453) (lf 1026937274816561236) (lf 95119098552453) (lf 95119098552453)) (node (lf 101553901350691461298487312) (lf 134700913049622) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17181843632) (lf 111063425941578) (lf 17181843632) (lf 17181843632)) (lf 981879286968041496))) (node (node (node (lf 112709673787525) (lf 1035920283741765672) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 1117015864970772576) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 1130514570432561222) (lf 15101272277) (lf 15101272277)) (lf 3162383)) (node (node (lf 1237015) (lf 102266125484072) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 8265105231896812109908) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 104463000731660) (lf 123710025212065) (lf 123710025212065)) (lf 3506533)) (node (node (lf 1302559) (lf 8634103139577201721384) (lf 1302559) (lf 1302559)) (node (lf 120410416439491) (lf 1130485978969063432) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500738601) (lf 104464611147812) (lf 66527500738601) (lf 66527500738601)) (lf 136351522545784)) (node (node (lf 56628540153895) (lf 1026943871886327904) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 1130511268944838682) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 8781650087062056714310) (lf 2007269) (lf 2007269)) (lf 1053941279052611608))))))
set_option maxRecDepth 524288 in
private def p39099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c1764f17816e3c5a39dc73d0e763ac2601cbf90b12300a7b0c0bb027601b27afc9fd09aa27ca7aec0c51e993d6e2f7863f058a06541764f598ad2171a7abc3d309d53c7e05a8f1e9eab032475f4ed581323b527a9c04b0c8218ec036809d1ea3177c2e14f479e8e2f82353c7350d4d08160238ed9040a153462446718e4e19c27a7c63d0c762e745788b9a9e9b011404a8f2302153d2e05382f09e930ad455e4f4783022fd27a2c63f0bde062c16282f09e8730fc2a68c7e8cf31cdc33c466b8cd61cec3284f3f9c4a1bda79ec039011d3ce60e8824297830f3c5e04f1f805e023a34ec63f0c7616a456c469b8c7e2b6a332c3c1078a31fa32ec69b0d3a1a8c32e8665173a1ad47a0469b8c7e18ec79c8c3e8cbb1a6c351865d0cca19b435a8f1e8cc7198c34180949e6f025433f86830cba198c33686b11e3f3c7c02c4f318e4e1ac2796c6a30dd21ad261ec047009230f2630c3cb09dd314e0db82688d3b06f410142eb84463c4c7708c39008e0a0c34e82eb1e7e065476b8f3717f631140de824918be304c09d8f2d18c63cf410186a30cca1ad47988c5706720cf417a841b18a60d646304f3198723cf431e863b0bea17bc5788c5b0aca16242498b549e5b065402682831e5a1ad433286a31e620acc7764f2d8d3a011c79683cf0796315c62d854d1e830be419c4f3f9e263b9e31f8ee6867f0be4210833e9e7b15246334bc18c7a2f0279dc54d1e73162456c4f378c7e18ec147826504de090a79ac54d06713cce00d82689e63011c31f863b04023b640db8c451e5f0a3c13442eb8c7e0bac1744bc1888a13ba175cf131dc20bac62f469d8c7a18ec1e083c518b62bc462b46618b120be4249837085d730e478081fb188a06f41418223008e0acc100869f0cc61a0c5e0806f01620eec04a817f05d63b5c5fd818318c6011c03783bb05061a7c3318683016202540bf86a30cca1ad434e86610d723cb41e583cf18b6315c2c4839505f20dba796c3bb008e18f42778419088a315c2a6833c9e572bc46424685818a1a12794c18b05d93c9e018806c8d0b1a1404a4f258e4e1a32791c68d0e4e1a0a342c6851cce040a790cf21180e06145ee4f218302060c5f74f1f800a0ce278ec58917d53c6e038807317f13c4e149863f1e260bb278ccbfb03022f8a78bc1771da91a2639a86889e2b0d142b14f138316304a788c71b0b9d3c3e31f8f0d83220bb2785c28f05d93c2631f8ef09e0f06040814f05809601b2781c7370d2d3c0631f863b04ee09ec1478efc9dff18fc761c0991d853bf60e082689df71cd43564ef983163bde31f8ef585120bb2772cee50d0d3bce31f82ec9de30a4c1764eef8c7e18f40b44ebf83223afa776c0c702413bae38c86a09dd31a2439a866c9dcf0bac1744ee19dc218fc176828918d53b961008ee38cca1a8a770c18b18553b7e14982c49dbb1cfc388c7390e213b6e35180950cca1a1a76bc63f0c7a3b5a0fdc63f0c760a3c13241f383e600440fd4ed9837a080276bc0cd02d93b5601b808e9da718f431d83c3077e3b466448af119253b3e04c809b05e13b3602782931d9706fc10c4ec98c8217bc2f486329d8f013c14981bf04353b163a187218b9e199e33387209d87026c1764ec18c0e193c713ce270c593afe31f863d02d90bae2f782c485d30bac05282e89d7b18fc31d82970b8e029c1764ebb8c020c7c26184169d73071c2fd4eb78bfa120431846698cd21cca75ac11705893ace04183b09d63181c3284eaf8dda13da756c2d70fc53a6e0cc8e9b05d918de2fe84790c6d3aae30e8e8c9d5318747524e999d3213da753c5fd0caa18c2752c5fd0c6d3a8e73180209d43117c27b4e9f8d9e100a74ec6110ca13a6e05484ec9d331b3439c86ec9d2f0f9c20146cf8e5e1b3a74ac5fd0c3218ca749c6cb0dbb1cf436e4e918dba1cf43944e8f817e0a9a746c5fd0c613a2e2118e898d961b5639e86d485bf18fc16f4e87803600742964e85898e020c0d3817c9d07072414882629d0304042124e7f851e098273ec28d04c539ee25c837d074d39e632685cd1cef1cec39e871a9ceb13d4377c72d0e5e1bba29ec5ff0a7939ce0e082e29ce30b7c17181c11cdf0a3c1314af3809602f411f806c88a30c0c2284af187920c0c1c74aef95de2bc42b7857b15f12bc657d857115ed2bbe5798af10aea2bba31cc6570c710b8e31f82e29cdb026404e84ea9cd7027405381ac9cd31acc733c7190d1d399605180209cc7070c2fd4e6187960e3a72fc61b09cd397602886310c32186c1a84e5b8bae177c1458e5987a602aa72bc0cb07f9395625f83ac9ca717c42fc844c9ca3186431b4e4f85fe0c042fd4e4d818e03d2725c4bf076106d604b809f036106be0da8099035d392624386389c8f17f431c4e45855a390e05281b09c831ab439a86c49c7f03540eb80209c7b0a2c2e2445187920e1a225c4510be6112a71dc6410c861442274c60303ca150a273c4e9014e139a71cc1ef03b6008271bc5f70bda38d6263864a9c670a441324e31838a0982717c72b0df31ce437c4e2d897e192a715c5f3031e06441614e2986d6126a713c7291c4b1cf439d4e2381a2059a710c5f90be615a42b182950431387e70f8b1508b22ce270fc45d08c62c1a70ec3ef07e2008270dc483100138660e2828d0441385e26683e90929385616682d51261) (ReplayFast.packedGroup 6 0x3cdc6404007829e062c6158006829f3bac003c1fb1dfa029c052863d0c7619840038c0115e23cdc7d540078cc23bf40fd8bdd1e3605fc05380a50086001c346818b031a053456880950d021cdc34b814e8d1b001c3308efd03f62f7478d817f014e0294021863d0c762fbc0cc814d0d1a2f9c578814f0d2e1cdc3408f6b01292fbe33081fb17ba029c052868d17de3b4c0a64bef83f6198456880071dfa2f7478d817f0086025434087370d2e3c6c0bf814e800f1984003818b031a1a1a354cbef09262faa003c66103f6029c052863d0c762fe40cc814d000e2f9c5788f371ed505365ff828118de3cdc63e400797f2065c0cc86611dfa07ec5ee8f1b02fe029c05280430c7a18ec04a86810e6e1a5c3548c6f15e23cdc605814d000e03141278f1d17e1302e0cc81fb17ff2f746234bf9984a18f431d849317ce2bc460d4be78cc23062568c0a7014a18f431d8ad1078e32146538c8895a33cdc64283b919012b3e31e863b1da11a3633081fb014e029479b8c188d0f18f431d8c6f18ee2bc42498c708cc33bf40fd8bdd1e3605fc0218f9f1f4e19846058bf917fe0a0404a46619f3e07ec5ee863d0c7618fc3438ad10cc206646238c7d1f62162463846618c7a3ecc31d863f0d0e2b443308f9f066a3bf42fa85ef03363b842d78563159d1a1e3438fb30cc23e9c7cf8efd03f62f7478d817f00861a3479580948d1b3ecc34680c517cd3ece3308f9f066a07ec5ee863d0bde18ec2fb818b031a3e746238c7d1f622f94229842118e216242498b2e9f43311c1408c7c9e5707ec5ee8efd03363b4e770828118211a3634187270d1a19847d04be78cc23e9c0fd80a7014a027c31e863b17de124c5f5838f1da60bf45f346619f4e3e7c77e81fb17ba3c6c0bf804301fe06547958c4718fa0a0404a86810e6e1ae47d8866118e13ec677e81fb17ba3c6c7d3817f00863e7c63e8c470502025405380a5013e18f431d838f1da60bf46364fa182fe010c7ce8be108423e825ffcfa71f3e07ec77e80a7014a027c31e863b1f560e3c76982fd17fd3ebe01d808e9f5b0bf41c74fab83f62f7477e8c039556300c6054fa98b120dc2769c6830e4e1ac433f87350cda0bcc00f8043004e016419c82231da53e9e7cf83c51f4b3b8463e4f9f866a029c029863d0c763e7c1de83b719160e3c7d1c2fd06bd3e7e77e8f9f17fa062c5fa4f9f9f3e31e40c58c289f3f029c31d80a50b8e15140bf80431f3a3e7c60a818917ca0314210833d0d661c643478fa1825a04127cfc17f0086062c0ca8be1025a08dc062842100ba3ba40824f9d8d0e31dc0c58c249e8b3c4c6284f378c763e72647c0431e6d32265788c8e8ccb199464483bd19253cae63b819717c93b6e33f80949db3010c02e4c5398fa0a0c61d4c139e56323a0fdc1fb0312065460a41fb83f602945f28f4517c11a8e76d82028d23162456841fb81fe3bf4052868703f62ff47a28bf48d0f06340cc8c1483f73e7c11580a501fe3e847cf85ef03f60b1c15a8f0f018a01c40bf80430c7a18ec60982010d461ba43438691021610846378af118e20efc04a8c2b816631ca609c0a7014a190c31e863b0c7e09fc1418c51188e31f413482651f2a170c00f8bc505420e3c63983ad18e20e5449141fb818a3e7c07f80a7014a010c321863d0c7618fc7a282e905663b6460d849318a609fc1418c13182230ac0fd8f950b862ed41508c1f075a0e5449f4c538086031476c8c1b077e01c40bf8c530d461ba434380951dd702cc60f4ed982fe029c052863d0c7618fc578838f1832007c210826902163044347827f1dd63b627d0cc771e8a30927cfc0ff014a303c7a28c3a9e1f029431d863f036e06f478740578086015a653c0a7014a18ec1de83c1190a329c7cec55f0b8d3e6e021802700ad3b4e2a2821a98a7029431d863f1db208046298c10878f0f1c7694f99845e31e277ec18703223052616c63b0c7e30b477e8c449f2f0a2c2e34f8b83823e2a35bc6ab0d6d3e5631d863f04da09927c9c1c103e13e4614585d69f1f05fc7778f469f1b0c5c71c4f8b8c7618fc13582669f1300f40df81f080f3010c05780789f0f0264153407980f2015c7c2c6710cf53e0e1f484cd092d3e060278bf69eff18ec31f8a369efb16dc7bdc6410bad3de614382a698130a141344bdd8c7618fc7b84aab92763b5c55585ef0c7e0b0c16281911de124ee5fd8aab1276088c2f78c09009600c405e806d026e2f741614c0998122e027bbc6b106713dce36486ab0cf930267b98c089eeb02e413882a69ee708dc49d4f3d817209c479e4f71838a0a341344f6f850e0862793c099013e3c9a765c5a50ad919a633486d297ef0a1c76547398e7e1b7e39c86de955724ec31f82e90bd218f42f786410c760b5416482d315822ac4409863508fa122c55584e709aa31da396c72f0e592a5e77c8f00927718ec31f8a9712751b6e36d86f50e891b3639c86cc952f2a5c5fb8c509e1f09a46234bf7952e3c3c5fd4bdd9df22fd254bc5e90bde18ec31f89c305420a645ee8bfd1dae0b0c54b8be5056a30ec51b823905612f7631f863b15ba0ba417680a7032206542e18ee117ba16ac1088ad897bb2f742f7863b0c7e2fdc16282b5152d3db630784d10ca13dae63883c118f93da60c882f09ecf03240b64ed7831e3b5a787cf0f1ecb0a5c14482ea9ec7)) (q (ReplayFast.packedGroup 6 0x10c0028f9900b12b6601d80908cbb053403880430c7a17d42f7863b066a0edc32e8c0b18a615b463b8c3b1f4a060c2a6809516aa19fc34185a90e6a1c9c36286b107c21344342c335066e0cf417982f915b63d0c649465d876e0cd40a68071008618f42fa85ef0c7631dc61d81830cba3e94629856d0a9a02545aa867f0d0616a439a87270d8a1ac41f084d1067919761db814d00e2010c1e68c7105f219745f8854b18f1197635786b10e6e1c9c35c868306da02541ca827f040b2f141ef8c46824f17bc1608126829b2eec003863f15b23bc4628814d0d0a18f410280070cba13ac2778add0c86190464084310a212b663428205000e2b645dc8c5717823b9a5dccad9040a001c32e8bd095b32b642d286850c7a18ec6378be715e23daa56ccad91f4905365f18f450cba081431e800709de13ac3428be317f23e941dd8bdd083201c432186410c7e0a1c0a682f11df20acc15b8bb90a2210c46248be905023d720a6c65d040a18f400384ef09d61a145f18bf91f4a0eec0a68bca97f3001c2f7863f0bee0a5461b8c6f05e20adc239844e97c71a1431e8205000e1974277841915b23e941dd8be717a22b1c62b8bc117c52fae36283e097c701c40a58c391e322f8c06282b51e992f9e6298bca97a318f427584ef0c8617bc320863f05123be41788511086a0b125e5c685040a18f4003865d09de10640388043025f31bc5e0843117ca31d40628181025e041604a8f2302092b66102865d0d3a3144354c0070c7e3d8a34ec63d000e2fe2342c68515b2317a342cad91e8a2b6431e8205000e197427584f109de106402186851f4a17bc19a85f50ada2f4434e468580861aa43424bb9829618fc7a38c15056e0bc256cc65d040a18f400384ef09d62b64321864118fa11cc6004685876e18ec2e185c70b9215143424ad995b22f2a56ecef918e52b6e31e863b071d2b6619a865d18163e9456c854d18763be46074ad980861974102863d000e13bc20c84eb09e20cd46058fa50bde17d42b6869d878a1a74342c33d1c820f8232ec205079e19743428c56958b261c2d7898a8d0b08141e7865d18de3be460c465d8cba317c5e5865d8d0a3d1432e4685840a0f4c7d28ac505020f2c1d980a900e2052c00380430c7e197456c8c7105e23be415b82b31e8e2fac096868495b308141e98fa5158a0f3c320863b0c7e162456d8ad90b56175c56e4adb8bea17bc2b1465d840a0f4c7d28ac505020f2c1e783b30086014c2fa85ef0ada2b6c61f8f430456197256dc20507a617bc1e785f50ada3e9405480070c7618fc2c48ad90a9a2ee2562cac515b62f747898c4695b708141e98641158a17747d283cf0bea17bc2b68bd10c7e1a7456d4ac7850630e2562c0a9000e18fc5628bdd17fd2b1610283d31f4a0f2c1e780a9000e17d42f7856d17ce2b1456383df188e3be46084ac7978a3be45da4ac58c8601dc1ca83ad0c7618fc56385af158931f602782870155302e2fa85ef0c76302a627c6410c760eec5678c4b852a3d42620c63d0c760e3c17e801907160a1c05580b91c9530de14a8f36984b08bc6334c0b85163d62566c6430c7a19041e784ef159a13aa600c0bf0a212fe627784eb0c8617d42f786410c760a2c2e3856900a22b3621885110cc702fc05546618a9a2b621efc2851f2908161028c77159a08163318205016631cc34d8f12840b198c7a28661078e01c40c1820517f2198c7d282810086025434187270d6219fc39a86c5050e0f7c5e5c69b18e51a3604e82ac8cc7198c34680b318e60a2462f468d8cc22fe43318fa50c7a18ec054838f05e609f457883c7030601c402180950d061c9c3588bcb0512315c3468bd18a9a30e25e5c6611f4a010c3438f351875198e3318bbb816631cc62f869b9df2307a331c661078e01c40c182051f4a0a0402180950d061c9c34f86b10cfe1cd4362863b0c7a2fe4578869b07bf18ec31e8af1000e18fc1ef86628d371a6c6404bb985da30ea34dc281000e010c31f8c4118e606f42a682f10566081a331c2ed18dd0f7e021863d0c761354267833707b60bcc1c8838c840b001c31f820517ba3bc46234205840a0f7c147828518a10f7e10286611f4a2fe4003863f17760f7c1768c5287bf18f431d863f04d2007c1c68391038217bc57885f50ada0f1c0c180710086190404a867f0e6a19dc362807d17723e542ee84cf0cc61a6c1ef8c410a9a3202331c5ab0d39081631d863d17f22bc433083c7030601c40218c4f186e311c1418bcb1776198c1024bcb988e0a2462242058d3e0a0c003863f05e20acc1158204977702bc0598c4b18be3e545e8407d804601f25dccbbb17962ee42a68227191d2fe62498c1b18b63be463846618cc22b3463b4bf1876a010c7a04bef80860ce2566cc631df23092330c66105161aa614b8c508d1b010c1e1866300863dda330c0070c8618f4320863b0cc2170c5f8838b17f20e3a330c6610926060c03886430bde190431f85f707a20f3463f8c710d1a114c3548421099e2b342868ef918b5198624980070c7e2fbc3308bff85da311a5fcc01905fa02ac56883b097e3124c5f7c00717cf18fc1768c708d1b322c1dc868c95a302e42ef468d800e010c31f8c7119160a5c05982f105660adc61f827f037a08ac77280948cc318fc31d829104d2007c31e83cd071d07ee1488268829f) (q (ReplayFast.packedGroup 6 0x6de1da8f0f008e01c40bf80b1045a1a8a0a7c059000d049e3418090812b1224288402980e2001c0538c3d181619946388c3b1f4a31bc78782f90a9a01645f280c5012a162462382051f1630c4014800b0cbe1cdc357833f1f39025602c8be50bde0b1c61d80a718163e94637854d0bea15b431d8f4880b3062460a400797fa016431f80070c760a141348017000219045ca8fa5017a02ac04a8335159a0d243438c730bae31e42e5814e812b001c12682051f1630c40148c3b008e01647b58c7100e2314c31f863b050a09a40db8c6f05f2049c5f280c50302002c32f87370d0202540588c72824f17bc0008b95000e18fc31d828504d2006c00b82c1026e048202ccbfd000e049c1e883d30c860f7c1d6863f0c760a14134824d000218f42f785f7172a31c4639820518ee31bc02c839509262f94229842115c5049e31f863b050a09a400b8bcb0b85016600d80170bde17dc1608121025204fc22440078bea17bc31d863f024e001c601818100b231c461d8c471f4a2f945e085890ada1984637400797fa060402c8be51782001a093c12f0bde049c16386631806311c3428c7118763e945f28589056a03140de8047066a18f431d8ab10d0e0f3c277841902161a3c38c86a1040e152463c4685988e198c2f78127058e17d431d856d18e230ec6378fa517ca15342c48f488d070d541d3466397fa049c341805107a20a2c33146838bde0b1c31e85f7000e114c6388c3b18de31dc5f2842109260ad4554413b87a202aa093c6430c82311c34283c7017a1a445e08c150276049c21c86828d2317bc2fa856d0c7618fc6388c3b18de3cec7d24685809a0a2c60a80bf0156305405f80010bde17dc1e983d10d0a1a445c0468587a20f4c60a80bf000217bc2fb86950d0a1a445d34695817e00042f785f7173a1a460938449027611cc0d946858766305405f8f1b09261a1439b86e7078e04ec093841909ae13c40d9412782760134093468589260f441e983b3017e190c32086b9078e04ec6398c6f05f20db41c98c6d06b21a0e28381b2878f00045ca414d817a02aa097cc4704fe30ea003c3d3181500060a68001000e3c22000c12f000e18f431d863f000205b400e838f01521a12000c683029a000400385ef0c7e0a2477c82f1058a3b5c5fa412f80022aac097814d0d0a0a3c14b83c68d0b18fc00382ed02991a0e0008bfa825f04bc0a643c798b631142c48c6a84030d241ea414d8002001c31e863f1ece2ff202ecefb0cd9000e799816c800300040598c5f00060004059869a80133c0c357400398560006001800118bd000e000864100060ecc1db83bb076a2b3c62786a90bbe0ed431e863b00122bc46384009876a0edc1dd8acf0c760ecc2df85f50bde15a2001c3c7000200240018f131dc20bac62b805d00e2052c00380431872053404a81831e322f04631414d800e010c31d863f0d061c9c34f814d188a0a3c13482f1185a06dc15982270401053631d863d15e2316c0a68589184a25b21e3c001029a18f42fa85ef0c8218ec19a80090bba000c7898ee10ada053c61c854d0b522d52004c0090002190431d8003052e3d421e0c6410c76312a0a7c63d0c762d6c2d78b5680bb314c5638ee0801318fc054800705da000e6288001800e000c143800107660024342814f078e3e941e0805c8d0b00241d983bd0786017631e8c9b191631042754009876618f41db83bb076a2f4456784eb186e310463f400180060a1c000863f00110006639805d0002000c143804f000e198e3318c148003000c14380070c7e0bb4000405d8006001c1438ef2800301740018bdd0002053431e863b0c7e311c6378fa515e21a1202ec00100062f740a6863d0c7618fc02e8059188e3e941e586858d2231c202ec00317ba00047d0814d00e2010c04a805d0d021cdc35c8c771f4a0f2c63882f9177101760008003029a01c402180950d061c9c3588fa500ba1a142a38c788d0b010c04a86830e4e1ac40278c8f17de08c417982f5186231b40df8041018e008202ec4cb066a18f42f7863b0bee114c5f28421165e16bc19e400187a60f4402c800118dd01660c18c7680030f4c63b807100860f340018287009e0534003863b182a31c417c80010b82172463c823700b21cd43568695066e1064210841b17ca31d40a8813d0186048a02cc0430cda1b1402e805907c204ac01184f1178a05dc7354001829a01c4021854517e231e435686af046e1cd439b866d0d2e01640008150825f18fc1448009800e0bb2001c0071dee31cc001800907660edc1dd83b50d3a2b3a004cc3b000605340388007008618f434284ef09d61a7420c84f118a63e94097863d0bea17bc31d8335001215342b686ad16aa1cd42d48bea8d0b053403883cf07a60f2c6378fa518e2153417c8bf117721abc33fc7370d71197614280aa8013010c3424003829a01c4021863d0c7619740048bd118ee30ec637818300a22bc4638800318a63e9404a867f0d021cd439b866d0d722b745dc4003800e18ec14585c30b8e2f2c2a28c4704fe000a5e8c63d0c760ee41da8c12800708ac02180950cfe1cd4336805900061a8a5e5c63b0c7e09945ddc2a30155002632e814d00e2010c31e863b076631dc637818315e20f446388c531f4a025434087370d2e1ae45dc800902a12ee67d4836d188e0e541ef8bc495bb) (ReplayFast.packedGroup 6 0xabe05c809285530abc04d82a89eb33d647ad89210afa2a1a7adc5810af624627acca93123e15fc54242f185120bc27a8cf4309a23d3e3658f4d9c4a19327a4c48b0c713d1e762864e9e8b145429a4f4387ca115c2014f4188ae3cee2688f379eda3cd627b8f338de61d12796c6cf0e813cae2bf862c9e4712f420b4f1d8c3a3c6e32a86329e330fcc25640fd8192059207bc0fd001e03da787c5a90c9d3c2618784009e0f105c77ec5f90a793bde3a286509de71b7c7574eef87da3aea776c28f05dd3bae1f684169db717f476d4ee78a663b9637d87129db719543254c7798ee0e7276bc6670ba53b4e30d8e8c9da3195c7464eb78b4a193a738c15b05c539ae36686f90a6617942004e5d87ca1b342004e59811a0ec2728c1171c93188c2294e458c460b0a720c0bf0a0e063472d4e3f8cb2192a70cc6590a213806265864c9bf31c2c2c84df788fe105a6c7c623022e0b0a68ec1eb0561329e0ad8c9b84b20b8a649c4550a0d323e2d4858e991314742cd4c8589720df42554c7f897631b263cc06b06c931de38086be98e7188c08b8c7188f61132637c623022e11c42264c6d82b612b2635c3250a79318e267849898bf0f9c74f86e098b70c841d84c578a42147c0104c5388c6100418783b098a30fb42554bbb85362eea627c1a7033e02aa625c1e5056131262bd862c988f11fc2834c4584b21672620c25905b930fe0e08262987b1cb43894c3b9a3a0ad46c74c398a2e164224dc3e7093530de14782db1ed130c605b80aa985b003c0f84c2b897212c2612c38b071e0bf47254c1f8cf21aba60ac6030bfe07da609c5230b3530460178090981f063c0668164894b1294711450f8912142628786470a11300e31c81b0980317ec73180210a3e07e25ffc3f3096a13642554b85816200ac5c24bfd82ca05a406884aa8d0714ac3414bfb97f60ee41e18df697f738041db8df897f3007406583510ab715542ad85fa97ef14b42fd4bf5898a192a5f7c28905552fae18383050bf52f9e15880f897cb0f9c24a4be3809a06540554bd1832e04825e5c51d0a792f1614582a687bf01341ef4bc18986192a5dcc2e305d92e4e0cc8b9297570ac407e4ba788da0fac75d4ba385ea0cda5cec5b301552e6e0638128972b0f4c5bf42bb857617ea5c9c2971cb12e3e28e85a09717148c2b44b85873201ea5c0ce6303e92dfe14b85c496b703640e9802096af0bec1a84b559cc607e2597c2f506712bce0ca8add818e0482567c3210a792b3636e849480ab01547748726958f0a5c1774ab18caa391a555c0bb02821cf60188f048e6f1bcc27a47358246188c160472f9e5a0ce2391c0e51c7d0cfe1df833e80f301bc03c47158bfa3972387c63f1ce10dbe05f8e4480fb01bc03e433d8bfa392202ac04300a9016e021805a82a301c40a8433b80920cea19cc049067101d603a836e866f012419b420780920cf2023c047040d080e0238202821701140854107808a041a084c0450211040e022810286db01d41b6407b80de01ea386c3d70735093e039824e86e301d41b846318bfa18c2382c72f0e091b6639786d88df71cbc37d46f58e6a3b6a379c6f50de51b9637a86e48da71bd436946c38dea1b0a385c7230e291c1e39187068d831c8c36046fd8e461bf2380c73d0e1d1ba639e87008d571aac38646c98d561b2234cc6e90e15002e39b800a8cbf1cdc34c400b8cbe002a393c0c5008a3c1a38cc0b5005e3c12362c04f1edd1af630c8eb68c7317f431c46b98bfa394229fc5ff0a7d086602782188b3b18ec2ce4221809e088210ec04f0439086e027821a843f013c10f44ad8c7a12b22d0c63b0b4112be31e84ae896318f425844ab8c7a12aa090c04d024104a60268128824b01340924123809a048a2a1c5ff0a8515062ff8540882f180420b459f8c76167a2d1c63b0b45166e31d859a8c6717f431942e18c7e0b8216ec63f05b912ce31e84b28c6b0d9c31a46b1876e2f42000c0011e9d1ab630c8ea68563180c15846a9809e3862351c001174d1a860008ba28d3f00045ce469d80022e6a34dc00117251a5e0008b8e8d2b00045c5469180022e12347c00116fd1a1e0008baa8d0b062402681351dd91a0e29480208d03196c325463188f2186c318435180a20d42332c18d09dd198e27584ed07e612c231ac0070c7e18d4174466189a227a231ac00705123d6a2f4c3130619081635586bc828f00cc579406d803a0cca003c007182a061c0b78eee800f001c60a8c5100022e5405d8bdd009e17a42f78641047a08143308c3104f200bc036814718ea18d41588c79046618ac4904661847a02fc7bc43df831202aa132c01f0665081611e804f0bde00cc5fb8f61058506de0df81f4829f0d2c227412f850e0ab2093cc1f01622ed202cc3d1186d001e0038c5080530a442e3400797fa001c0bf80711876011c787802918a63e947b58059188e08147c58c3118f215241148c7301621a8a02cc0291f4a001c61d8c710bea17bc31d858900b20b1c5f2856518f215247a44029987631c40008b950052001c05380a50c8617a42fa863b0c7e170c6398c79024e09347c583df04ca0814618853f075a0a841ca822912860d542988c6c824f001c093818d1829049e097814f000e0294053863b0b8e151463c8c73187631c40008b950052066c0db8bc502ee00bc04c8643024d)))) (q (q (ReplayFast.packedGroup 6 0x3b9429a50f3a1e6227287bc72b0c5943d614885daa1e709540b184b907620de41918757004143c645890ef859a226a876c2910bb143ae008800f04d202940b250e9819203ea873ca9121cb0b3451350e3857e1892870ca29059a2a4a86fc45d1055437619183b0a1a30de404590d0a1b709440b080aa984730842798c22a1b30a442e150d1a1a2058c44e50d7991e22ba86ac46308ae29a2869c2cd0ed943463ab802104aa2272867c2d512394336231846510053d9e2608f66a06718fc8194b5b83c62d6a744c60b1d11416630690589ea3183c7a84bf987a22fe2847c60b211d401e2d490068927060c249502385ae408a801c4b92005404e30090129f830a247e050cb8cb2177a19fc049067d01e601180789bef12f46fb50b9897642e2856c4b721590bde1da82f6a0e7064c83950678172419a864c4c71cb1409e0c49026a18f15bc7a24f8b852a3e2a862c199158d3ea625d8fa8867b195c19e41698c7a18fc0b5801d0c7605a4053838f0322001a23ac65708e912960c984a49d0716547414e31851a38c2861c037012142de85b90bf0125430601c81f898db0e2c1c4801f061231b413350bf8022004c85ec26301520e2285dc5190b2142e60ad84aea16f026c04e8263003e0e2285ac3d321670a4405550b187ae13d2857c457080142b60ad9078a157123472350a988da105a853c7110e3a173a852c47b0895428e143821ea143006c00781f6a13f06fc10e509d8a3a14fa7c0c2391f01426e17a833aa1330f4c0dec19909d5011e0de8046a12f00f407d4e8987ca423c22c8e88a12b1b34201509385ae1fba848c3111f4d423e22c83e5084d423605f8508a117188428d8562a11308fc05e82aca10f0b8c135870e888b188c22282c495f32c941888af8a10b14e4841cd290b9d304605a8c10a10300c4063813701e941fe445889120fb0c44446507b838207d283cc3ed095903f60c980fca0ef17ec7278e278a4e00821b6c6071c4e193217bc2f707260db283ac1a5189e137c0914e7d838a39f2839c3cb094e13aa838c52906f6166a837c4c11c7d41b602682bd1d7217ec1858020a0d7065417745c1837e08822dfc5bf01521702834c25904e9419e1368faea0cb116c22f8461162d1e2e832878d08ba1e2a832c46308b21e4a101c54d0405418e2f685e708a541861f38400a0bf0ff42fd4c3389720eb260ac051001a005c60a8c32a0bb188c163505b80a2013c30f8568a0b316ac2a7505780a201342fc85f108a541562d58fc28cd319a43164ce780961a6c051804f0096006456d8cb18c6a1a7a1cbcce7072e32c2829c51b0a7d41462fc85f1089d413e3018e348ad7145429945678ad617c42b3504d8c0e19326ffc37d0b3504160c081049bfb33a423c8dfd1bfe04b404f80971bfa04ac0d980a3009a13b46884dff813e025c6fe812b0366028c02584ed197d37f6825809f01420bbc67480a3009e013423c848d09da3fc43a641ad81de06b26d1cc1f00f536861f2840099d30144025836299c7028c04f8051009a13b46d084ea996f0144026804b19d232dc20f8ce29b430fcc2274cb3826232ca6cdcdfd1b42366c2a38da29bfb41346fe85491bfd41362a5854d1c253d367a686ea8e6f1cdc3a2504b809e013430e82c4a09309ac15350478976192a822c04f009a0b12821c051009e410628d8568a07f305413c503d8b2e16642b142838372080e1418202a07716ec2918562a073027404d85c6a06f0e8c81ac2fd070d40ce0478e350125124e2498150a0630604062810aa05f02dc0b8808ea05b0fd4815c30b0bf540a604b82fd007e0082813c135024509fe2538450808f09fc0235025807e0ccc2098362a0470b4c490502188e6141a80fc2d710293d9e7b3817ca03b0f342c9830b0711406e627900aa0331c2c3715017902215c440750158c1218b2809c3eb2023188c2fd500f89023aea806c5170a65402e260850ca013062c7bc5007899e401c2f285e30b163b743265007899e3d6c7fc50058c0e18b2801c37d075d400628d853c9fff188c2244ffd8b523b9e28b8ee70b153fee06b81aa9ff3133c24a4ff78b4e14642c54ff5811a09da7f9c31706520082036c00f00d934a637d871e99e301ac1254ced9a5233c41c98cec9a530e541cb8d289fe3348415a8d949fdf121c746447588ea3b4a7f6ce250c9d3fae36984009fd3131c1d64fe780d611ec1a583609fcb01ac0a44fe38c3e053a7f0c5170a693f7e1b584949fbb119474b4fdb87ca116c2014e899d12100a7ecc36b0b213f5e23e8ed29fab133c24b4f8587e612c203ec02300ae3e1403e4fd38cd2100a7e8c28d038a086a774cf9b1dd2040a7e7c287037e08e410d4fcd8c8a19047e5c1c90bf53f2632286411f8f17ec0e482e2820b03140824fc588820c141a84cf987260e6467c4fc38c1a193a7e0c0bf1f7f062c0554fbd817e06340554fbb850a09ac7dcc1c104c13ede00e8f6f1c3a03d27daccd70456362a7d9c0bb1f6300cc782473b8e761ca27d5c34300413e660268f989f530fcc6364fa78a2e14da7d0c6670e613e7e36787129f3b1ce424b4f9980a2112a7cac03d01f13e2e2af82209ef30a3c0554105808a04127bbc04100413dbe2928f6b8c4217ea7b4c09d0136170a7b0c08504ed04a60c780cd02513d7616d8e7e9eb71b943a286e30e1616a42c585e10c99) (q (ReplayFast.packedGroup 6 0x396600981f6800702342638367232e39645488c25236a02a405380029893447c32e8c48803300648d451b98bfa195c32551678bf2158a8b2c3f50041458e08b90a498933cac6244c8f8b221464647917715154536549916114fd3cae19090c89893094431f824d06ce3cac624914d22ca443c8db8a5314b2458c52d510f8b22145c887516594da29d453991638af6459a8a6d165098e2bc41b385fd0c96195c8a8914d236e164428b8a7722c62a128dbc3e70e261b3c8cf8406a29b29b45398a6b0b52323c385874322b2287c8b3856f0afa29bc8d8914ca2cf467c7fe51598c22193a624c63f011a131c5788367150629c452b8a8f22b22a4472c86070af646d40a5849b0dc21cb4624862d05ae0b3422a9166a36b466c0be515994e2295c1f38a8f22ca2bc41b385fd0c96195c8ac8a7b099e3fe437287451d3a453c2b38a27061608441c7891d013a15f41568dc4a367296c1668a1aa33b0b3450f5181833a02aa795c2510c7e131c578824d06ce3b6c8ce91af1e56294c5278a5b0a2e16443858743230244f45285181899e3ac2795d13d098e18fc76d808d06ce3cac1f38df9234229dc28b85910e261c5c36786e5093612540a584d502fa0b7c52f818b08060b5c177845523021fe26fcca871bf229fa795c4c70c7e3b6c1b38a6d14ea29ac28b84630c0e1644389872d1e56401416689150ae2287c53791b18422159a8d7c3cd071e0bf4864519da33a295a8d6c1a301f146ae0a9817ca34b131c31f85ff0c96023432c90c9063646948d4c0a3071d469e29e830b071d396672c8a5698a7131c62951a5898e0c6c197838f00420274053815702fa034c0d94c538e561b3462951a385ae1fea8d0c3e7098e450c37086cf18a5467e18790c8a33b18fc26383671db62a4472c8e372337069489cc2d70ffd39662639139061e396288fd11f113946661128550a32f19548c885d6a32b1b4c37f51938542090a8c8c3cd0522460a8c7d11b04d202a48c6c38f23170c2c8c4c2fd0a7943b614290eca237072488d51878c420b028c2c3cd0bad460e134801f071d4546527915114ad460608b844aa2ff15d480a517d8c3e158a8bdc5f90be211228bcc5af221642ea8bbc321200145d60f0853ea2e716ac2ba8ec0a2e30b34512516f859a28828a5c2cd1451447e8a5911f049a0d9c45688af191e16a43858743116245b6303864ea2d715ec2e7516985de0b7a8b3c44b0ffe045c5135165879a170a8b1d00714d945868038a749bf337e48a14f9f9f3e100a8afc51b229d317e62f9142a2bb07842a1515b8e3a17328acca7b151e295c5388a89099e450c39c91578c1a16ac326515194b2401c528514b8cba447c1b391510cae452a8aac61b08f211228a9c2e70585454632e911f0bfa18fc1b3864b097e452a8a7c6190ac5452e456914b114d453648f90071229452e4529007115d44be897835aa293133c2688afca25316a42d78a8aa23f447c1e69129228f191c2eb51458dca450e1f38ff8a283008489fc3f70bf544a61e69128a27b19642eb5129a252176a749c3e71d26126a89dce251ed944a6150863f1db644a2748c8a5116222a44398e91093544e65388a7b15220f9c2318ff91d273a4c200513789aa2cda89ac0c7058944ce48b82d514fd44c61fb811d1c913a463038e90a25b44b45b4512f86be1234782512d899e2d72895c2d5123144a6458912785aa21ca88fc65d071e43e600e801301f53a467488f2aa1e71b7437550d78c8e177a868c2d5122d38de32c850c9bf3145c6fc86e28cbb19748684c27851e406a32ec37906ea12e404690d70cba056471b8c2721e643e451b50f3a1e6023413d828504d2313c008850f01f119760be84ad07f6197413d81c1007a447a32ed0f3050a02fc134865d0022067407c4c279c6e435c25c837506f218f40ac84a902aa309a867d0cf1521309e0468a37184e43e413d4c27a1e6197405f829f224e196c32585ff1eb2309a893c5fd224e192a87cc24d06ce07340e0911f03da077c51c8a33121a323c28b857d21f1449e87982850cba09a405f80bd00223f3407c862f0c3a186c880cb9b029143ce00b80a104d1435e04684b906ea0de4128815b04aa3ea40be84ad0196409c2f982df0316435c0108fc1007a09ea71bc37506f244a4880808d097205f425680cb1c6e1964893801121e6037c13480a50365449e88f80f9033a449a894c37906ea4404046815902aa449c134911f050a09ec02090c8a24f005c0e08bbb04f5440604684b904a2056c12a8fa902fa12b406590270be6440416f90090316435e0279108a1a3434486b889ca24b12b4891c5ed0c95448636987332009447e13480a1004144762438506a237070429f51198d96445e7129054a22b12e431e864aa22716a4760511180820ec2884c2c505dd435e31e84b9095a17b43258f19049a0d9c88490d70cae22b44578c8f0b521c2c3a1864f0c0e183c5344c49951e2994541860708b2312286bc367115a229c86b88a30e161d0c7b6510f8b1e16a4542510d9eda2992885c70b0e86193a884c63d097212b42f6864b05be095412883fb06ea0de432a91010eae02ac878c2e721e1441e1668a22a20b0cbc0f68540a2070c841af5101812e02148798020a1ff0b5448f50fd865e0ec2879c2a30762010413d50d1a1a243ca87dc72b200930f661e9014a1f3) (ReplayFast.packedGroup 6 0x3ffa90bc62123dd12a625485faa42b17fc19083b10a7a150c2fc85f1007230023bbc4a109721ddc90a8659224a196488e88b0a42b1ddc25084b9074a18fc90a8edb142948563bb84a109720e9431f8367242a22147d48e711db6093461c870b0e8629fc7b68a68a42b18fc76d8a86a24b18fc8924777874a268c2508375074a0d9c3bb91f4a24b056c89247778eee1d94442815b1f5239c416f8999049a0a3c1738c3901561c2c74287431eda26723bbc4b922aa22a43bb815b1ce20b7c14782e704c602ac00891ad810646b40be52138c46045c226521185220b72907c2a5053a02aa906c61f06961122905c6210c65482673e82c0a1bb01fc86e520788aa0d6a902c287047a02f415344a1894239c41d28884a4071154356502b861240aa900d0530ace176c8458f80a3ff18842b151fd8c3a18ca8fdc45908c62cd28fac2cd1321473e28c85af0b15442632a85d6a17f3adc2eb50b78b4a158a7b0cf61216e39f4636815b1f5205f405480a7095a0b7c2f99027221112868e783a51ec2128485f90b723a2228425d8c6d02b605f41bf833301f205040a1835c9dcb3b9484851cf874a3d84250824d06ce268c4cf8995110a0c4461c84bb02b61c4c25686cf07c6101a876d0ed04c542f632a91849ec3006c00e90bc894342fc8c583892236399224ec03901210e9631f849d074a3b6c25082e2874b0e947b091cf1141476e2b89014a39f0e948e78f611159473e8e783a51ec212748fa91d123b547be1088568a3b7229c32c91db0bce17fc45891ef08aa116422488a2a3f33ffc8fbd1cd23e70bbc16e51cf893a0e947b084f123e6473a8fac4a905c547ce458912723e30a840f08274a39f0e947b088a7074a3d8445683a51ec222c41d28f6108c6473c8f7c8a9113e145c18891e70afe21cc8f6c2a10bbd47ae2d285d6a39f12741d28f610c8a0b8c25491cea3cf14cc7179004a3cb1b4c20451cf88c647448f288a921de18fc31082dd0bf640748f391cf114647a689d86caa3cf188422982b70acd479623188a9115615c42d78ec0a1f739ac87d4a19859a28622c7c01d23c912761d2849d0b1e19542ef826b0a7e40742eb51e59fe614f42a1830b03da00828f1c24b23c3304413d51df8a3614fc29e81ed05fa39941c451dd85aa243a8edc65923b312d48c85179a2f222aa8ebc3cd0bb945e63039178a3ab3fcc29e515587f6058c256449d849a0e948e88f610c7e0d9c450858f1db612748aa88ad115230e4389870b0d9e1d0c8e784550d5a474e8c688aaa39f227c45191a7862236822c7c3a51ec2163c32388b1238a177a873c63f1edd163e8d382df09520d9c1d28f61049a22c431f91c5239e16941e6901d00520e242ef86450bf63dbc30290e72216163a8e8c30307920e228e7c3a51ec222c42ed91c58542449a8d3c63f1db609541d28f6105b612b478c83e30bda17cc2fc83fb061246441c483c9079a39942ed88b10cb222841508563223e1154247806106be0c3c20086cb1c4a0b5448d891d231b16bc7e1511f86b600d41b14f618976056c25682e30bda0fec184825523220e2432c809d014e3994043817d01be06ca1d2c0031ce20b821d0c3cd0b8d0b868e282e1074a0e847b080a7234d3d8600191c5074a191c16e80191ec2175a1d2c2e1238a0e94053918c9ec30f3414b8f60874b000c1d282e298b724841648a2a874b0b848e28167003a0e3c1e68c5b0746176c79e854285c3000c8e282e1074a09dc13c82a121420b7474880a703220e3c7398e589d23059c17142e18006471474886591c6e141c17082e3223e12240d551cd85ba064417142e1830e062c17050f185ce0b72748ce910c7e3b6c00190f105b93a460018e9105c5472e303860d16dd3a4631f8edb00064714578814b02ce00741c782dd01520bbc89888a1003a0e3c1e68367114e43542ed82a11d21472616e819102cd471e14b85dca38b000c1718163238a003407d51c580060dd4171816105ba2eec7b091c3852e176a8e0cbbb0042022c13b4f6197763d84055511f8132447a8c8c63f0c9530266048ffb2322130c18f83b104da176a7fdcc091ff6130c00c832d04aa46fe8de8413219146f670e841705fa46ee06d8020a32f135424a4ffb84aa30248cb847f00320cb470e84c3082e142417e838f004202740538ffaa32f465c26186010c7e192c32d8255181200641968e1d201d465e12a8c0900320cb470e8c09232d0cb6261832d236f022c1d851b5814e0bba8cbc4c3063e0ec4136808b189200741c79183879a176a377c4f70dde18b28a8c5a909aa0db288fc167013a00741c750eb89a22caa86dc7130df64032604cc09191f0c7c8644c0989860fb42568c0921d603246244c0986ea0de41f6815b02c630240068c499d76120c0794c0982c6095426190db0042021419683b08cbb029c09040038cba447c263808d1892000c8c1919702da05f460481a5191e0d9c8a84c099f2a03e413d80111811465e00d801d04d202a41c75183814a029c8c1510f851e3c32647c24d06ce28dc51791b7191e443a8c7c01d002603e2001cc49000628b28a2c2d51221000e32e911f189202348da8003049a0d9c8cb8a2f234245148c78a76a32f02348da8003049a0d9c5179145231e465a8a2cc390e2e45145185197a32e2a1a8dac4c7184a38dc05481a504d246a6008801b01f1))) (q (ReplayFast.packedGroup 6 0x17fc81752678bfe18fc932c4c70d01498e268845d06d949867ad8494a32f0fa48cb525f890a1ae292ec61d22d1496e2d4858b0bc2193a92cc48d0d71495e22a92558c363a92929c3b11e3e0d7a928c63f20ed493e28a90c70dee1bf471286e90e62455c82c841b22fd492e17e838ca4871b64370524183aa38728efc16f02cd38fe8ef832d1c7e0e2c1e6924122122a42920c32d000622b4904c0e322713fee09084529c7f477c19680031c7e2a444d18ffb2412000c1968c8f1345482691690e4a3bf000c856832d115943ae31f9012a17b133c8754e3f8caa1804261902f217a0e3c00e801306120bf40798485082d0cb6001832d0caa120472344a1850e1762196c0030c0218fc19683a5897a38fa196c3a5065a0e34185830907160f342508af1000618041b38a7514fe133c91b8a8d21ce158c515861f14d2385c8dec6e50e8a3a72196c4a1074a29d453f800309860064578860106ce133c8de832d23223fec458808d1fea432413c85d5248206fc91b8567151946f625089a6a2d3482416e4fc9899e3a72624c6210a4e17ea61ec4d5099e2cea250c3a518920e341848013003e0e2c1e6801915e2000c300836709423f248b484c5237a11540718c3d237e439c2ed856705421b128bcc2cd05ae1fb28b4c38d061200741c580a701520d9c0b392391156439c8b44fc9874a31241c682fd0616000c7e480e30a7a468a7e4c3a518920e2c1c6801d0942029c748838d003a007c7e491df11513f26126836722f112861d28c49071a0c24009801d003e0e2c05380a90032000c30083672316098c4cf8fc9098a46f422a80e3187a12848dfc2d70ff93f260538e909893000c1d28c490036007c1c780a71f9209546478e909f930e946248003110a0c7c300902f003e0e3c1e680a70152130c57883b1237e3f242f985f9248626827e4c17305be3f2417786211341490e2b691a11cfa47ca8dfc367247146862fc85f32485312600183a509860064925832d237e000c1d2801924960cb470e8ffb245a46841c7801d1891493616a8912a45b48b406482e2a497000c1d2888509860064076924109860ec40b98e6f85c639bc16f5249815246d2923c06b06bd491632c9190a48708542b65241882646f259ac4d5166948fe29081d50a7d48f691c88aaa477095413c51c18a42076429f4c098c3e17ea1d2c3a5000642b444243a5874a000c85688b0874b0e9400184b707da12b40b09155215a30248e051c585ca0b728e0c37506f21d5c5dd91c104ea07448934c278c4241da1d2c003215a22c400190ad21de000c25b860107da4554856863f06ce1d5c91c88ab0c42439c2fd83890a4e027401090c3007a471413d40038006295c00183a5184e17f432a902f114148e62d791cf245f3b747e143a5874a0e2c85e8c26a3ff17f431f861d0bf539d673a9004a34302a405391f2a2cf459c2244c93854209ea613d2390cb2000c1d28c27245e294a613c00314b60e9491c8659192612fc71b91852342309a61ed1cf0ae230f2649c003074a48e432c8a5b15e20d9c1c5838d079a0c2c64991ff14a9324e8e785710e26228439684c11926405291cc00314a20e9452784cf14b60d9c91b8a552472265c8d0c00323420a848a25239874a000c578838b071a0f3418591ffa3fe46ca91bd1cf1dba163a91ad00d1fd73fac37f51eb89823a428d7c3e516653ace2638eb2a2df45bc53f4df9891a03e2250d0e723e5000e1d28003094219542fe88ad205e37e2250c00309422a4432c919b915a466c80550bba3d61932250c3a500060d9c5388a91246a29ea001c0030caa175c7c883cd094140be31f8e3485c316bc30690bb0e7e193a001c2e1000619641d291af097e38dc61383cd2279309e00c838f184a004c05b902f011e0b8c61382dea44b0b5c3fb51af800619641d28df885c3000c32c83a5244a0b848d785d6a44b19646fcd1850715000e1d28df900062bc48c5838f079a48041b391a4a1771b7c388849b244a42ea919c24d05c546964cd899d2286133c91a86e5151a1d142c74003800637e22c7c5af0c1a1932001c3a50032163c00182e08b1f0e3400f858e80070e948d28003011a076413c5207862239aa8fcc211230d37e66fc83a506ce266c4d392351339468617080031fe9434603583629bf30e941b38df905c2000c868808d150e29d453f82792286073437086fb233e3e9a868c3a506ce0b84001808d1fea0a848f391a121a1479e16a89149bf32bc41b3838b071a02a41e6830905fa479c5438a4b14ea29fc1f38df92466093422a91f921a9479e8f38a77148629ac1f392072465479e23192370a2e48d4520831123ce15fc2ed82a1122948de5369235a286133c37287451d6148ce18884010da21bf4360870b21220e7461c81cd00ee093413c52318c4640b2912c24d244948be8c59185071d48b617190f102cd48ae30d85faa453179c2f5856287433e441d05227897e141a912c14b05c5488e2d285daa443093461c51e5a3ca1bfa90fc4d10c99485615285de8eef0d4c2b444a19d2a171a1d2c3a509421ddc25c915524293e467c885de9f2f3e5c2ef521d897245541ba815b1ce212b42fc870f05be150414783a3065e098c0be91ad002e402290ac4b90c7e0c8490a854302b61c3a90dc62105893a9e30d8ea6a42b0c841d88f1f2206014490a521987e6) (q (ReplayFast.packedGroup 6 0x40ac1c7510d893643f680c858a8277014409d50e3898e42ee0b983a8a0b7101c8ca900c87370dac1cd4f8d839a0ac2757c36b0622418474986d102961c2c91082e298031c047fb49418c7e39bc171801b128128062ef814706bd276e5f583509283007c1fe8fca92470c4483091950a71208e226844f079e13aa3cfc17d006e03e200cd2a100311e6604e84ec8f2f056c95c478987ea38e23c3c2d512451dce16b87e88ed30b2c49542e181c221b2167c24d05b900663b48627180200643b987690c4e30041678f8d243a1e343c487970f3e052c1f3836b251a0b84370879d1d3e146c82d878a8ee71da43138c010ee60066263832100311dce3b482cf0ee627e496089e28ee70b3c3b4862718023e3490e814b0ea2133c9608eb10f0e1cfc1b586df18c51da63b4877314f60384625885705a625da3b9c76913f2268c62580e1059e1dcc4a982d310651dce0708eaf08ca1f9a3b4c7690ee629ac0708c4b108e0b4c4b347738ed2208c19090fd0ee630043cc92c290471da44fe88231335213e39f90ba90470b3c41186551f1a18c4958482393b6312c0708823109e0f5c49f82d31041213e2d480e10fbe11942e8872509f5208e4b782d3109d1da6886876921fa208c60087a1258524162e792bb0e35208e190853d0a42147c88d90e28ed34434503899d059e27743b486551f1a18c46fe84d50f251da662580e124e21da44a082d310451da62d483e7189603ac16785ff0c7e0dac951926109aa1da448289eb24ee186c2e785fb0aee0fdc9558a00a4e325e41698858a21b4b24263832121fa1dcc6008019874e00647c64773a4e214f42a1815702a6147c3b99277221a1de46fe52c9a59230043b58f8ca593133c1678dfd1f1a265c7578457253e269432a863113313e360759277243a14f47c6853ea12b0f2c1c54f8d82ae3e32757c4cf212a3aba963c1e50a814b161fa85fa8ea30b5c0708750a58748740ab80eb24ee14f429f831b1c714b0626783e708c63a7c3a08eb0a57f0d9c95ec30f074d42561f39094a57738948c652b98e1e0ac288dd11b05ba0b8c0c88157056244360ed8e392096008488680a123e54ade37086cf20c142ee30784d121754ad626891568e4b1bcc39252ad82b64ab2959c5a922b13bb61718eed05bd4ac66fe84d10f214abe1948540a55b0fec737801101f14aae80092ab062e0ff2955c51b200214fc7f9834b037e15a231bc61b0c6d4aa632a8630a54f389432952a586420e9a951c71d0e361c44712925aa543056c90e526f87960e22600cc0113353e869378fa122fd300660089a6a34b146c94b4c01859e26744d1899708c60b3c60091a5132d4a7e9408994a34b48740a58fd50dc21b3c8308995061e0dac80091a4a527187c949529d86960d8a94dc1c125054a6628d8540a52f0d2c8be52958c424a4e1a58568a5230f9c24b528f822e4172946c3e71c51487690e870f0a7d4a2e2ff851b1ed53f561f38fd4a513079c2a152778a42147c9435273859a0b54485516195e2112287ec4c7011243f23b9c15702a6056c290851f1cca1dcc9434c01a2c249a432d8321180148762908e6ea0af15e44d04c01a4e2131c1678c0120e60e9a600c157098e17fc31f8003075e022429e85430bf217c482b8c00a2c345840ad82cf243a49ac26384ed06420dd41d3521da43a42e2933c3cb09d945861909160a483012c0268148a237446c886d10d250d458693484c7059e139c32d8003074d0b3e19282cea1c71dd494350ad8a32169c2c6504390060b2c5154e1b85ae1fd2167c4c5059e0fb4856815b082e12c493583cb08da13b2703c5690ac6083c2e142cf859e13142408f068ef313442678a5c859f131493f82ce8ee713ac82b476fa1c617ea167c77901de1dbc0718e070efa3e2407680db059e1dcc8b085412086386a8b0c5210a3e146c93b8e6506a2012c1af4e1b898a105c2ff863f0a8217ec387815322c21cac70d917f0b0246fc920862124cd458636f91610aea16044d0862111f6499e0ea927305ba39f413180a10522499a939c2ef01420a5c1499267804245461a285668ee7038c3bc80ef0ede1dca886c0a104c50b3e2fc82cf0a82410e0a5870e9f130b5c3fc477d8efa1fe42308a5e8ee7381c3b9877d13391dce3b99151200a1ca4712910d22262692167c3e30ede03bc071877924e64544167877d88d211743fa42cf8ef203bc3b783e324e64544944872b01c617e42f980db200a15043be870f2086054c93381231f12490490d8581059e28a2939ca6b14be290c53d8a7d24e60dac26a8f5aa4e729ac5218e2914f5499e0ea81e71c39490616b87b89c370b5c70d477da29a1df48bf91bea2c3299c7c18a72a2a32a4c5488a7514960dac8b0477d923e079c48f877d248145362c085791515381e5488a7514960dac8a647798ede499a3b9ca6b14be29ec53f915114f91dbe273900124e614f4290851f071a036c07680ef0042399405087730ede1dec3ba87790b8e133c2d7836b1c0d4a2636f89a3132a38a44cd5273a4e603bc71f528780424a160ab8e6e8cbb2bc41c5865d08a54a0e1428262a1530fac26290a8a5030dac803527f87d642a293ec6210422146c2b2527b8c3a49e62408ea4a4ef148428f91baa4eb12147525273898a0ebc0b992718e1e150a937c5ab0aea1732936c325200149ae0cc82dea4d3) (ReplayFast.packedGroup 6 0x184455752ed9caa0cb41e58c249d0b13040ad912505be0b8c74284db09ba3de2975c6191fdd4a1e26a8f9d0c9a052c9434f9d8c1e13541f48f9d0c994ba604e84ee8917195c2458e8ca5cf18747f7c6571fdd4b96001863f237313048dc52e38006056c7378e85002e02ac1ba84db21713e9e1f383e91611198680c8e28803318fc0ad83f30d023e9c73782e30c46180c7e540038cc2000c00c899f01c23ab2970d1fb25bf117458046618006198400c8a0c8cbb425432e52dd8b16406424c52db8c3e17ec713c5251c4d4b6618f83a6a5af149c1058568a5a331240104ef382b60b7a001c0031de626727d3cfa70d013bce779800301c24b4296ac4d50e754b4616b87e09de7000c3308ef314fd3f7630781011d3a1b6e36d84249de703bc7ee47d5859a1f523a8c6cd109d000e7798751000611a4231899701c61f4a95cc2d70fa546b607191788007000c77984cf1e6b3cd475849ed8de613da001c9ed235a000c3a88ef307d6188c3008fc702b6038c91251ad93da000c3a8899b1f4f26cc0ad83f31f5212ec16f8e6f0962139427182e50022005c00f8389235a02aa57ec45d08c62bf24fcc06b048d27b677987511332117479d40039de61d444fc8ef30ea227b400149f9a33a1a060ad89f91f51000e7798751233a198431f815b097649c477685ed24d612bc001868093db27b48ce4ef38cc21d444d349f989ca3bb23a8c0ef1fba1d4495c484b9f4e0dac37b86dd0931202e0e981e300411d463cb92c113f2118c3038ef3101615c42bf80e10f2e4b0496882b10ea22d6c96982d710954b4e31082110a4a0d142b452d185ae1f12405c79725820384166880aa59f0b3449452cb82de1c3a95ccfdd2563038416b87daa55b0b34492528585de0a5c1498566a4bb0d2c1ad4fdd8cc23f744d3521d8c463ad27eec6611fba281a848c3f50a4a3022841c31123ca42427eed0830cc203843f584650f2e27f426784f70dda1b347ee51bd87ea3dba86dc4cf237a3f52841c66113cd3e7e16b88529f1b01ac1b04f4d862242448ca90609e6f0b8c1268f9e9de73e3456642e185960b8276ed0db25453a8636f84989c5f15c42bf897499c70a942ed4acd8c5a38bc7f04aa988ce116441d4a139fa618b2405c2d71015282616682cb106d280e8ca909093ff46547d34941959a1bda330c661003225044ff49f59fda1c6a4a0c661140618dc4a049f18afa420c7f049d38c1e0fa426a8f9d0ca126ce00d928492832504330899c928303bc4a080e113a619844fa89cd13e227724a0c0ef0c7e131c76d89d30cc2250495c814b13ea27744d989eb140a16a48ac83e709aa3e724a0c4c701c217f431f861d24ba412c17389410562055c01e817302460b140df80211c9e0ec24f8c9eb0fc2116c75749ef85961fe24e9c9d30bfa0fcc0ad861b1f8d27b61f6927093a712ec0ad86610c7e3b6c171824d13a6038452f8a7d0c1e16a488549d382b6487493849b19e6a19424d7c4c71db521ae9518edd0ca5198631b886b0032267c00c8ce310d627dc33080e113a6273c50489af0fc521ae4d8866110d618dc4ca89a313320dac9588e16936321ac671899a90d73d3433080e1136227b407784cf13de27c4435836b246e1f943f487db0d5a1154757486ba55221aa4f8c9f12552284a4f8d2cb255227924f7d2a913a927b607084cf1d4227b43f387e906d6195491b8e950fc927b626789af155227ba4d7c4cf06d648dc79b8e9d1de627c44d789ed241719549054ef388be3bcc70b4f378e7e1d1436f86f31c2e13dc4f8920313d93a8607087d9099e272c554c45f1e6d26c66718f4d1362186c95649b181c23d346718aa91d4226c430e92ad8c6619544fd4ea19d3a1d144f486f31d421f7a554c4d1107249dc32a91fd05962aa294fc03d036d3d363308f4d253e4ab2966c5e3092d4a7e94f89a2a5770d2c8d852ad99c6266c7a6c63713a703843308ce3255a133c7a689d313de1f9c1eb92ba9e9b133c2d4900706d61f644e5845f0c1e3d32965c4651d5d4aee22f84f522761baa93ac57d0b9d3e7e7cf92a288fb11f492a46618c6e49d40a58ce30cc203844cd92bb13314b2630e92c3891a3a92330d275029618fc2638edb19c6198496189f113f61fa47c1845f1de54b0e33092ad257627bc2d486530e7e1b7c7ea849713b20f8c80752bb9f064ac637287451ed94ab633087df13d227e422f860f0b523d367a684f6a4ef133c2688b30a4eb49d493b80e10032267a93acce324ea49da955c5a9254519862678660a4eb17f493a80e10ef218fc2638edb134626444d28e9d0b524a1e39f871124664a8a93ac61d24ea250241cc4cf09a220e293bd2870e1e0ac493b510ba2164a8e28b858ca50f338c737801f00360ff420692a09f8f18fc7e38e6ea43b39bc008870f07f60fb45f34ce38976056c2fe863f19c6487430d8fa907e6138c258902d071148760ad801924e217cc1f683f91cde0b8c90e80111cfa12341998f6124d63bb427683cf058a04dc1ae4f618976056c7b084aea4e312ec0ad8c7f24c312c49359266a43b056c38782b12439338e0ad85fd0c7e49c424680df24c2186c7d483f319c630ac1bc8fc7250d49869309271091a4a862f98ea4a4e3056c3cb927124ef403c90e527187da4ab2930c15b185631fc1ba926b09d907fe0ff8550a43b46a4737511b879a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5fdc2fd00410efe1df8bfa849f16241274ebf803e006c31e816d1d7e029c9a1cadb000d4d061848386a67f0b14160933d832a048a3c4c5ff202217fc98787889617194474e8b0aa5d302649744eaf8c1e3aba99dc117243a4ce672293378526086a933d26709614cd614b85c6a667147464485a103824c82998c379074d46be2d787cc8e6b1cd415f4ed189760fec0ac8ed124de12c2768c4bb1da212b41c481591cc92c3e7d391af161d4cbe0aa84aca65b036471c532b97c60b12994c26726423222993c40107ca4932992c2c52647033c2fd53218b4216d4130531f8a7e147c290931d81b2008298dc51d0b423e4c29f4ef183323bc298cc197029110be21d842f0bf54c5e2e385daa62b0a5410d53139d7a001a988c4ed07a6176a8a4c4d11665211e8a48846a61f188c89f505da13213ac273819720b9194e3298fc316b2133c5b3530d811a3fa2985c1a50a112c2e3068abe908f2bfc26a8b0a907320e442384d510754bee26884cf12b14bd631285faa5df408c16a87b8a5c74b8c16482cb0fa14b8e40b82d3126528265048aa6a5970b5c16682d50f754ac608f8e489f6b3ed411b822d1995242e48582cb0f7149a606585faa487181c9775189813a029c0d95181831a13b2882c1a3230142fe0a1817ca0eb131c1d74e2b9c5605f2682cceb00f23412768c4bb09553a160cb82be98b702040be4b05989e02ac0408f66942b0fec25649b389c2047c22947e7a4e6316a0ecc2591ce2147412c859d0b420f340ec9189070d0b861648a2883b3147412c85a10b3a02342639269220a3fd41bd8279051617540f081d9055a025c05f802102ae05f212dd2cb056105c600c84550006130417089b325c61f9c32c902f0a22141c2f3819f217e05c41718e6f1cfa096c00b907505891f9e00c845500063cdc3f349e3a5ee1bda3f3c01905c22c143118e8513c6285423387e701c2268a50ac45500063b4450a4e8580323a14958846725ea490c4d252f79c4a3c3a97ac0e10fd2490e2d4860722d639dc7874e8585c22c1400c80031d0a269c3119242960b00641708e85160a265c22c89989d570f3c1b14b0580320b8474289a708aa3aaa420cb0508b2119c42052e588c220d2971c15b05c639bc972825b25c53a1622a80031d0a0ac4387816f02e614243eac7d51ca93a160ad82df25ca0b9497142e18032115400184c105c219642888507033e3a147768171217f0eb43eacc2506e63982170c2e10faa26b607791ac8fab0b848fa80e105c200644d684670fa926b64d682cb0fb527664ec845908ce1f724ecc9d908c21f6a582cb0508c220ca170c2e1217d4b96001926b033e1422921c4551da13cde77792e497a3187c2b242e181de006422a800324862f4497b850913ce4bd47768f3705c22b0279bcf3713fa285c1f385a925f54c1e1a18362a487000c5e8850925ea3bb40ad84ef079605cc72a4bd19ec2000a4f9cc3f05b91d964f389f308b61faa30bc61707d20dac26a876524861252041c44f17a2112200cc01901061804886c0030f2f196431f84c10c95020e88687970106268a976c5710af62a2a972c4c1063e3aec1f783b1074e05dc73085088b2309342c852bd82b612c2886c797217f4b944d34f61833e05bc7764eab8006195c7554eaf8c1a2d12740d023100516461b3859098db026c04c82ee9323145c2c5479781de00623b9c36b15c91d9626a8e80865b132c39d4083a21a269200cc0190106268c16b80e10fcd020e3b98019260e1e5c636899b1d5e2654001879718da266c32c84c1205e4bb42f380830eca0cb416691db13223d844d0432d8e561cec36684cb20c20cb495e47df8c0e1cfc85f479780061964301902f0f2e03843ef8eaf26130b5c3ec530780324ac695889969ec3175c7c891690b6e0b9c0554c6d800619640ad8e851ec20b8c6368eeca60b0a241775301859a26aa3b9c773134a00643b99300a60718842b25301a21a268a3b9c0190f2e1dca8adc31121f51dce3b9915aa5fb202c1584773a5fa03843b94fd39fa6401297ec0e125fa1f7e16b87dea5ff0fd4816830ca5fb181c1f3857b1425456e8ad80e1250f0b5c419515b93ca44362bd91129d030fa47404be78912386200ccbe725ee006450a50bb88e6386200ccbe700324bdc85d80031e6e27f475789d6a1772f9c97b89e69e6f13647d4401997ce4bdc00c49ff8df2456a00cca1500324a1c00143a993fe418200cc9e70032269c28b89b30006130431f86030ed627f450b83e70b523cdc0a58473221a0d9c97d86232176242415881730752202a85dc57d246a0c3c85d52fb829626dc8ac873f0dbe125c0b784cb0a110ea672783a8a5ef11d400151a98b5227c25f3cbe725ca279c8d489fd13ae3abc50a51a98006056c38782e318da3bb497b865905623d8600184c102b639bc1718e7d003e46a47b081a509b614441c4813909624be62f982c4a5ef28540ad82e31cfa093473781c9003e000c2608f610996136c1c484b10be621ac2d285af0b5215945bb4c6d8006130405384dd18da42e25f3d2e517cd4bd60a9926aa5e701ac2448364a5e3183c36d864c97cf28540018be7250f196431f904f134d3a16001865902b63a1400b8e6e97cf2f9c4fe8a170b5227cc307928697cf26cc001815b0e1e0b7c73782e300220a3c97184dd033e143c5f352ef8c1e) (ReplayFast.packedGroup 6 0x1a961e4830306a10a0e2a482830d4a1aac2c1468d85161a3471e49d186fa30aa4e7c0c70249273614a821e9397045c0a449c986922f8a4d5c2950b810996020826503f124061da83dc8fb301040fc4767932a24048b089d71896273c3b386550cae27544e6856f13a21ae423c84551e76272a3b3d16113ae1d9c4d586331c8e186c22a89cb067a123424089cd0fb2272426883e51fb945863b39300a1a701ac9d0490192021d9c16489aa8ecf434c4eb861d1e3627541588767120245842bb89d08ecf434c4eb861d05623c6c4ea87671896273c2b789d125a6084489a880aa1a7490462589cf0af627548699308a48324042bc857f13a2273c82991618c42240492089d51e36275c8b09308a48318843b385810afa275c4e781db0c661904800928b01963fca8edc525069a15a28b0c57922c227427e9c3e508b23f4a8ebd361267545863b3857f139e4004829831701aa38e2869cf1d13ae1d9c86989cf0ae22744310821125a601ac1628247021e202a869c1e5247e13a429f8301007e3dbe06a80209e0717e425684b1061649ba503c63d09763b6a3b2c7650fc2118c3ed49dd93ce281c23287ea8ecb11a423389dc8dcf27643b244d78c063dba0a8c4d702a23c0c3735079872617327ccc5230ac93a262ba924e9bf3387420b4d9d8b4a3b026ccd1d70b66166a6b5d1170ded345e7e18cb78e0e1d0a3d0c38509551e7682a8f3f218d1e6e35482428f2b122498547939cc245823c8c04117f51e3e376873f09ea172c326478d809a0b7c06680208f17097412880028f07061c0b2478182e6059a3b8c23b037e08623b0c28d01551d3e1de82f9066d1d362cb90d8837314748ba41b58a3a1672051c4b720f1003600681b5009e013416682c50ed901562918c44801b01540518795002a00342408df881471dfc05084d11bf90156051809f09da028400a800d037203ec07c877109a232dc6fe878f009a34b40278d9d0256012c0a4822b056a05bc0bb8d3d1a0602bc011805483731dc40dc87610146027c2768cb71bfa0284026877f08ba34b43ab80e30f0506e605080a3013e13b41f684b7095a06e46fe87710efe11743ab816f1ad506d60da861b1bfa06e63c680a0836b1d340da81b908aa0054006924101e51d360dc877f0e9a0284234845d0f16038c3a7474d814206e43bf846908c6188c166878101c61d320dcc1b90f2237f43bf479183721e443bf861b0ee11e4626880a0837306e405090d30c461e36268877083733cd40504105878a06e408247858b2e0e223c1c12d0e951d8605084d1099e1e423a9c4d10e9d06b62688782814302843c987530f0a188c82240a181421e743a993ae8143013c9d587610096091c0e681ad01421e843c6879b0a2a15c429a86f70dfa38943988eb1083a476a3c6d3ab1b321d823bac5f105891d4e05082cd0f411cce25b84aa835b02843d087530eea3a2468b8455035a02843d0860b009e0134074878d07ca100c3698733059a18b43c2854b058a18843ce4e8981421e843ba80e91d121e3268bc0a10f42345c3a9c2d70ea5345e026804b02921dd407081b4835b106405087a1009e013402581ad1f32052468b878b01c606d27ccc04f009a06b40a18d069b3307943ba41ad809a013c05087a108321d4c2308d17091e0134027809f012e341c0d687748143028482587851bfa132c7cc8793275201440278421083a04049d68d98a7534ea415a80a09f3311e47cc40a19bfa132c050809f00a201349d9875320964ed424690a50f260bbc20d8d1ea76b412c050809f00a201341778d1aa767412c1658784a763188416353af8f0a188482253ad891a1d4a9d5c2d505921e849d4d04b0f091e3e20c878b0f1e115c3d0535d8abe4c5288ec4bf22390efe26583bea0eb023483a52bd89764af296cc4c325b1409e32a85de9f6f12d49ae415989760562775c4b71dd51cbe0639026891718742454203803e3eda082c54d0e5e080a038c07102094e9e0198ea2a74b13d49d1cf330ca14e861a5847b06c54e7e15081dd04954e7629e923f1fe5204e16b8812a7370774158539985163ef27cbcf970bad1cee39d9004a72f029405385c2a72b04748285393823a0b129c8c10f05894e3e11d82c4869f0d3c2db917ca71b0a749c5c5b90bb54e2611f85da865f0cbc9445387853a16d42ed40b5816a024a18ec51f063a14f2821d17920854e16311844e9df33be4003538385da0b029c0c11d1c894dfe15f82390a7e4df62f882c2a6f708240e54eaf8c0e3aba9bcc55d0bf54dde1f38406a6eb0514124537383320bb29b8c6210ad14dbe08a8148a29316c42dc82689f2b05f40648f94987b00fc07c4b51987a45245a8536d8716001a9b5c5210a7d4da6010815705bd4d9e1fa830ca58b188c962536594a2418453552ef84f209ec14d82689d034bbc74052b785be062c7765143a56e450a9b1c1f126c306fc90e535f8b6a4d2c2ee535d89b23c629adc36b24714d662d8859ca6af40e42ed535589d641cc93553538c7a4d3a9a8c0e1036505660ac8a14a69f0fcc808534da3160e227aac0a91ea94d2e142828b0b394d261428260831f063c091531b8a3a14fc98d9347808214f27c3c0a51f0d4d167618289054d3d5604e82a69d7f07041334c2d831e03340904b33803630b23b9cb330ee62d1a673cce702fa3afc0648f55007e)) (q (ReplayFast.packedGroup 6 0x9c14d85c900f24ffc0958043002e2f1c7cd86750d920f741d983b9076e2f5c60a8fbc802f01e432285d700fa0f642ff8603054201040fb86490c0209ac6bc8333075a005c01383cd1f822f0a021c5ff0c020e44021807380820cca021c391025602cc02180530b922f1c1c98f9b179a19b433a86c912023bec5de80730bd616745ed810d23a20eec1408bd717920f8437a82f509a60cda480c3cd06be0d941c4847b26b20d42362c07d0cf72f3c03cc2a100f10f6603e82a1176e01e69ff812b00f101f61ec8271004e014432285d707a201f21ecc02700a6002c15183d906bd197e01b80fa87b300ec1ec817715b10f663008603011a03ea057c03b0bfe180432f407d9f8230ba013c2a10536009c0578c0d1eea2eca013c02707b2303460b82a104d635e42ff85fd0c02180c020833307222ecc811807c8ce700fc07d465f85fa4fe21ecc2711819009e150829b004d073e1c98900821b17ac5ed859d077649bc1ee83931799009e01385fd0c06303460e8f7517662e1433d86712046015a005c2a10bce031c30185fd0fce0b0c1598e8101a604ac064800b0bfe428400a82a3021a2f7c5f98c0d0e4e0094118805b9cce19cc02d410d8316050c72081b082074d742eb40458bfa1804301804508ae117452d40458bfa180ca1f940080170a84151800b27fe180c00a86450bfa0a6c2eb80450b6e02ac08681cf02061f9a0e7c6450bae04342db80150036179c36281451c820b0c00a85fd0c062e4c7e081cf27f644ca0e7c5fd0c06325461191328207179c162404585420a6c00d821b27fe500c2f382c50bfa180c08787e6805b2d142bf895e80172e7c30085ff001601b41c88b8305424ffca01810f16fa0acc09580c3002a19142e485d724d62e941dc818502061a4c36483d909e6050c5d0400b97060a849ff9403021e2df402282b30c0617fc8508b870256030c00a801b0c8a2e5c0168ba90bae14c49358ba5030a040c34586790cbe2e145bd826d171a01cc0dd800b039e0bd41148b9926ba2e22a1fc45914fd40fe7e88fcf04f13e6621c8e449af3007c009903e999f058416f4ccb8b623e62661cccb1af208dc6614ccb846208cc6674cc583421422117c1a10a15089e1138ccb045e3312665c227046a08a46654f2d9e5a4182a1ec3eb181150ee26081a517cd50e61908542a86f0c942a144fb87ae13eaa1ac3e508b2100aa19c47f1c313bf61928efd1bed50c6192927ea1fb189c7404d7786d643f424a4ce584220922117c22f046a35da249c54b19c90cfe25a84b080130cfc0048492a85f0fcc2595241803a0fe46159241095550b6136828905c60644055542b87620eb418783671ff950a618f83b0a84f4ebca12c25505b94ebe9d78020971f147400e8259188a2e3c17183cd02c60e1aa11c25920d2024613c80b9012150860ee8274a83f0ac401e8614a83b192432284770a21506e188900ca8330f345bf541790b60f5c414540ba816296aa0ac47309b2141a8f7c5eb0bce0d2c8f754138c8a177aa08c57110cd503e2ff8603281b4bb454085751509502e1888a4aa7ef17f49fb5409868e113aa03cc7d0ac950161e583d30b35500e2fe86030fcd5006300860314a14ffe2fe86031d014ff63248645204202aa9fdc455184630729fcc3a306654fde30193f721aa18043018a4ca7ef180c52f53e18c8a175c7c893e10bce17b472d80ab07a211229fac0a70c8a396a9f9c3d30ac54fc62f385ed031a0624226502189be40829f7cb1308d220c29f6c46308ce21529f5c46308ce21629f4c56f16494f9e58e857116454f963229214a7c70d1c1b153e18bce17b40268051089d4f7e32285d707a20d8a9eec29d041a0922720c6490c8a39029edd26b0bad39068658e411c314f66233883ca7af192432281a90a214b761b592dca7ab11b42264f3f9e1e3cfc7f050798a46167230ac25904be07d20ffc61503fd3fde2d390791fed2fd63008bf4a7a70c24251838ea7a349a401053cf8c020b041628195264a404c09140fd985603f425553cd9cd643da9e5c25505c54f260f59052a7334c3c010526b87a64e626c5c37d217135ee0c9926a99af0fcc9a0422799ae362c1138d7aa78f11fc19953c58302060c68853c3876e0eec6da53c187d64efe31193bd822e113a9ddc6010c7a12dc32546db8c1e1b6c32853b987ca183c7b684d108ae1b6a6fcc4b50982059a05ac4c51bf100be01780b4a6874d0c17e800698df0fac637466b8cd61bda4a0c3e70a2e0c44299836b12814ede25e846b276b00fc20b4e8b9b420f947454fdf87d23f7a9d9c5a90b1912a631f84a905c54ebe0b182dea75b0f4c98053598a464d6250ac0c9142939e62b785ab0c1a39e29d5c5b118254ea65a2886908b62c92984c5f305814b3630f92d723b600825c5cb8b046608b46bb4b8b9af608946c54b73899e389436e92cd0c992db62e18b8b0b89261e4c38b731306263c2b78988930f2db44c389810aea25f24c3c5710af6261a5b6c5790afe16045b64b73a6122dcc2bb8b6ea61315cc2be8b76a6030a5c2e14bfd83220b6c5fe524f8922059a1dec2f9077a0ce2920c19302c9363615a8d8ca2c300cc29e81f693ab1fe426887f4851b3cf413681ca838b071414682188ee3031c7938120831f1dc4019809b1e0904be05e812e819b03340c740f9806203e2355c0bb0365) (q (ReplayFast.packedGroup 6 0xa499a82dca5a3135c9684eb98686188c1f58601064e0d5434380d7243a3ae4010532f8192059a957c0b721854a2632c903e9d6b187c1088eb4a4d711ec0a750f389ee43cc24a50378b4209e41e69036998708b46614cc9998608ac1128cc8a477007c1308267052241c28efc5470845472e2958bc2a343006c00781f4a2a7096413c50df87ae173284dc30b07193e3623d8f8ca0cb1964716504992da145c4b44c9383be324a81ed3ab26b2114481e503f8c76192a811d39d247e315c7f992889ff3044c8a94fc58b6201525cec5b517393efe18885329f37146c9574f778b62175c7bac64707613ba61588e4503d204740104ee1822e11dc90e8215056239a41fa834d089d39a601e8f6e9b7714941a685629af30d2c8204d299d862f8a688c1a90a1d325600e801301e52bfe8328c9508ce11a457f4cbfa7da4fba659c23b1f6532568328b3b20ca11945844c2f9b762d362e58dc4965b2cb42688b4c969f49dc5a7482d905a216c41b845710892aa600e8386905b30bc554882c985f118c86f4c239a2204b465f4c218be60b0a60ec0a50435305e31d93ad1dc130562b785150b9a34a42994c0d951215d45474bf3809e2e325efc63d09722f6e301864a97af17c46354bd384be3fcc5e54bcf8afe256a5e6c459234d2f260cc84ec978f09642d04bc386fa16825dec1d724752ede32383a69767061c06491de976318fc5fa4bad8be20b025d0c1e120a52e7e14b8fbe8f0303243c04b9987562bc425c83b0972f16fc2e283cd0b412e360df82b8827b04f40914b89850a41225c3c1c51f0209e25c1ceb904352df6148856696f71adc84d4b2f876e2cba5b7c51d0a812b9e2cb81fa95ab164c4eec38f071212e425649018ab215842fd46c9821639a43a746c58aae4de2344d1a118910a0611e8566849f0a04127467b9cd2042233ac421040d10b62af83e187a20d421dcc2f906710536025814c80bb08dc19c805d1db10ae67278f76838f06fc11d821a82070f2c9e94079847606da00bc55f052a0f4400b83510d4a040a00bc0170332062c954807908e6142203cc017033206540c5855f052a0f44027834307720ae42e383e100f20f8c2fc842d07e60fdc2d084510cea00840df8209056211441b3855f0b4a44cc74081c702921cfc1aa80fb0dbe43247fc899a8ceb0044191935d0b83018c1b24553856205fe01e80f480f3157c00b819503320d0c1dc82b907c20f4414a85c705ce064402c85a5066a013c0fe814318e211541a98bcb0b8205fc0df8fcf26ba177ca098647086e144c2c983a700f2078c98e81c70e7e1d0436687050aa5197e16b885c8aa7231432f84030812178c1f383110aa62b9a03cc1cd0ca6071c39f87410df21c1432f8537062201e232fd1cb0aa62b52329c7f105ae292a0e3c64f0c0e194a0bfc059002e06640c883b90abe0f4414a85c70b82050c1ab82b902fe071a2e0c4b31e32164c324934e838f016412585df26ba191475c417f802e0ee4173819902860d4c1ab82b9032a31c41f0817f002217020bfc55f07a20a5400b85c705720acc0c88195031605fc04c8059038e16842fd84510c06192400583b1011e1e7c061865f17062f7c60e8c1701663ba232fcb83025a2f7a0e3c01705ce071c2e0d35d05420ac484989a687c30fac9ea43b987c2157c14a83b889a7119c2348b10888f0a84a1043e1802e157c14a821f032a062c821804388f63f9200bc0590abe0f4402186a52552005c32285d507c2047c7e284471d723e2a21bc437085a17ea1f0c55f0d4a39142af8295043e17041ec806b0562410a1ecc3d9043d005e2af80430d4a005c5d393bb08a100960128cbd025a343a012c1331965005e14a855f00861a940128017077317041584025804a010c2af86a5052a005c10f40258abe010c35292a9004a065c0c684310bbe08f40a483b887b3170412543bb8eca2772118d017102d0096021855f052a1a94954823108a2177c11e802508f610e41dcce4520850bd61d884c701ed00961b28323004a006c61e80fb022a06740a44231a3da157c02186a507e604344424143823e0506311844c821b12ec99740438abe0a541e8804306a2040e18385a10b8d01f61f48d7680f329545298a5b0a2a18242a9405b898e0e9a021c55f052a0f442e385a1038e00961108017823e3912005c5e70542005c021940300160b140268b8303122eec02d93de8017005c0218b830542500c0058645004a08540818078804b18043018025207d01e6021836300b7010c00b82a127fe050c5c140578c8a175a021c04b001619242f385fd0c02180c2f682a101f2050409b814517ce30843f382c300861134227834703322eea022c3d10089014e2ff8603037e07da022d35d0abe007c1a8402795f22dba00bc6030c02002c0138017004b05dc32f4017802e19245f385fd0c060a847404017802e0a84118810d0542180c2fe87e705663a0409580170462009c0128045027205cc5f98bdf00b61c9a022c2a10c0617f474087e700a6052408b8c21008701149fb4027802e009415082a30cf602cc01380570cda1a2403c93ff046201f45e9810d17664ffc0d28042821b180c43940438c0617f43f382b327fe44cc2798bd7031a04d40d88bad02de010a03ec1431765010e3938bb0804f17f430182a12045005e36280b3054201f41ec826b1af2) (ReplayFast.packedGroup 6 0x3dfe02593a69daf0f2c9aa4b0b9d622c2a768c3d320b93a8e0078ed09cc312d48f54e0f89724cc2639c603202126ce31189b2981b4b2c9714095897e0252601c4bb22492fd62cd85a107a242ca548c0b715b12a3e8ce8a748e670fac071873302cd2a2601e8ea294f703cc07b803f1dd529c62538e6094cb0a442cb8c3e94af16dc1a49200948f03b406d8e26946f12fc9524a278cb2489a48ec293043d1ffe60191008ef714542b8845918191bc61888463279904be0978a91227229ec3bd86f109a2133c3ff8a648de304bc54886f10c5644e453d84f7025e2a4430393a28de304bc548913914f62474532845d09a21bc248ed13914f604bc548891d0ef61bc426787ff94e20b3451383f305ae31cc3ff491d825e2a443bd913914f6118c2348a570ffe31bc87246f1825e3b5a335c515172a15bc8ca8fbe825f1bc45448a37115a247489c8a7b0c1a19ac53292a908f22a3c2df85ab025e132c2678fa914e104be0978e0e8cd71bc4544860d123a44e453d84d1025e291c54785bf0b564ad47078745090212343798a570cd61ffa523d13914f613443788a890c1a22b47bf891d0caa26bc503884f148e2fd453886cd0dbe295c6d08e1707264e92378c6190de249e452b4e7589a24e92195c32b063a14f429080ed2375247648e925714c927d62d589f48de31bc431b8a64981b51246d04add80ce0204060477b8996181c097442386ca2d5c1b1412f825e108c3bd8a27059a0b2c54887ff15071954855477ba27204bc53d8423115a3d0452b8f1d24122a42211d13914f62a3c48e842315221dec5238a830ddb44ec3944423884612043788a568847108c3ff82cb1d52289a211ca8f0dda1cfc3a086cd0db2108a48ed13914f6117c22b891d0ffd2a0e8bf862d288e2a223bdca8f227229ec1eb8e75289e268a378d1391e8229ea376d13914f64ad492c8a888847123489c8a7b28b6295c22b83e51b42108c187833506b504be37887ff14ca04bc3768a910ef644e453d8463123b516c52b477ba2723cd453d46f1825e0b5ca268a908ddb19547eb412f94ca04bc541863715222a3c89c8a7b0ef61bb45448c0d0b560db4231846914ae1ffc19280d701ce315c29e46ed8c3e0d2c140c51b20820a042b1466b88ca13da140c29528ad04be5478a65025e15ec31b8a90825f29945478fe515120a040978a57227229ec5d38a4707ae19ac37886ed09f11bc689c8a7b0696187c1f5846d089e065c3bd86f9115a038c26287ff082e11a41878327062a036c56e8a910a7246ec71386bd039a3f3410a81ca825f088c547852f227229ec3bd891d07ae291c0979397275a0f4ca2b8f5721b20a2c4d1827704ea022c51b81f7003e509a097c2230de204bc76bc73b152104be1a584790ace0d8c0978dc08de344e43788a7a923b44e453d866b0de3119423187ff24b22a42335d13914f613d476b86f085032a3c7f28a8914ca187c48e834b27e6144c4d1866b28ba14cc14c830f28ae0a041af53f3a7e6381aa2ec5330a6a0c3c0e6945d28bf11b41ad545d9346295c7df8a4704f602344564fe58ade3f92a29c5ab1d8944e6285833d15213f962d58ec522ad142e89c84890c4e142c53290cf059a289c08b806b28a60522285d45328b6295c22c83e50c4e433c28580ff1fc9142e28584cb0db5516e07188aca8b30c5420b544f951e1604a27891ca8af0f4c2e1544f951e30342bd944ea2cf187c1a591668a17142c32b8a9105ae1ffc3ca88aca3370784a1c450b8a16466c548450b890e142a2e8c64f1cee1742a2ac34b0c3e0fac224450b8a161ffc16b8a9105963a3430e8a26a88f15ec8bb8a828a17511c244850b28a7069445654518c323a32a27cba11505513678e82cb144d512e18891a72893465429943a58c020e92a23c4c11159511699a86a905b9510ea2185a90b562a22a21d129151d2ddea218b770b5e2de2a21c5a90b562dd2a20c61f089d063e11d818ea87f065415b8adca84303947b7541d8a3216bc2a8540183c2414c84e802923e103f61be80fd07f603d401f8037200527fe2d489ff20194ffe2d0859b052217124fac9f50b994fee2d58c14a7b74f6c2ef53f98986105a9fbcb33212d4ef605f81b28107113c0638082a6c7056c7374b8385860b141498b82a66b0a4c110504583220bba330c36b0cc2162a7d6c03d26c53eae26591569d6f0ac407281b69993144c2f08eb70b39330e5e185f913a130f622e8acc97632eb42b24b9588ae469a5b6c6830b410bd66618cc881f30a5c0cc8fab02fa0f4c86282ed02b613bc3119045052e06647d5817d05da056c84c83d309de0b6c0ab80f9172a4cd432c903f1762180c2f5941d187a16848c782f5070d09fe10a82c481f30a5c0cc8fab02fa0bb40ad9099218a0f4c27782db02ae18fc07c85230b62404c2d0827f076200fc5fd82150c460a5c1e9844516d909fe311934104fe0e1c26b918f08ee4ef207cc29703323eac0be82ed02b6426431f8b9307a613bc0ab930120de180c300941d01f2030415293fe9f5712ec26090989b4717543254d2782823ffc08e8faa99c30f2c7d6416582ca05ac0c984aa99bf33841ca8cde97e333b469340238162008c6d18bf0a7df004400d80f4a7db03ac06c8e26a7ab0ec425c838f07554f4e11e821aa73b00dc0be505b8622416a8b2c0cb22c94de626f8508a69f)))) (q (q (ReplayFast.packedGroup 6 0x71c1aa8359031e051c3108169020d086607f93c5030a34d20b4cf05013617d47a98562820f063c019823b1e0a026c0e386210a8a0acc0a38cb300a6012c5c680c324d2155c0838169278635820b4c3b7078a36f2083cd471a9a107c10386b31cce04c4083410984762aac0df804b185208ec084909f25924c5486c85db130e3fcc019853b00a64cdc10d80a91fa20c9456d80a501924d0c98792c90bb60d6495780cb067e51cc6d44109837e012c5f083211fe604240698c10821304240df804b18522f84019823b24260d54a3b8217062e0c8410c85572592188409b806706b2014c1618b93214a1dcc9e8410984762aac0844127a10e4172084c033047606fc0258359026e484c310835528ee2f8418b8ff3042e0c8410c83250aae169496482b30256014c09380d302124f442e485450bee18f471d8c1728820da2093cf470c86339c0b44109809600cc0df823b24260d54a3b821717c20c5c19082191fe618841598545026e019c095835905862e4c6b48f210d62049c5da8c1b072a0f743638f311e4a0ee40848be886d31ac460d86b7072a0da45ea88e515fa238a35bc8cf11a23d04469436986d60e541b4893b175e1adc3934c0588b2118c4ad4bed831606c25f0c04b006608ec1aa8c29242651dc2ab92c90c420acc2a2813700ce04ac1ac8053037e07dc0708e691556513c16182f306260bf417f81691f1e2e4ca2087730d621adc0848be08d6f1a4c35b8339183104263938109180a107460347738c7a18ec6408c9717da322c20f862b0ee551de31081bf2116158c0fb85252841484e11d92131d9a3e046a1521384762aaa19fc50f067e13ba8f9c6b92592427a893c2d50f452b6e17e8321036a0e2210cc219079a2b6a10cc3cd04320e1a7a3cff301a23daa6b4c0cb01aa4a2c0fb4d63826e031c7938122985308ec5558c291f02353a614c35904762aac6b683551ac63d1c09b8d13083e04ac6b483b70066014c0df804b185243c686c8d4e98530acc61485450c42081c3598e67020e030c15c4f4784762aac0a38d4e9d2314440c68506982f305c0034757881e395a2c9c885113a09648e6889d110a1d5c6228e910b2609648f94e918b7a16d4a3d88ae8eaf164c442889d04b2148c16e91cd28f60bbc45782970536484c32a85dc8b27221444e82590eae43c416e82e50b2641a48a980b901562aa4294852328f622bc5ce8e910b3d2aa65e383cd1889164e44e888504b20b7417290f10eae164c5e38c4528f20f3445880ab155222bc5cb82d51e8e21cc0f088a89553221444e82590eae2eec9728085155251dc8934593839a227444282590a3a148c45488ab28f6183445785930b3e1694327873f0df23d142b88f1d1161164e291947b115e164c78e9213915622c4304947b115e221444e82590eae167c0da8c45115217e42948571193647340a582cd11363a440e68f450dee1bf493c82d51c4a1cc44398eb10c5a4e8c265845502c6484c45289d311453a4612c906917760ddc1c19423001e3a42a3dc8ab28f622ac2d588ab28fb51f42e7547f839a1e72a3ed2e30e3551ee44285770ade21cc0dc88a89e8f227444280550b4a148ca3d88b10af6181c7a3547ba8f2311412c82dd239a2b1aa3cc5fd178e09648ff861d21e212a47118c9a9d233a440538386a8ef0a7c8348097070a4e8c0b18c9a9553027404c8aa91d2151d690f8a92a8e7387c5b58b4908ae2ca2a38c52b04ae1672a37c1811a6d4b9612c8276983f11649724219809e008410d821907f64a2a3c2c3cd0f092e8e5d18c1f170951b626a8a5ea8d714a429591daa8d30e4c2c54bc18c022f02a33ce3f18a121fea3388830ae221faa33c5730afe23d2279cd6909e635b29e8c04b00624f4278cc15f09ca3c6201ac035066551961f9844ca8c7283450b879d14215186a309463102e1164404546388b6119c5575461900e2a6c2308aa680e304c4038545d9dda0ba2a2dc3131c1d513e2fd80cb0571513632c84bf0bbe0eb405c8faea74f4e9c8e08ff2a3cb0c448f28fbe9f5f0eb47d783a6a8930f3481a537b84ae14ac9bd525787e2495aa23c209048d50f612b852b039550762418eeea7e718342678650a7af1b3c74b45d387ae174a9dbc47b022e272c9db806b00360fdc89d933aa7a70fac23890b323b60bec20b4043822e010a9e6c3cd070d050e2708142a38f0bb414491c6a7830d2c85953a7a74e14f29dbc9cb006203ea849d09314754e9e62b81ed0a8547568e091d4a74707440ef80209dbf188c76f8e44a6ab0fac791533185ae1fca971ce251f854abe6a585cb1aa14a965b58465165149e63d382d7116149ae48f82d31001495e04580f2a4832864525522795b209ca90fc2d71001482648c82d30ff5480621a8c0f1e3147ae8d18a8682cb059425851db81ae039c0104c27821e309a8bfc60d283944ee30f926a8ceb0f0c33a51398c1e487a892c601287944761bc92409d47006c7514ce78c7e339a79bc47f1e6d2e8e1db8ba2a1b30a1c9e94dbb8c3e36ea03cc03300f104f60c4813c8ee304dc3b850b388e24f02855c48927ad41761448f28a023187c8ed474d879a1d323b0c04f0ec13f9632b911c98a312dc6284fd782ee4aba7e6c3eb276d302e31d85ef0bea16fc2b483d10c7a2bc49808006800318ec31e83d318162bc4003863505160cd400081990299) (q (ReplayFast.packedGroup 6 0x344674773801a1dca6a8c00d28d5352e00693d2951300345444d49801a513a6a3c00d2745351600691da9a6f00349d34c27801a309a5fac00d17e934d600691d4948f00345234d33801a5082695c00d27b50cae006832a9a4f00349074b6d801a2db268dc00d1d712f4e0068bd29a2b00347704d09801a3ba2680c00d22c933de006901a99eb00347134cf3801a4b6a677c00d27d933b60068d2699d300349684b9d801a2e7215cc00d05711e460068790973f00345cf4ce7801a50b266fc00d27f933060069426996700349d74c57801a315a656c00d2281325e00693f4816b003405a4c8b801a4b32640c00d1c81313e0068f6e988f00348114c3d801a4da2618c00d220930a6006931e97f700345fd4c1b801a4cb23c4c00d0f11306600691ba960b0034582480b801a202a603c00d24a12fc6006907697d300347f94be1801a4022101c00d04052f560068fbc977700347bc4bb5801a3f025d7c00d17752e4e0068c30971b00346274b5b801a2d6a5bdc00d17252cbe0068e5a8e4700343914aff801a38e2055c00d01550086006802095fb003470e4adb801a3882535c60320c924ee3418c4491cb0f9422c8e9e8ef70c443bd47a18c0640fa378c57b22b5178618886f10bc2178c7f585328eff481c87b476d811a09e23b5c36b1dcd1d8e1f292348ebf00344e88163190a0df416d8b6d0b3e2e4c03f8c328ebb4d2c05c82aa8cc70f4c33142f7801a056c63f80eb05ed1d6e8ca84028eb300341fd87a100411d562fd8683801a1a0a3a9c0d50e911d2e07586b28e93003497e4747801a074c40585290e4d1c9604092e48d8f1c9486f46b3801a39c463f825507f5061e0c3816f03551a4e18c93f88d170034075931c8cfb02fc14282ac8ceb085498141ad818e048a050d3230245027e66f8cac80a304b4660404f896a4a22026c30f06bd012e046827a801b027c02582cd001a1db40708758801b027c027804d25f2014467484830912028400680e10eba3d043ad404b809606b43bf405180a2013423d9384835b012c04f80e10ebd027e025809f05ae0b4c3b1877f27361daa04fc04b0eaa0b543a3874b27361d2204bc65917b5012e825833d0c6e02846fe81ad00960b2c3a9404b8c6e19d404f80970096123407087fe8cf7363468d4675867a18dc00645cd897a311a20fc4bd0a0d0ee628a856f0a650cfe25e943285ef0fec10cc25f05c5081e19284811d1a191c7834205a8d217320e7cdf11bbe16246d341c78a4206fc29f4015803a00545ad82b0831f11dc66241698b96370a085cf7104e904263bc946d14d5041e25a84bd07f901e632286490a0d00ae0c284210cf619d2004c169037e08ec0859337021203fc555802b020e427c9be916121b24c5400491f3031e01e45e581c71b5a2ddc3158d4c838f08ec555810b037e43c20c7c1eb130e353a0b4c10b15b505166088276821700ac0df823b020e107c01980d50012012c0108053868a0d6a015c009021203fc083833f06b5002611d803300a606fc0258357028a051c0c78f050136071c31081690012176c78e90cb0aae1b14469840d091d0026019823b037e014c0838aab028a063c782809b038e0d5c0a3862102d240040db80ad013a3c9c38c800909e2392c08581cf0b4a158c29283891a96352467a802b1a89042e310804b0a464b94393810b27a1073e08480ff047600cc0a28f050136071c0c786211556051c161809d26023542085cb0504050026019823b020e2aac0a2818f1e0a026c0e38357028e188408480ff058640040db8545013a0acc7938719009609dc0e782071ee2081416d93010ac6149471380c300124f541c44009a8de002420c810b0d921a4c5bd8df2801313b469b8d65001235ca103c6151e1508169808db4839f05140a380330476041c555818f1e0a026c0e383570c42042438c8545015a02741598f27009616942b185230a4a389c1dc93d50712030c102841909da351c2108d67169a357c59786af1e6219e43638b85039e3402102c205040e1acc73390311a6508166d78db3040a19f43498b85206233ca102c205092213ac10c810b0d1619e45c28cf6840b081417b8db0840f0f1410343db8c46113c82885f711a500ae01583b5072a0f6c7b9807a91a74b149cc482d95fe20b2084c109026e0424083823b037e239446990d9213e4cdc98a92c91556051468a8d13130e2f2c5bb862b1b51234e11d8aab11a624ec7c08d0891a72bf40df823b020e107c084803300963b34469947695fb2bf4083855f06b52bf60a2810891cb04240a288e495b708ec0df90d9262a176a49dc621058523960848107047606fc019804b06b64d742ed8fcf083e234e1a28f6e91a3182c61e48cf87ba508243acf7104ed1c9e31e85fb07f70fec3934773a2ca44ea393c3f900411ade35b8abb05aa24b235bc2cd0592260a358c46312a9135e26b82c905aa230a26bc875059a220a084c109031e00cc11d8f050136071c310814700a606fc02580c71ac600841a581692379107e01981f70a3645821eec30909ad0da66768bf106d233ba1dcc0c91c4d0da61cc8d2a867f063c019823b1e0a026c0e38621028e014c0df8559068a0b0c78993d08213051c6598d08820f08ec019805300960d540848cb3028e063c782809b038e18840b48b8d020e031c6844107806608ec0848f050136) (ReplayFast.packedGroup 6 0x1ecc3108ccb05ae1fec00c87ee91c70a8486548d789822e3470c45cd8cb2173419f8a7b0cc920ee2db83490acd1ece9c6848923f201ac8688ce506920a945da8be302911eb667180aa8f5308443108f47058a2eb416046db8db61ea43d682d710751eb631586db0f521eb43d9862104223e247a383e9058a0b0474d88e3019a028c46b47ad9ef23e223d4c6db0f521eb416b87aa8f5b3de470d47a98db61ecc310821108ba0b5c5198f070f4e3d1c16082c51d3603343d480a30f593c1e1088f790fe61fdc31e8621148e4f3a74fc36718a12d561f68b548f6710a4310821123f21ecc7a382c5175b06549c682ec8db71b6c21447b388521b6c10882d70fea1ecc3fc46dba5a60844310806b27224f74672824705420a9440591f90db60a8444246db8c421b6c7fc80031ae602aa36dc2ed02260b12214c627175a261c36d8e9f08512f56236806b2166038c63780d701ce272c1a3834300420e4c5ea820904913a7e2bd857125da503c7b9811708f601ac0728f071d3e0d0c1ed4bad8db610a47de90d90afe15ec5d68b309f7b10a42bf857b175a2cc436d8f8f8696188c08b8c0388f644ec8b1905107e6158c84c8d8e975b2eb436dc4290ae215ec36d8f730db610a42bd857118051b6e36d84290af63e3c2bf8b309f1f189c36d84290af615fc7ac80e111013dbe00483648db71b6c7f94e678c423faa0b5c0c902d528ce31083e88db71b6c5198e670db710a42b8857b0db63dbc7b9c2d710cd3dbe21485710af61b6c601c8f301c24bb236dc4290afe15ec36d8881085215fc2bd8f6f16630b5c3e747b38c420b1407f93b88db71b6c2148b310af60b5c3d94b319ef210a42bd921e8db74b4c1088621085215ec0359391048e202c457862104224e44969806b048e202c214857b01c62964108806b19ca3f04310939125a6091c6a382ab013a026427686270cb6181c07194730db6000c90d8523180603fc9b88565066a1694327873f0e821b3436c8e97211e2cc236dc06b0422091c310939125a6202c51c44298c4e10a436d8f731f1e261c7de91bb88e601ac4e581a903424594106921ca2cb11cc0559161868e43428adc1a9173d4506239806b034a272a7c7cf730db610a423990d910c243dc7c74f738aea3dcc32f86db0852189c7b98473130e15d4311811700d618ac54086a10c0603947838e9f17d60f6a7b9c4290db643642c084731ee5441608e83da9ee73dcc87bc34b0c4608449698ee725764b5c291939522f60084a2b806305160d840208244a1e3136490c50d9822e44ec1a585f922c64dc427084df042e02ac03393a09e0f01ac74f8d3291df01ac9c88247057200845f583608db73c1c36d88eea16b14a42cd507781ba008236dc5750db63c1c476505d85ae1eba825c06919c9408e25a8510a013118422c882e9e430b5c41e4e679e42408a36dcf072012399a1f4c4d507d20b1407f86daa0770c546a25009885240248118ff2a0630cd407f84269fd70b047f582c4a0474b4c108862100d64e4467282471a8e3f04155901ba5d234427e0c6211f814026783900894f712d431e860108fe3bbc53d80c924d2148c78150099e423fce1088621058a47e47f5c19503593c8696982110c4201ac1238f212722202c84b4fc185120a2c5d84f218c7a18041f680d715113c1e7838f211f7a03845424f218aea197c2ba80e115013c1e7e08f071e413f062c08f071ee63dbe31380e11eb13c1e7bc91a3085228ce0d282110c424b4c244806b0292091c06f80d3022633d401082c126e215940e0829714660d245dc80ab0a12056c974442988523dbc78380e11f7b0b5c4304f8f85b226027bcc62101c20054158821116b60b04162901126793dbe54284299e0e10a47b78f788f1f13447ed86cd0f1d3de62c080e11ee70b5c3e44f6f9e0e10a4070857505622d6c969865e975b0844808862123de3b9c1a592bb0bea148c2938bad275a4c048988e6500c6091c15c835e96ab180431e803d16a928ce10892d300d633947b78246885310a45194f6f9d860a2415580d31a8d10a63138f590aea3c1c313862b0c522a048d18621042247e4969806b1ff2487416282e50cb6339412380ff021e351c1558003013a148c27693710aca300c19a85a50212193c3a086d9085229827a3c2b103c6180c31f862104220b14063874919ea2fac9b84f25823a202a783ce671e4a084431092d305ae22a478387ae9e1718842b28f0b26e13c96477857511d93c8616a89809e170d242e14f0780d603941628e9f021e0082774d325267d3b9e10892949dc30ac475ccbf306bd3a7e10481d3048d39a639182b09ccf23bc2c0887c981334046044e5b9016390e1fa8cf29c83032407a4e3b86f62eda71cc385178d389e2d490de9c4303ac64d8157127538760ad8ef30e9606647764dfd88d64d526f9c4d928c936f632c8db5897e14426d9c3850b3536c604684c702f91c862d487209b5f12fc5ed4da78b7616f40554d738b7640ec1e48c12992b32549374d67807207da697c19305bd32be37b8701254521d61f58cf2872f0a6414f80aa8727026c72143698496092424e88748357027405381aa813f0da4096809f072e0e4c1cc8cae99d733ac0968d2e9acb09d413c8d6181720ab26afc08f0755003600690b487b700341ed4727801a1c9a1fdc00d07f5234e00688d2919f))) (q (ReplayFast.packedGroup 6 0x368c7da864f0e7e1d0436686d9080a109c4a4502580120d7a7f9c6211fe615927dec2150c423ef42b14f53842a0d146994f0782720d8a56ac42909ca00d40a68b110c0e189c9268ad522663b8626889b09cbb4514268852326b216c42ed8563066a3a2c187831123ba3ddc1368884979f0f942688621085222747fc82c3179e03fc2d292f09caf397439f4d2f9e0e176a100c5b70692080484d85629a2312ac32485fa979f40942ed4b2b979e2caa601cadd000508062db820095bb30c40558baf15b92f3e2bf895892030d141fe8900962310ac56ac65907be16dc2eb442b88561b6c2bf92df16211b6e4a4845d129910d6423904c885747ec22c8463179d0f7e32c84891a22175c66286da829b18841a5811721b2300a01ac4e50c4210a431383df006a0534054809d0b6e3df41a4883b192e35cc2ed85630bf214947a9848f086a43f472293730562421c0648a88829b0f7c313814d091e395c10a803509ca18842148f531d02180c56a804509ce447c39343c1832e0b0a0a6c34b1cae085401a83df09ca1884214814d0ac616c487e860326a6426427580991a5e0f047c38ee111a63c149a1835e87830d2c3108563042a0f0478388d30856447a0a6ce57006a139431084290bf217d42f585250aae176c74d814d03320ac45d791a11511053601a814d1c89409616e8baf1cf9395e01a83df1cae2f2474284ec9caf18841a59371029a0b1215bd02506bd05361a5811d086a447c67a403587be139431084290c4e0adc24780350b6e0d2441d8f530ac500d61ef8627056e123c21484e50c423a6c3018035042a3d4c0a68ad5008a0d8c1ad911f1e0a1c9c76180bd26863c1c7278e5695ab180c31084291ef6158c1a2926927a22b54010405f8c060a9c02f8ed1a4d200820a6cf53042a180c310863f029a01141b1835b1c9e4f420a6cf530c42158c2ed8345029a507c9ac414d8c0618fc2fd814d1da249420a6c2df05ba034473e83fd02c22eba01ac4290c4205342dc9187006a3b0c9954ee180223b8201ac42907be189c15b8e9b029a13942478603006a188431f8ee89f2b095413a405f80be2b5601f8364806b16e43108ccb0bf217d4292855506c60d6c88f8719006a33d478280bd0bbe191c1d6911b15aa058c0668f0d27610536214862119963a6c27282b707be189c24785650bb605341628527035a3e1c08c8ee119e9053631085650bf2176c665860323de0b9c1728ed1029a2ebc1b28fc7265e058c01f8cf49ea715642ab8363223e176c05e8f049dc307a401b92ee89fb0b9427e4cf782c20b9c16f44fd85ce02aa15bc42907be1394310834b22620adc27e80a9014e0d3c2db883b1ae646241ea82ed0bb6149c292917b1c3633d47aa85d71a12191c67b9201010e3e549774cf7871a0c8c8db44fd89fa10a41a58e9b1dc2155c10a860309ca0adc10b85b11ea617dc469913119ed3d4e301935322624ac463982ed01564d0c00385531d660e2a770c6030c420d2c10a821722623dec6dd917d004217e495880ab00be3b82783c3c128261b1227ec42909ca0adc1a586210ace4dc42dc85f925624e0a15bc34b0c4213f41a785b7107635cc1ea85db0a4e149470d8e3f1eaa0adc68444fd8c7e0d2c89890fd0c0646f427e8215004233de075855289fb0d2c898856726e216e42fc8cf5256202ac02f803f06bd0f7e2728621085219647a991630b6e16e42d88e9b0c060f7c67b80450aae3c1c27e920f26e64aec8ea84dd211d4756214862109ca3d4c8b18e9b07be33dc2ab85b70b72011478384fd0b62196490793732576180c8ea86c4a41f180c8c84cf787be10a48b185b90c42483c9b982c087bf3a6c301842922c616e42db86590c4233dc90c855707be38dc321925087bf10a42728f5322c63a6c1ef921924de011432c85b70b7216c42818f2925762f6a8ead1d505854aee31e9343000e0d7c38c8c24a4df155c32c85b70b7233dc30186210c7e494693485528407004c10152198852458c74d86590b6e16e467b92138c4244d689a8552a41f10a42728f530c4241de8f782e720ed47be16380cd05bd0f7e2dc85b7146614248f783df173e47ce02293b09e0f3d4c64087b306c60d6c88f803500da0bf478282ff01324ba487384b51e0d47be51991db86c6447c78251d58142033c04c83fd00260bfc782835e827b14342838f29027a0afa8b1d13d0851423e05082c2a0ef06b41624f53869611cc1b1835b1902447c3d9803500da3c141fa8dbb013602f47a98cf2a0a314947bc504ba6e23fce2938fbd8a4a34ca7bcc0f120ed3dce1f78d449e8f149c2928d449e0f196427780ab0a22069c0b24d6784ea359c13b4ed185ce2ebc0014e9b89ca43f270dc5f90ab2114a70cc1a10291291e30083eb148e157c2ab9441023e4d4c7ab4a4787d6461c0cc909905da12dc90d90eb276a291c08e80f2975b08546dd83eb023a00848a393b4888b11142b34a338cb242342ef47b38cb2289c6958dbc8f53191c2ec45cd8bf211049b844e58852173410892bb107616e43d484e50156349c82544e589c2139476847a99dce17e4108883b069644c49588c8b1a4e018c122804106bd1b6e2dc80aa8b9b10a436d862104221ea49c687b3107628cc22a88d70b9a29ee53d87f308c2293253dc45908ce1fd2519c4290db6238c3d4888508521ea436d88e30422) (q (ReplayFast.packedGroup 6 0x38453b44458f3210ac40e842b0cbe111497087990fca3c823ccc42b088a4b843cc865f0c1210ac43f80e11dc2298243fc65f0fca10ac46f47e587ca134430488e51e861d0436591390daa477a3ccca5301c2236236cd39b111111162158201006a10a436c8799088a3e7a3ccc7990db210ac10087e5234618fc30182b12736078c0e98b5b1077000c29488d28fcb1f9440ec2d7105d1f9616b863f040200d421487fb0c060ac49cd92c103c6074c2a9884911a6188c0b1811d05c60b147418fcf0bb51e6636c8201006a1114214478390a6118c41746d988561b6416b881c8db30804214806b27ba09fa32fc42b006a2a0432f80e111d91b5e18a8c188ce7465429b442b885615c41008035237e4e6c16b87e48aaf0b5c41844e587f612ca215c62b006a15c421588e901c229e2215c42b085200d41008445093e038427245558d4a2fd2272c571006a298c2688f34893f15c4100803511564e6c44944458c46045c5ea847b243a363c7fc820921a231e41a38343007e13f41998d0119c640e43af8822885715c401a842b01c228d2215c571006a232a212c0a3096e28546078783029109fe035847b13963ca46c74201806a080413f82d504021092207c4b50c95080601a840f006a10a41008627287621fa100c035040209fc01a840f04030b541008425806a1094070887c840300d47178571006a15fc21282b101d2475c4a88f410401109e5d785de884b10945408579123110962b8857f1235103e2b8857f080b0b5c3e5427f85ae09fa1efc46312a10cd600f801303e90b1e06682be84ff1f242bc885c84672cd45a542018c4e15c40164165a76a03ca05dc233046e331a050d18f01ee12ec75181550f3d017e0b280c90961016604c8798808b16c42eb4035806a01140748045006a1394214805901e2037467a862100ce028402f80bb0696517a050c05f069611b4892834f26860d6a02fc4e7067e19942db913c80b3011401a842901e2037467a80590c7616c424f40598852139401a804500be02ec31080f101ba33d403380a11e0a0d7c57880588143188401a804501e2037467a805f0c020264761863f21d60f04050827e80b31804782836506be10342fd8f7b00b20c9a05dc62101e2037467a80670c020c5418f840f1ef240f492585fb180e08543208ec30bbe3c14658405f806a180427286210852017c05d8067081a104c20885fb0c763df40038af1080a0e2a02fc045006a139431084290176019c100863b26b216c49d58ccb207a176c33a83dd042e0c7c7bb826d00bd080601a9455017601142728621085203c4100840f15fa0d9410a8d63058d080603386011d7617ec100936c81770114030803480cf180431e83ed0bf501862939050808b00d421480bb1d3610940228199084e10ac2224045806a3a6c241842909ca02ec19a8061042a011481d835a80c300d474d806700c10c9e658869a80cf10a401a8e9b066a155403381132435019e2148e9b006a109419a85b707be16c42dc84830c02188405582ed00ce18fc601946706ca17ec711832715fa0b8c12a888480c301849b880d719e90cd62418f7b1e8e0cd424fc675078111163108f470ac9109601a8e9b090610a427280bb084a16dc222811323e6447c1ad93b1268608542ab83c0888b10a4272803501763a6c21285b70b72120c30080ab00ce0d8c1b2804523e60c9c9a19309184d01862418061064e0d82212ce9b006a1094215c62108563d1c2b1442b842a0d146a244258c42159416380e7021e33d2202c35f0e320ec21e0c60115fa3daa19ac32700620d9205dc34b27820fac2369441241a047c19a85b70b7202ac94e80bb067e291a19ac3eb08da48341a59441175a111201ac429006a053419a83c1080a066421284278b6e2b52212c405033210941a48fbd1075109621382171fe5101631082c30582065c10b8f53084e16dc7de43c1866a10a401a814d080a085c1e08199084a16dc21344258852101410b8335078200d40cc814d0c424dcc213809d06920f2c89e856309ce2cbc2fc92710c8e12c40b18cf500c219cc1af43c1880a085c19a8429006a053431084250b6e0f04213442589ca10a401a814d0c0e101410a83350996188436c809d014e0d241e5913d1ae6176c2b1842b09ce3d542fc8525165e191c258849f228a49349be83e501fe303c21286d70d9a32cc030835f061e3684450449fa61a127a36cc4e5085200d40a68607080a085410b83350c42189c213818d032644f42eb842b0c8e1b648959145249a44cc72e8bce8db34e740698cf51e2a0082202c335085200d40a6883b080a066436c8ad58b72109a36cc335080a0664214883b006a05342ed8289084d127e2928ea301be33d2202c42910760cd401a814d080a16e4742842789da13bc0558659091206a481144058c422ec219ac429006a188456a8335042e08547a98fbd0b6e155c20284270c06019c76182b106be18fc6a444278c4200d456a8335042e10a4272814d1ea63ef42db84050c0e1694327873f0d9a155c10a80e10c062c4427e80e50e4e109ca1a88c4884f2cac16a8e971291101616181130156019c7834335885200d456a860309ca053458886070c42332c41d82c1058a4e447f980ff032a16942dc82ed20962f8c31f82b1066a0d142aa8067057604e473483fd07c60d94387849f061e) (ReplayFast.packedGroup 6 0xcac588868b0f3206e475180c7003a06e41c680c30f62181c31382a103c233c4416848f09ce457418782b30212092c4748d2d1c0634f41aa81810ca237ec39f86c90d9a368499847b18542176ca0083d107a644c23ccc001029a311c0638bad0c4e23bc2478799029a000491f8c47003a2c4400787b10a3a42745a58c3d05ce1554034823f173a176a5a5d09d091e2d2c99986a5213a4ccc28e848f247e311c19580cb270e0d8c13080690476167415f85b3173a2f2408690348f630534000923f188e0074588868b11de00040a68c47003a189c1958b111d46139c1c68799175a123c416800f0212194c7018e09072a340c01787b091df2c44000814d188e0074007923f0c4e0cac3118bb111dd2f3e2ff863b0a3a4c3a5d8c5ff0c7e000c28e8cac91df188c623811d058a39140078edf07ee48fc79488ef04c20bb476193732562005c04985d70c8e05f25d6cb11000205345ccc0d3188d2c463cc814d0c4e00041958b1122ba0a840dc8b2b83c22cac13d4b4b8a7a150c1b285f1271d2c46000814d18962212477ce451dbe3c323ccc001029a311c007923f0c4e0cac2ff90010c42414c28d8a5704223b9c3938825206a41041a98a3511de3ba22aac42306c602742aa44019fa24c542ce414d800210043cc81ef03b629ac00e8c1b02991ec6049809d08450a16131828521e905362008001029a2c4416b87a30af21ec23ccc001029a150c194853f0f3210aa588cb1103de076c100853d062e313a588c53f01ca0802535cbe912b7315c29e4401880243f2214c1571a6d100653580e3029a0004214895b08012c062d9903492b72f2c187895b1621100653580010c4e0cac0a68b0108522d2c69b801d1d4607b44ad914522664934100810907ca14f41878e9908012d2e001905712192cde31185ff0c7614745e5930f1a6a17ec194931b1f26335c1e6859c9603189c5a58e8094d7189c5358e8095ab04745c144a184364c542504a6b800229ac46cc32511b129ae0a68b010852256e4ad8a6b08ba2b524adc46308b22cdc2bc895a88530534214800096af06644114b4b800205342a1853f0652080259ac47b28112cae56c80b926ad2c06580830f000205342148b118c4e4514899924d160747a42044b018002221469b810f029a10ac29e4ad5962615e44a64a6b960615e44a44a4782260b9c15f48ed8c4e44cc770924c840310ac0878c56829b188431380010bfe146c800832920a623b40ed8727062e2bfc0a6882514ae49b4100848f105a146c31085ff0aad08061a58201211644c484c934291db43f40a6c00120020c5c829814d0863035457f414d8002146c0a6843101a634d431588ec946b190465885de91db0004800862120a6209435088ed2515285631085b9042e1592476c00120020ca452b851b20a618840f88f93038e19d49ac85b900060b146949308886318ac218482586aa00248204431800218842ff851b086234d40a690530d1f043c16280090aaf1a849344431800249b49fb9052829b00040a690010652146c31085ff08aa0d4c82082150e4e0cbe3138607226604244d8402b8d1e1a7401586a286570c848bb8acf28722f2c2f8851f104a45741978c47148e23b402d832b06ca0d6c11d93930d490cae190917728722f2c412832f22ba2b3c28f8a4711da016c1958c47146a17e42ff848f142a10c489890730aad10c6578843102b1291e1d593d507620f348a34a35959e147c2f89439064201ac63c9103272211ec11c842d0bb5209656785210a3e0c845e5943922ee20940f781eb146a1a2c4764a3587564f547aa918291db023c79e9356904b23b456785f10bea17e41908bcb287245dc2ff8b83104a28541b2835b0e322e6250aca15091d20961958824942b2b3c28f85f10bea17e42ff811d08723dfc88148ed959e147c2f885f50bf20c84a1c85ff11da0d9400493911efd23b6567943922ee10ac23d8acf0a42147c8bb8321021e04fc010910300721a941d548e9a2ea0a840f082750a3a4df412182db1ee1209606380f3007a2092472c49d04ed236618e853d0a423512412c5430a7e0cc462b4799818e315a215c5f10855155e31182c31dbe3f1c9b9442b858a0b0c0e3933688534cec0e3921c867f027405381b08403146c31085ff25164c3c5f985cd058900d674392688003000401a85570f32080201ac001006a15c410080ef01c646fa100c001085608042148557097a196419f847f1d2206ac69390ca8aaf10a401a8201085604f68dd88de8003000409e8429085650ec10088e31d5904f600084290856080401a813d11be417224fd00927b22c0209ec2d70856080400091bb0f5d0006214842b0cb200d42b8849f287613044748001027a0ac43d081cd002a155c16b88252106219209ec035085210ac24f943b11b100564728b0308c220c2000c429006a0804215849f11d21304a1d8659227a177c14588d90c060054158904f205e08e4000813c91d3130432c8473217634ac28348e78c7e29aa472c46708b220fa46fc6590912434463c8b5707a2175a46cc571237d0e8632c913d07425132465c00906c121fe4e0939b1469207635292528fcb3a1c987465f9c9e2fac1af4445890640ec775442b8cbe1114215905d0f3303bc8d1465f888a038c222842b01d222a2222c42b088a3e7c21584450cbe10ac22288e68cbf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a8c45743bd81862692140d3eb162a11a441a427f949204bc1b58a7283cf188c2ff863b213a2f2c5e7923f0571075608b802b0c4600042ff827f03ce07548dd806b08f605246808c71166a063427593530a760d9213fc1170056188c06180010bfe189c8dd806b08f633c412381490cb6083405f827f23223fe40bc81b083e3146c77341c7a0a604f691f81e7004100ae000802b027a071c192847f0a862f5c1b280091ac60b120e3c4bd2862000209ec3df018604f42aa80c3027a0f7c476413d8186000409e905303de076c535828107be0ef42c081f10a3614f418b8621104a45dc0e3849520a6076c2ff851b0a7a18ec6a444958c42076c2ff851b03de1c9c1c684951df21a6a24ac1db0a3618842ff8d48877b0004061813d20a607bc0ed82810a3614f431085ff0e4e0c3c1ef93c90a8a14bc1de82d90fd10ef6303896f12aa160c0f8896307ce418438484d50d963bec74586dd077a12521efc13d00020ac40f781db01aa29aa197c321146e2f2c195caf106b504f616a80c3027a23ba0f8c1f1129211843e041f188b2119c197413d827a43f20e3c0010c4200ac06181c70c761904321832b0d41071e000851b0c4217fc934413d8a1a00ac24480010a36188406185ff027a34d4315868e827b400418b804122ee146c31085ff03e2071c33a813d07be41041608c0b2636156c8ad83870946143a286d05300010cae195850c87bf188410a86751e160a5c160402b818600ac1ef88f30f1d15562c0857910cd04de09b92f887bf1554000878f03d600ac06186b107bd219e16c886687bf0004061802b0f1e15541ef8009146a262c2ba897512a23d044af478f818600ac8a688ee8d631604218c579141d0f7e061802b000210c422a83df064a0d921efc78f0d6215d41ef89748d631ac44bc478f8b0215e45b28463164510c63c78431018600ac479c0e901de295c2c0857911e5295e061802b11db0b5c47647df8a82147c2908f788f1f000421890fd064a18a624183648863030c3ef84310c521e3c00081eb05523ed2476c7cb0aea1f3a3c7c001086218a40f780c30056076c4768a6b0c7614743c480d50f1d23b647680c3005610c400086290fbe28d43c7c607131615d43e5897512a21e3c4af498b9316255251ac1ef03b6188c162811d14d523b6061802b11da10c4000862903d6475c07088970aea16a44ba89511ea2257a4c5c9791e82258a314c62921f923be48d8575123d23b6477898a8c531f7c314921d11d908060f682010a7910c6158843091df15d44c24431a1fa10c4000802b0bfe15042fc85f50be22e0c09c83648fbf00ac2aa81bf266e000431388ef0fbe2fa406a802b0aaa06fc99b8627000223bc3ef8be91fa20b74069889c91df00ac7e88555037e086c05493370c4e0d941af88ef05ba28d47cc86da946b00040f5890d81c22222477c02b0c4e0004477835108f63a02477c01d002629aa474c21b050e09d22aac2b10aaa43f23efc21b17d202a49c086db891e108a2aac0010a8610c6000802b065208041e0c53f000100ae000926d00550cbe42185810f8500ae31080c300020f04194802b065e3c141aa882501360274845909d0b850cbe313800101860a04015848f065e146c31085ff0d423ba431080010a3617fc1e08329062e085406182810c4e00ac247832f0d423b42015c0c300020a0419783c10a36188401588250a7d0cbe70f85810177301436d402b80020f0418b80c30c4200ac05d832f27222bfa197c00101860a0431488ec81771884820851b0aca0d2484e9301230d00ae00083c106520c5c28d86210bfe0854010855700020f0410a835300564f2431080010a3617fc1e083290e4e030c140832e805700041e08329062e0854015843103e100ae00083c106520c5c01085ff0a360acc06182810c421c9c273812b0a8a043c0158f6b01a242741588e6f121a139c08480ba87ef4c0416043c1a0020002140c51b0c420d2c820821506622fa45e7828122610cc6812854086570d4c140414d8a360cc41e0413d8a3618840e3867507a24102061c00101863bf409e8d37001e00740a680d91cd207ac5d5414d818604f447186271d02030c000913d027a34dc00e832b07ee0f84244835b061e238c32c8efd0c5605348a2432b8002030c09e8d3711c61884829851b279200042ff86270c563a04244868e827b00042aa8c4b0002030c2aa8c47219619647c8832b027a0a9489e8efd0fbe42742d98b9d0472046415f8b9f0332402c07b47dfa27a19642ff8f97079a4c4c837888487ef196423983f7179e04740a0879989be3e5a195c2a5188e188452b8211065602aa2aac00111d2030c89e90cb0cb23e4415390390a3a02f47c3909d0f3218ec3c4855508aa2f2c18b81db1a660c3c00080c30cb23bf43ef86cd08120b5416b87c091d3000406190cb0cb23e4415380bd1d1e1e642ff90010c42414c28d8329062e076c57f87270f624ba4286864324d11ec6239929c8f330004061913d0cb23e448658627054e3a3c7aa8f87017a1e6481c851d213a2b3c59b855509123a023ccc65922ee40043109053008a0ca418b8b3303e24d340e38a3520824a2c1a58353020e1442364c3eb08d6050a195c119058905363ef86cd264d030e000814d188e030c06d8b10830349fc23684b716ae1132061c001029a311c00e923f0c4e) (ReplayFast.packedGroup 6 0xbbc0e88269049240e461e855d0abe007475c410d85422e840f0862a81432eac1fb82a10bb6177c323804d03f6238c313938d0b6e02ac050810b03a204342168455180e01ac11d882d20220ccc92e410d82aa0fec258810d23a20e2417e818d003a0d7c035879e81430fdc15085db0b6e4e34055804d03f6238c3138153014228d422a8c0700d620b41a58b5705bd028602683f70542176c2db938d015607ec359838f031a47441c482fd06be01ac0504a35885a000467891788c57090c3548274871f12ec1d482a1271602aa0fdc087192501361fb8001009a026c04c809d0546109c2ed864705de18ac86e808504f609dc1d883ad038207ec1898cc1071d18ae51a83f7273618aa603c36306ca0d14199462b913a01341fb80990546026c2ed83690002169417782dd049a301c0e6862a980f01341fb82a323c51e6e68e857e809b28d4000804d07ee0a842ed85b7180e0a8422381dd0f35301e1fb82a10bb616dc1b48baa8a1b3e7454e404d87ee28d41b4804c82bf0a840af844686d32e848cd88f2809b0fdc51a939b0099042e0858242809b0134433415f8d520774286404d87ee28d4150836911ca0934035939f0002057c0e6804d0b4a18ae3139107236628648728ee5254513960b084e4809b057c1fb8a35009a0a841b488e504a202ac035939f0f5243e43158389075210b60e680010c4e441c8d98a1921ca3d348ce415f87ee057c51a43a982c235ec25743a382c212c21b4c3f7009a28d415085db269e28d41fb91ed0c8e0134035939f271a02ac1d191cd1af609bc71f83ac809b0fdc51a804d00d60a841b443a387ee057e1508cf0809b0fdc51a806b273e2eac51a8c07271a02ac315806b07ee0a8412281cd00024e7c0af85db0c4e441c8d990e5233a09241d4855f0099057e1fb91ed0542176c607808b00d609140e88647223a351c0af83a306be10b4124424582160912607c2a104f609dc0e89148980f0fdc51a806b273e434c5d54c058342143a0aec2dd05be09440ae80aa9807187c6bd91cd04aa2b6c2298195185a0b7a5f1c34b165704546bd90a491fb0a9403483d987b209222bfc0010afd0fde47e83f7165603ac61481db14d6007460d4b2d965a133c89b4b2b91fa17fc1fb910d132523f659588fd17a92eb623d930696570fdca1d8b2a8f070c4c02d8e0f15e20d7a1fbc783175a2f8c19283f711b2219a5f1c8fd175a2eac0748bd580020b3416b9016979f40e46714bab80022eaa40ecba709860c7c40e92d88aff189c2bf4bad8f06222400088fd175a22125d8c0c91cdd2eb651b82b1007a029414e81d30e1e51149978163049201ac07a4baba20e15c48b84783911223f4000862724e628dc15880a51dda4cbc5d585710f061ada5d5c2d511fd15fe35b80010ae215fc47f478383de076c387816314d5134e26987828107187c1a5846d07d6020a5adc5b71719295e5ad82b09317038459b48fd8002262c47e8a5716292cde00092ca9317262c59b943b10cd2d9607080eb1a02020a47ec98b0b0623f48009053062e306a5abc199032a112a5a5c5db1f02159a59bc98b1657000c0008b15859a26a247ec2cd11f9262e51a898b0002295c4444b118c3e0d2c96b8e6f185a5104252844a94af0ac451b870f019216e41079151101528de15889f3208a1c3a4f9c9f3056128d60008a0f8c4e135a0bfc2b1234205fa4c5c00121dd25be01e81f8925f187c6bc48fd800226d42bf88fc86570c7c96c8eef065523fe166892e91e70a84595915c91cb239413a48ef8f3647c23f4c4cb1d3d05963f4816491db16dc2ed48e9859a407a43ac60110e91fa60b187e890cf00048bc47e9897a0fb40518c9509611f7e01f80f48f1f0794829470985ba1c3c0c8928482bf0fec0af8c2a8d630b5c407468f8c0618fc15881d303c6035467a8c088c5333d42b24583800249ca10dc1bf0435155604e82aa8a1b4784122450b8516092218dc31b0a79128e14f8065049512567e888e8878349a407a41c788aa0d82061c8ff0b022712015c063048d000600080c30056071c1928bcb22ba0fdc1e084950aea26821dec32507791256000802b038e0c941fb80c3065e487a1fbc1e50fbd0fc657e8416877b37dc2a183ef07e204f2197c32503ab01ac31441c783aa071c197857500020754015909d03ca14748ba89a0865f00040ea802b213a079428e91750779075601580c300020cbc0ea83f70aea312c52a43f7989629620eac00100560cbc1fb857503aa181c625812f14c611644d0915d061e368497b86ca87ef0004061802b065e0fdc0ea8c4b025e299c8948459134a45741878da108d34b8c36543f798962a2a0e3c001005614745e5863b0bfe1884108904105f64c940e343c1a4fa1884108904107a20fda197c02b01860004310821124fa41041e8930123f200aa0eac001005607c40ea832f0aea0b5c62587fc865f0004061802b0782079c0ea81f10b7e312c2858a8b14b22004894846708e60cbc1ef827f246e381426591d1071a0c247ff432f8c460cbc623811d1be50f7e5ff91d121e10f06000802b03aa030c0f883c103ca487c2ba91be8783000401581f107820f7c2ba82b103ce50e428f812f14f229149408a6f188e3a8c45543df8186075414082b101860004a1c802b03ce0f0428f8543188e0c3c52c8a7d07be29cc13f914287bf)) (q (ReplayFast.packedGroup 6 0x22e631387e71b7a2e848708cad22e122de166881301c603a444d48b5859a204c0268e0f1c3603a445c88b51176178445b4e1b90260384707c2cd113601348d6862722de286488385e12365382637c86cd0a6617942034e058976056c7814e0388b21dfa3c1c06b0f0537ee4c98171133d36f608687e691df0a844774a4d88ee29320ffc5190b5e07fa6dcc62717321f9a3b5c5a90ed535e626c87949a93189c8b78463236534f6450877f113d223e4468459111d29360d28dbc91e72e84479432b8656293422e8a509a53038c6948d449a5b1a941ae4d2984aa345617191cd265d340e00f82a11a8e3e52674c627235a46cc66bc45914270f945094c61894e064c630481390260b3416b8ce919ae203a674c2d7059a189c0269179181a053c40885af056207347f08ce1a5c61bda66bc62722f2312c6064cc786221daa658d095000d025e31e84b5012d19f6025867d0ed92fee07680db18ad2a8e8648bfb261926a600189a8953b2a7c55193f31539054674b8150806b00d407a4cad8b4e437a409c2cd1025325e0f29438992b0a1c1104c938c0641ba638c0d91a6d300e601888497630a1c7e04b158be2386a588c63f208d178623185e08ceb149c33a418f89c2063a3abc2ff0ead2b2625c911c8fc7027464b47df803a3a8a18dc51f06351e3e81b859c8ec7187c68a4709989e07da07ec4b901f90a0e3018ce88307130ca14415183060542011c3950045005600a93a8845308a41414591a2e22a32198c76d0b2241d20a7c14f273624340a7939b0ea64b4c19845818c0e2b320a7c6270ec64e6c2c08709029e222407783ba829f11543ef814f0c4e2c420a7c7df0c3e180c1f58fc7185a053a384c5812736013438480030fc51c269cd876311121f7c5644581a7361d8c3c7858101de1c244dac9bb08ce1f5a384c7df0e1116069cd876311121f7c2c0478fa73601343c788890fc7270c07789bb056207340f289bf1fc22b3437f85e30da6100a3c7d39b0ec6180c31f87df0f1e0ac40f1870f02ae396a3efc63f120e0ac23c7d39b0b021d8e9cd878f0ec64e6c00187e28ec74e6c3b1878f91122c54310821105820b1406c933c8ec74e6c3b189d908aa0ac40e981e315fa3de418a8f2288c31e94230888e8ec7324c9cd87630f1e26d40b887de936b4e6c3f1cc930f4a0b444434763a736324c6388763189600643efc7e305a226d23b1c04d112a1d8c448851b27de4b1c5d887de8ec714bc447907f0ec62232649c621042241da638c0ef27362b2616688869033206422c84671035206640c8461159130a61898f8c984f0c4c72542698eda012c14c8268983f0a641214c1b9c9e303e01f833297c7042c6fb4b7d8c060fac7e680dd19e52c460018455162220b2496c63d07e633ca483c62104220b14301811d237a202a47fce231dd923065788ce108a5219e22a851110591c26496800286631d4c19882b08b0311cc5884431859a51821b9c3731c0d0cc61a28a370e12083c5be410b862a3de2061c3ef1ef1013608588c10002189c5f1810b009a030c4d2858111f5030e026810b10ce000446080c3138a0ac438780eb183603640ad8c5708620c6c18b833081870004026810b10ce23042ba858101860ac438780eb183603640ad8c57062e0c6c47f8331920e0d14198830c97c734743f34867912e1604438416982d236e2085cbe3021623045cc8be310cd300e001899297c7312c4604b6580021ada496c4730696187c96b8b648f37082c3cd48c1809a0004166892d14520b34000804d125a2304070901e9183013400088c0925b0b34000857b144600042bd82cd0b0224b435880e10af64e6c4484bab841e4e5ca2b8ffa966f000c4df43318a360e2c19883cd0acd2c1e2d491388f1711cc3c54adb989e006c3a44aa188f64582157c271055d241e0688aff003e0c1456d44318862241a430d41110c128d62369454931744042c1c195029109160f78f9a8217042c00082450aea45c2085c58302162e84442479b84aa072a3c5c3f309b24832315cc1f160e119c421457f94aa116453143f79442118c50d432b88c6116452f4245800201348a541118c3e0d2c7c692d706260c8c01081110ee5057e063814882bb0004552857b1541042e02680010c4e43842bd9106809b01340ae80ef00020fdc026810b02ba1e6c150844702be18ac96c415d8b060fdc0858001021a2eaa085c04d021605740748b3682bb160c085c3f72736042c02680010656120c8bc410b87ee0a8402685db0afe303c08581dd048a03bc608410b87ee0a842bf85df0c8e0134000815d021515fe026857f01de000402691ad0aff0fdc150804d0afe077422380f101ba09ec12a802118220d1418a835e8aff0fdc15085df0c8e013400091e302bb077c0e88afd22f2028624194591a8901361fb804d01423cac0ae857f261a0a847fa862b8bb6460c014415d814201341fb90c9062600040ae8583085b0ac40eb868a82bb4c3404684c70542012c2ed918303a2351c0ae8c0e884f0a840ee84471ee2090a11dc34b19150286050804d0476262a1c7d0bd04650e2616f82dd02a61e2c055423b87ee4e6c050415d803a003c61e8c6d02ba055ca2e82e3031609bc0be40a18142160a0aac34b17c6300a050c3f7009a000415081fb021a028404d8099013a02049f2806919c6109c13d82770c82) (q (ReplayFast.packedGroup 6 0x180c2699445156e009411f83bb035e03d40658d6d089a2f54557444d835e00940e6844b089a0d5430285db0bbe16945328bb715752ade0f180f5019639040ee8ed503ca07342478ab7047e0d5c2ed85df08a616946bc86051577343c16b8aba9a832f547604d0f9126222c32785150e7e1be483e8536956f07940d78051156e2f5455d4ab7835e0144247845503ba180c4498571156e124c1a984370b32175c32383b1013e222a55bc5a514ca3f0ca17873f13fa1b3474b888c89a737ec2d8848f27120092140c2b103c607940ee816b0db23bbc05280a71d722adc2e287a5039a06bc6878d4105022c4c58685ab255e35d2140ccbf09a61e741404d4182d20b5c77e4d0f835e11546878bd5255e3bf2687d463200a1cac37c8d5911212ade36c82b103c605ac77781dd014a28dc75c81d3035e180c6fd848f105a3532557cd411a1e0ad40808ab71e822aba781cb2916d63d045a44efd85962b0a77dc0a51d720f626accf4511252f8e16b946286c315ec474416b8562074c0f1816b03372bf45f1416b8562078c0e9816b03362ac41b0823f1ef22bf418a8c5fa1ae105a1b0c6031ef22bf418a8c5f0c6a0d820cdc16b0562078c0ee81d30c06120423686d90c7e2bf406e819b047e176c2288a37050a0a5c16e44518d0616c497a419b88260ac40f181d315fa3de4240846d0c0618d41af416b8562078c0ee81d30c063bec06e816b0c7e3de457e83151dd6105c7568647014a391c51b868306b617ec1a183450c4905ae15881e303a62bf41588efb1e06002403481e303a63c1c06e81251d760ba40d78f79062a3bac20b84e70c8e391c0b5833116a235620b5c16b0336037477e868308a13c1e1588efb03a63de418a834306b53c0e77d82b103a63de418a83649dfb180c7bc863b0a523a3c97a4efb8822120432d860323221b6277cc1dd111139d6437885b108a505c9218e7495770b2c55d4eef9c823bb26d2c81510221e7440745899bba36942c48dea88a305ac228819b17e9103e31e840e9c77356c7488d589977342c0968cba9783218c166880e863318ec18c8e3b17813b96990859a9da318642738c231d22014275cc0a501320aaa756c1671dd93a8e6168af305bd248e428883710c6248c4144e9f9592008274dc2df02522ecc0a44e998c5a1cac37c86cd0a7210244ef4e9184662862747cda70acd3a2e50c857b071d3a1e7dd885e9cbb09846694d07902e341c7f842eb85d6001a72dc0ab06920d8a4fac60d13e90bae31d85bf05d608fc3434e4d86f61682717ce2f16d5317e236831506860d822d1c5290b452bae5758c5f15c138be58b8aed16c222dc5b34ab3954e2acc62f8ab69c3f01a41244c8ba4ce12b2465c3451c9e232c2b44bab9a02322c30f8dfb175636ea2b0c2490ac20d82589c869164a11945b34b0da54a21ba54eca9d16263f245864d798c8e3c7c1ac83b0962b2c546044b59907e3d04418485596b221a46bc8b6690a7214c2b78854846708cc596856f217908ce596856f04652ae650c8c23108620d47a088588c6b0d1435283070c4a18d42fd4a058d4a0bf41ad49fb8d4a0d6a42ec5750af621741688ab893cb28144f28c5f13f5386e5f5844e82f3000c0bc87a09af3133c611469f8c8618f431d8007268635e231ac69f0d363e0431a45598c060f0445f85589c23187c67a856c8cbb197400e838c9c1f2af44c64dfb8c76148c6044df38c76148c8924dbda07e4c5a686cd0d0f9933ae41c8e0c997333ac3978d6c8c2f2aec59f861716a504ce6758133026232e26dcc2fd1ef1334641c8cd09a0f211426a88508927014468384929a1b1f1c3df87cf25021f12668c4e71c192b6e1bd8ada999b17cc1864493892633342a38cd09a0f01440968d0d0a96341a6c9c0b31db1363683d884c99a72e5c2ce485f909a38f45cb85291cc92136341859c8a9300fc1e044938a92124a115cd890456334a419cd93056a347a028c0511a25209e419885f109a248c4134d7987620e2a6a4c01d002603d2674c6030e4d32d65bb85bf1c2132b6135929a969f358c97c4b3d9b1a32d259cc71113212c6e5a484d516bd05a60b48dc0943349dc50c4101961204045534abd928e0dac4b84a4da75a142250ccb3909aa2d3a4d4c0a91e9522fe158803d1c9915662ac82c490cb219455e8101168122e658d8457167922de2b7851523c922d63118477022e37ca1efc47307bd153e28c85af0b1e106c2a7489b9dde0f7a409c6f90e22403495f89908ed733d47b545e3822e188c90e82e304121d846808b3486630cc416688bf07ef204c07090e506630b342f183f711720cc22f1c81301c20fde166889b102636e4198c2cd0662204c07085e3110d0cc645b862723660cc41668813009a0fdc50c876b0662204c25f9107059a0134313889b1bf62934046942b21c11dae50e860b19d2226a1fbd1070c4e0c44a0d86ff11361b4c5e68a1d287635e4870876b23390cc616683f70662204c2f1c62701c24e6c26b43f79352221a198c3310c4e1f9c1fb919b18050cc631388b7236635243f3910707ee0b34409804d06621cac31690150bc6182c8b89235143a0c3c7f343318e221be45118c030a2e40347f0830f039a0cc444d43f7916a0b3440983f701c222e668e888687ef22dc45a82cd009a189c6018a2107ee1f9c50c8ba1117245c438f872d2029) (ReplayFast.packedGroup 6 0x2b7a0b5cbd502d5142e22a80ad05fa19740d9805301de0e141b3835f00d600bc17484e91c5e2bac28589c5137e19c62b789c08a1733fc6f283991b9d13a65ea84e8820b0f5c6e98d911afe04146f344e9a00a1cac4df89bb240e26e2029c2fd01de14a48be80e1091e014a0d9c0ad14ae02b40d9829507a2007c1838f8b0ce219ec2748ab11e3618642e383570a1513a617484e88cf73b940ee91928ce306cc0568671060e0a541e8834527fd19c61a285be8cbb07945b744e9800e180c1a183450c4a2faa14ac30314ad06ce0568a57015a06cc14a84478626016a1ddd07506e7295c2948361a476393214ac1b3015a0d8414a89af0bde3c6a14ac0ad14ae06cc1bd8783015a06cc52b837b07ee0bf40778379003e2b9c1b08447079a0d9c64b835f06b63be422a848f0b4a27f400e82e915660dcc2e380a5052a3d5c0908ff1225a145c2c589bb27ae1c4a1b9d01100120ac21b0c0ad14ae0dec1bc83cd0b8616fc14a83610c320dca1b0c65b1816413a0d9c0ad03660d8462583bb15623c6c22a85f127360ac40e681d301de3b9419b43bb86c2312c17481b3000e02b407783bb007e0ccc036801f05fe0c0415881dd09d2180c30c8bf087770ac40e981e301b20eec2aa85f3273640942b484e98b7e4ffc0548e5c877733d41dd43c3813602742e243bb8d0616fa1b0c0ad01c24e6c056836101de06cc274802f07760f0a2c2c5291dc915561868a5689d30d841b1443b85160aaa1e1c2e91bba37846f48cfb072a1d9a1b0c0ad14ae4e6c1e142d186c22f0416886b0878711540d980ad01de123c1fa83c306b20c3427485290a960ac21e1c0ad01de06cc21d83c3003e115464a81e506be0c04772854b839a0cda21dc1b3015a0f0c2df852901de123c9b38359086710cc14a850a886717142aa83d88787004c00e82e90366001c056860301de390c24741b3815a03849cd81b2844309e40bd8bda836702b452b82fd01de0f3480e8603056207942dc822106b60bf424786190c5e28040d94337966e0a464dd89c3210626e20d9c3cd05d217142df809b014a0e140d987dc8443180c80e83cd015a295c2dc82b103ca0bf4077829106b6187c20c8605003e0bf417983670b4a1154219843b07860e1432e85b50442088c1af802f047e0cda1e1c3f70c9e2b5c39f8b3913850cde2e4836705d205ac5ea8ab31fe219ec1e183370d6a1a642c2854b1b0d197622a81cd0b4a3504a3145b98026007c81587270c760e2a148c30905fa0a4430d863b0c7a19721b8c59704cd05ae1748de51bb2373c5d18cfe815b05ac36c939b06e202b43a985b905f6180c00e8bb707563b5488a8eac8b7302b40b587530b72197e189835a8c6b431400682dc8bd301940d481488b7316e4244816a8b730dc405686d902d61d4c9cd85b90bd2007475684b907f212ac27680a907a641c451b45e98db205ac1b880ad0ea64e6c0528a370a5218d42f985e88c6b1b640b58753273602b41b88ed50c7e180c72783aa8b7302b40b58c290ea50dc605686d902d61d4c00e939b01ca2b6c1bc8a37014a3ab2056c2b102d61d4c30180ad00d60cf41b8816b015a122486843bf9af63312056c16b273638ec0b582b10ea6180c03580ad06e30d0c1828634815b05ac035836302d601ac36c87530c7e180c23d80ad0c4a393c1af40ad8db202b4158939b16960ce62d885b9146d02b60b5939b1c7602b2148c61b25fd02b636c816b0ea602b431f860300d62eb4312865e85030d0c59540ad82d64e6c71d86d902d61d4c00f80e50a4a0a046748491068a01ac62580e90d1e4e6c15882f30256301c1af813905fa221c0569375041e15742cd8a36815b15141118eb904724a142b382dd05224a0c1558587015a016419c415d82ba2a9a19ccff118760efc1b886bb1e6219c419c8ed916790a0636c816b0ea60d140358c4b01d21a3c9cd82b1039a007431f86031d5a3ae474d937508aa0d7c18782ff1c9e1b143028b4d111a10243658e2505023a2c7584b4d89ce3a645a88e131c162d3450b4e9b9d36062c4c54f0b8b522ca2783c30306824ffa77ec8c508b2231a048c09104e93bee7f686ca9df30cc456b4eefa7ce2ca21b9c52515e20dca71dc06b24b2123431b8ab11df6440419f8422992b092c64a82469b4b139c2988e911b990a065a8865082d705ac14086d905623a8c9cd81e31c823bbc16f8d7b0f4a4e6c19e82b103c603d46bc818b1daa079416b8da51c9614241ac84731ebe308a6d2c509067a11542399243112227f4445888d062241843658e251ebe19426bcc4b522a9356644b889111161bc44464bc186c22f02687c5050a062f6a55dc23f06c91f863f089dd90de21a43ce88628fc30b346d247db85965182269c3310b7e2ddc6f581311a490a0615881dd0f4a0ac40f181dd02d60a043ed44b3896646144ee428189a60a0431b82b103c607940ee81d3039a05ac36c8eef1d46352472080a71af60b8c1a887e10caa2aec27285970bad2aee55884550caa18dc0e681af204e280411f830f18462ade1c78847165a102428a86728fc3224444b879d11251f762768e3a89a70a0415881e303ba05ac30c8e950c82134c3edce410e1e3be2269c6030a460f02140c2b103ba0a043d2444d8fb61f847a087dc85031b640b582b103c6390414081dd0e1e0b8c7778d7b1d4618fc0f281d3035e)))) (q (q (ReplayFast.packedGroup 6 0x350a082c0ad2736009c082819f034e3a3c6d3835f1c620bf42d14105813e02b4070939b139e0412092c2e91b51041608287d68047336c6ef8dd91bca008c67f410585d232ea04fc0ad0c060ac407081d303c6036452b834d1755009e0568603004e18fc52b939b000614a404f81250b3640ac0828169221218920b4c0270562074c05680ef14ae0384751939b000614a404f9071024a166c0f180d9109a0e0408294450c0618fc1108ed7060607940e6818508961154671838901262f8461b817d0f5208fc0b481cf04620b343f541cf82d6401439587290df21b3471281cf08063a5c2f288211f7e21220e7c82f1e8a2a720b4c49300a22f5442a410586060412092c0ad004e295c9cd8003013e04940e781690a5228142cd422182b612ec1fc8385096105a609280ad01c203bc0e786b9105a4e6c04f822118da2fbc0b488e91e05088609280ad01c203bc0e78a57013e0ac41a286b9105a159c11c8da8839f049401380ad2736000c52b809f0a52038415881e5039a03bc31f860308aa123c110822924922f2417b9249179231b45f790b504ce0d9c815860513ca30bc0e7426794322cb43ce838e839f193c39f86f9039e371a114c0270562074c0568a572736000c294809f20e203840778125091e0884a228ea303ca18fc3018ef305be05bc114826706ae3b445f542679de6139c07080ef091e4e6c0018a570562079431f826700d20e241c083d484cf180c1af8ed11c9d08a627388391fe22024403881510222014407866b101908861a2914e824b180c013863f015a295c9cd80030a52027c1588dbb030a07940e680e1024901be0378eef0af64fa20c2c3f5245505e64ef8e9713ed04965f187e0813f02b40138a572736000c29480e11d460ac40f181e5039a03bc31f86030b4a049431b8185067216d432a89af15623c6c5038edb11fa05e481985f31cbe05d41718a6508aa027c1878359156e088204fc455061a0d5c04f82219846113204fcb2d1072211c04f84691d2e3f6c5714185824a18dc056802714ae4e6c001852901c23a8c15881e503a607340778185288a0f0c219805308763bcc16f82dd0712052c0b7874d068208841ac8da909ce36ac748883909e6211c22d89ea84434e6c31b80530b4a0d6c2aa845507c6139c1108ff10452100c3658e250dba193424b860f13d108a62868a9a8443211c3ad81cf94322cb4863838e830b0494056802714ae4e6c0018529056218fc3018619068a393c8128568824b009c056939b0006295c1588125067216d447e8b9d02a60b8c5328447004e4e6c15880ad0006049419c85b511fa2e740a982e314ca35ec2d983890316169452b852901c23a8c06c81e303ca03bc31f8603012605f4323818503660bec17f8b5708a106ce55d85de830b1154247834307ea4d9c229830f0c0a35045048efb081105ae0288922824b02b401380e11d46180c32d812500a64e6c63686030cb640bc52b80030a520ac40f181e503a60384077863f0b763024247882d119615745cf8d6d05a22abc73a41258c7e0b7c0ba864a80a72dfc14b91b4804f02b452b81b3015a009c0298427004e06cc88480ad0366009c02983f7138d014e6718013003a007c83885290b3621341c2939b012609849a480a50f52014a013c027062606cc0139071015a007c0b5812500920c6c1748df1030a073c74884e71bdd073e1bc83f921c630aa0c2c31b20e20fdc31b82b1039a518a0b5c1dd04d1049601381b3015a14941898345030a04168a7816a804f4e6c01382fb060e4b1c4df82e9004e0c1c00f8105015a06cc14a859b04ce073a082c345004d01be58c85ab163901264e289c30b4e2702013d39b015a06cc0248027020a088431b801d003e2fa4077806f05d2099c11482b101c204941808363047e073c5058ad3117216a46d641cf839e19c44e241cf839e270a180cde91bd6347c2c48dd50a8e2192114c01d003e009c5f48049015a0414077845506b2152c64a4221803a007c5f483f705d22ddc6f8939b142e19c456b41058092007400f802717d20c0405680ef0366453c8be939b05620384416854a804f02b4077806f009206cc15881e5030a009c11081051d49088605682b12736012407781e5039a115419b41858a4a33342b1417b81360f62082c5f30be20c32013c3f716ee0ba46e8939b0562009c50b947f15ad01be0d9830b020a453c31b8a0527360bf40d9830b020a453c1af8c4b003a18dc0358125015a180c037863d02f618bc815417b8c7a411a082c0ad05fa03bc185836700920fdc0d982e90c064b1c0b58b77020a37446f881dd004e360c91c853116e105ae17e80ef0616159c8be856305620384247800904721582082c3f716ee3e9432d8a170c9612ec4de89c3200e27f2024c1b30a5201242cd405382da4d440be40498a5206cc029914f0c6e28140d9852900a6453c7d183850c6e139c17e865d00260074174848d024a01bc0ee884d0d52090c13680491d22378c6f78d811b2a172c6d2822880df139c174802f00923a446eb8de31b9a37bc67e85470b960e6457b404989ce37c46ec8de51b9e33fc6f68d2300920f1403780b1170a2cb450c81850cee16b437a405385fa0d6c05682fd0cba06cc02980ef0cb60e141b3863b05e60ba411184550a1607740708221091e2f6c354841902f605ac7178aeb020a) (q (ReplayFast.packedGroup 6 0xa5422a8d49117e0ccc44786231ede0b12168c295034e09f415881e3039a088416887648443088452b42d18c4e39047db849f002b18ac3ce8014852b069c01180e10c060ac40f1863b03a61d4c29488d3111d09f63018023034e243440c863b0562074c0f188d308aa1a0c00780cb023a33b47228edf26e5073e34188d2834f008c0e781a704d31884108814f0c76148c07493ce834f073c15881cd004603bc0d342678562074c0a889f3041a1cd2114c5350dfa1cc4131862c839f008c0e780e1056208a431082112436053c1608195035a18ec48342298046073c15881d3039a08a4345800104ce00649b18179a00a1cac366817884cf000411086070c5a1cac36681790df214d47a285e50d9a100c4f0422980460ac40e68001045218244e042298c5a1cac37c822884c7182430582d7107d08a64e289bf218e27020e7c0230452073c1089212846314542a842298046000430180e5111218fc3a980d5039e18841088cf517d636742b641dd87a64ffa0e7c023056207340d3c0010c0e18b439586f91122225c8638892833f34b41d3417b86323de20b5c5b10a464a5a0b4c3eb0d263de20aece6f265e05460528263239904c6864830f077104b60468c26824b30fc8fb410586461702080c86d0b5221ba058ca010d4a0f841e8801f060e3b947cb40ad88e63f8a04fd34b0555024e07883f080a740ac010402fa6324402013c52d086d008e30180ad004e13040119245004e180c011865905d20ac40179065078e08fc2ef402f80460ac40f18053005e009c19e862503ca02b430181d305d20364049823f2195024e1e3806906be393c9e3836280d32fac73289da80a7008c013938d015a130415881e303a6014c034816f00de136c28088d680df0fec2564069a71a078c0e984c11c6e0fec26d84dd1a4e02ac6978e1e80a702b401180ef004e00bc15881e303ca0ba432c84c10c06014c0348507180e199411f88ec80d302b4301802700460ba41588053271a13040f181e500de08fc1e38da300d22d2c17d93c680df2d6c2ed4069815a0d7c1a28a5680a713049448e37196241ba017c027004611cc3d98027004602b4260865908e6141c26c84df099642ec34281a7033e0ac407784750c064a241fb81e303ba0ba4049869f137627f41f38a570c060d0c1fa8e1b1a4e0d6c30285db061e16947a784068047009c0568603004600bc31f82b114ae4e6c19e80690c4a40ac72780530e1e05cc1d580ad005e4e6c1588053004603840e681e5004e0cf41fb89dd16ee074c9b185bf00d203bc7b08d7515de1b9c00c861716e1014e017863f0c0602b452b8027067a008c03486251c9e40ac1588f6103ca061402982df02e635546ad8aef19f2354a029c053216901a601782b103ca02b40778027067a008c0708ea31ec24e6c52b863f0c061a041fa84730686386c22593790c0a132c6bd8eed029601a41fb85bf16ee35d4326873f0dbe01bc57789fd0932125c1b583e7164d01be1a184730cbd01a66bd8eed0296132c19e81cd013e01a431a80ab04ba168c1b387e1016203145ea806f16161cfc36f849b13f903166b681311a2502c66ba8bd50c9e1cfc75089fc813f0cf40e680250fc101c668582b51a7d00be056802f004e03bc01180e1013e0fdc19e82e916ee16fc4e78d2509e2207c2698071026204041ab8d5d2486193c6f38ddb02de140439f83b71a7637bc36680c50842054204fc0ad005e0fdc013833d05d2008c2df8b7708e6207c26986851ab901c6692812d19b900be013833d015a008c0178a5701c2189407782b103ca07349cd863b0c06393c81583bb013e518a017c0ad14ae106405680ef01b20ac40f181e503a60734070939b05d2008c01384c1020a11cc1a18185024a0d6c17e8363005e01a40ae844b09be13840b680ab04fa02c40388dde8163518c42e886110ba119c9f340719bca33fc6918d3901620ed4038415d985a1a140be4125839a37a45ea9462820b13643ac402f855e024c017817a813f10c42744023815a041452b939b004628dc107915101524c049084023815a009c0828f6101de4bac62580e1013e273c15881e3039a4e6c52b84c10442008c0929071068a159c0b4800904720b7c16e814b02a605cc1b1835f0182115417e876102d60f5426589fd1f4e125c37086cf080620dc0ae8fdd1611049604f802725d602b408282b1273603847b08a570442008c0f184c1030a04941a28168824b16ec4e782df02a605cc6d384ef00d2030465d82391a0d008e056810514ae009c15881e3189603849cd80ef25d6027c0119071068a3d840e685670012049422a8362824b181c4e784c102d232ec1af8bc1061e0492011c1050562078c62580ad01c24e6c52b863f004e4bac04f860300460c142ad4023939e16ec2de8b8d0a8a13040c2816905be008c0a980691b4d0616189837b00b5008e16f82dd197605cc3a68bc1004505a66369285012646aa092c62d0e561be429c882f1fa620f2082c0ad14ae0d1401392eb015a04141fb82b1273603bc04f80e1030a05a440f87db024906169cd80ad056204140b4809f004e4bac07089cf07ee149417484c10c06061400485690be6350c0b78501095a26dc7af8ff0830b13041e3881f1976141432541698472159c7b4843a820b0d1405682b1004e0414004823f0ace16ec2de8b8d05d2) (ReplayFast.packedGroup 6 0x74c0bc83fb0c0606cc0ba861d23fe1d1c294816319660b9c8fe8647191506ce9cd8017067a22620bdc2b103c6074c0cd417982f218dc36c802302f20ac40e9939b02ba078c301863f11a614a47bc81e5181e345474182bd047200240bd84c90c96176c32d417b88e60d920bcc1750046187496186d9056205d40e981e3273605740bc8023067a139c30e8f1d03ca073445f8151035e002455c83191d22308c42987af0f3a2d620bcc0dd15fa1a0c8ff802282eb4e6c00b889882a344d4011414f8a563de20a0c30f1bed03f67eb8510818b275c50889e7116e2832047c59d0b3e14a41c34017a736005a01acc9b02e6454a013d423006e454a00bcc4b002d0066727905e802f050400b814f004618841088cca802f00640118623004e0ac400b870f0192078c0e980210282023c0ae916900c600d2047c62322d20b9415881d302a21c3c301825b000605d432c900b09be349c6de40659c8211ec9df40198046050401380170562074c38780c903c6008400c80ef01d20574133806383a62f3c08584fd06fe0d04628835f16f64e2200cc0170046009c15881d30e1e05040008627006a038412d800326c605d432c8867003205e201ac0230282009c30380170562074c0a8870f0192078c01081cd1c8200045e7806b27ba02ac1a090d1248e11541878e98804f031407e802302f6188c0a080c50c06009c07080d905621d24189834300b62804320902c804f05ec0a080c5002e008c00080650c46180c5e78027011e180c01a402780220c8c031810506be1a1c013408f9f5e188c301808f07624fbc68080f505a2031c460406582f6005c0118065056105ee06280fd0282031400b817b0cb244f41d08f97209e0f34989417b818a2434313848f111203643a4831306b61a9402d40c585fa005c15881cd111203844da8291137d00d6321803480cb074c301921d041a08e4004869b0fca0192058c62d0e561b3437c8acd1e8a2d0457a91a71641009e1a1802680cb188c30180e51b1e045c9b988d31a0200841838452802f0ac40e980b102f6050400b82b103c6074c31d80230c06019446982bd0d0608e418540658c4e0504058801711ce019415880230002123c41680c51972002416382e70d5635b2062c7a50442334200bc0b100ca0ac40a08023018a2e9c15e823906e638c4106860303c618ec0e988d30bf2005a062c0b1018a03f6077881c818b02c4032814100460004313863b0c064194247882d06e603f445f81af09ce031467540b18562078c0e981410c76008c0e782bd016203bc57e83011ef20e9406e8337036648b2163c2c705bd06ce0e98f790a52180c08581b30492317c2948357061a165c2ed41b3847e0c6c323841103650c6e31d8da306be1a942cd430181620bf607788888163008c15881cf057a02c403281410002189c18082f783a6180c11f82f7181e01b43c885291a92166c3cb85b30db50bde11f863b06ca123c32c8c93227a28046a483e0857b078c0e9863b0c06188c46982c50a523c92058c1410562074c0f182f700ca008c0008627057a432c05882fc857b08fc1b280b1891e1964058913c839f019415881e303a6050431d80230002180c00481cf01de2bf418d83a51ef203740d78529202617ec15e8051066e139c41c8d70866f12dc0d38759070a0e8c2d984ec86370ac40e981e3039e008c032863b00020504301831b11a614a47bc431b9c62002411c81e303a6432c07781af15fa18ec30180dd16da09a483684e7063335c40288838839f0ac411c802300ca078c0e981410c7600043138603039e0c044698683061703241718e830bb50c06865848f05fb20b46e041cf8c060ac40f180230c76074c0e788d30a5217e47188239041a01940a08a57002f188c45f8e4526e60bb422980170bb5073e0a082b103a6078c17b80090472019431390cb091e0d92032c06500460ac40f18141039e1d4c56d90710b660c045238d2705f90c0611c82fd8bbe0c4c5db42eb973a16720e7c1e303a6035417540658046073c0748064839f073c00e875280cb0ac401181e30282035418082fd0ea6291c18585b3173a349c032824886171a0c523884d0b3609741c087ac85fb0ac40f181d302820bdc17e802301c20c0406a82b103c6074c0a0884d1f7239fc15f908127b90c0615880230282002418085b308460384303800108aa18b4395889106072234903888a860308e42ed814085fb491c1f086a50b090bde03683330f221612175c68306c200820e7c0e50c76180c90e8209039d09a6010838516d9069e3418db300410506011814104d2008c0a082f7034e0ac40e980dd0c4600043018f7905fa36e417582b885fb0fac31184550c06105c32182fc85ef069c17b814101de1182049c0dd01e2180c0108e4f01250bde0748141804605040a7863b042218843018523264a0a5615892d3101505060d384550046180c0a0829513b2188c17b863f0fca1d2472782fd97d60d6a17bc1a7052a26d2168cac90a5a4d4a14ac141034e1154011860301c20394486863f05621d4c0e9815d07f60a543118beb277d0a56070888f034d09f657b8b43179a2c8a0a0c1a708aa008c301863b04fa0ac40e981e3052a0b444ec862311a63404294868314ae04749ca922d05ee050472282c5068e16640de80091caa3c5c01287a485ef008c0d382b103c6))) (q (ReplayFast.packedGroup 6 0x229490e887306d6084491e454f8dee38942a7407d89aa01f22adc60b1c05155616b82d50f7d152e16b91268a8f0c442034531893237f2296c60107da3124222414f8c76053a293c5231ed50e862918ee6804f189c1d08331110a009c44e450d859a2872285c5150df61c148cc8f448a0b029414782ea8a0322842f0889e840b145c38187050df21c4438f8205201913ee10889f889e716ac2a8441ba2ae106c82c406f897601ba276c46b113513a6293879a89b3005c8eb43c78cb20f1a269c5291c990fbe1f78692840f2f5c103423d8c7e3c4c11e8f6509633ca4348449f869624020c0c3eb0301126668d90b2892f18f46884493a3ba292a233c0b919cd05961f684b702c910de21b8a4888c32f1c554838688a725847e9895288a325dc4a285e112a5113612c8c45239a369c669443794fa178452c442b948a0c4452a43c7896a50521ccd2e921190e3e829838f078e0e645fd854087330c941c7c543071e0ac4313842b0732115421b8e810652311c29f91c10bf229ec08e939519da39141a3835503320e5c1254399861e0f1c15883990c4e10dc7409331237e427462386090fbe18b439586cd20c2489221bc437078d10861878420888f034c5f4442b88560f1c15884372662119c3e944378652034c62b853e88570ac484e8399085640121dac3b5092910ae3948e25134646344d043c7a86e0f1a0dac51d0b422c040da43c788560ac42238399213a10c41e38433084e14fc289915d06520244126843708b2228221bc8ad1156299c2d390a7276510ce31687291c4a10ca1e3c2b1213a10ac479844707320f1c21b44478562227484e842b071e0ac41cc8627088e113422a8451228a311c29f91e3023a4e5414f937f068e13f2228c39905620e3c215909d0c4e111c2268463025e227c45588a707be4d6c452444d915a444c4574447a6d623cc99d8e80886f109c2104433a3a622b2218c60b0c12298a215c2b1110902ee16a80ba884f451422c924c8843451492691211b41104e2fc85f517051046007809088070fac2388623022e208a1fbc42b0a7d0fc67b88f2f05810f86194831718790f1e1878542878b06840d48b9c87770df46ff83c31f5d0ed67e882131ac90ebe9a783a3975e176a1d0c01709ad0e6684e804c871f427419843898f8250d43e1437f8c761d521b9c0d90c06075c34582b907ba41d21b0c2d50f910d5e12b878e866f005c19b433987f60a0a19bd1d705610c6e2be87d0829f053c8094319802e180c5c0430d8afa23e2185c719028e09da183c0170c061b1498a43018f9e0f5c3df42fd802e507a15ec6a505790bde6578fe085a30d8c555850e858f0ab447242bd87c2167a157ce6317ed0a564a3857d15f50a464ab8b1f0afa2ca2034c06916e1099e01c82ae84b700cc7da423385922afa110c29b0bb907960858eea83c7254c4bf8945130a1dec4b041d3802e427c158417582ea1f0a0e7c2b103ae3de20d9c1db14d505ee16a92ac82eb11643e0415195561442049d1a11b1901a65ba85731319008e36384fa802f005c01182112436031c14a4063962e0c44576405381e221d2024c2970ac9005e00b80490c363a9400b84790093005c30180490c7e0ac4011861d00a6038452b80d91c9e2fac0bd4053802e0124011861d0562078c0e9939b0c7e018c301809300a61c3c0ae80c9097205d41fd8379057206cc2554053802e0124011861d1e3a0ac40f1939b0c7e018c30180530ea62b6c8388e4f07862edc81983aa80a7014c00b80231e3a0124049861d0562078c9cd863f1896018c30181510aa622fc1e08e41035e08e400480cb05c6274474184e7157201a461781ce80d320e4119805080a7014c0114049802e312c03186030db2131c011939b1e3a187407082b101d603640e992e7267e0dcc11c8a5723fa16fc320806917e640ac1d781770092073e2738d751d22371a029c0170c3a018c30180dd01e203a499f820923fa3a94320841300a505d6625860303a6078c1fd8bf681270cf400bc09318964e6c031801702ea295c0c28171141906ce02c8d5e818b096468a406987f60de461581731fd1014e0298bb680c7180c03180690c7e0ac40778a57273603840e981e503c6036406280230c3a306c5f5817b08ea20ea0bdc61d204a4cfa062c06300d20ac40f181e503a64e6c52b80ef0c7e180c01180c50c46234c60d8beb0a52000c239835a818b005c034939b0562079403180e101de18fc301817b000641bc062417b80c601a407782b103ca005c9cd80e10c7e08840628c93091e20b42738b5105ee36fa062c6e7018a285a034c02301261874752860300c6008c62580e101de0ac407580d903a6024c23c861d267e00248fe8641183601a41af41799e1a3ca40be4093a736005c4e340659d56108a031c6030db218fc158939b03a607940f1817907f6008c031862311a6024c387852d17d6019436c863f0046018c31186030562074c0f280930fca0ae40bc84b724fd024e36c80230562078c30181d30c7e018c469862302f24e6c0f281cd002e0af43a3823902c60b8c74185991f0a191c3d491fd28c5018e03186d905624e6c0d9870f03c63904011801725922262031c6d9056205e49cd81b30e1e058c405802301d2099c0bd80630db205e425b82b10046074c31f93bb0cb6187424080928367008c36c82b103c6) (q (ReplayFast.packedGroup 6 0xd548644437a3ae0ed490e419d833a010a215c169034608160b48205085610dc5d393b723ae0e4c19f8d8f03163ca45da9069075d10de102816908562e9c21b447180124be221bd3b723ae0e4c19f836f076a09ec947818b172510ae8eb80268807083460f424195424edc2018cf0840b14bc0b48205154209049db840319e2045c1c9800100d61a1c0ef9097047243a47228f29193631943f24403976a363a102cba7004e07446a584b7037b31bc85983cf08e2100c0de818d251e00244e54169800205a43139133249a11742188204851b00042194169886200040b4832b051a10dc150842b009607342de832b200a1cc439487071c4a16e22decacd025d10ae0008437054205a419590050e561be467881cd0a723d142154437851a05a41958431000218b439584370b7a467c73545bd8e561be42e0428d82d20cac218800108660a340b4832b0002401439887290e0e389430485b9854210c40358cf10492176c0e881df03fa1694118864d09962cb41fd8c84851b05a419588ab22e622ba0b4c0e3051a009c0e881df0142191c8f688ab0bca22ba07ec6590562075c30186c908d637f425e83a502d203f46dc9191000e3bd478043db88e60d2c87882b103ae180c0f48dfb0c4634040cd83db19da16f408e84df0d1633bc09682830b721ac47658c168ca318ec1ee8c12877f4c547e785dc8677181c56686690675049e31d83dd275502c63038097039a035407486030162049c77e8489248a0b7c1df8df88163181c058433b86761b12093c659039a03a42298fe10dee38948b686510b4a132c2ee850f1766049a229c2d508a51b1e04b86590562075c06a80e501c21404341935f08021b1c15f811305d602ac1358d988d8f19648e3937318091b1616a89528cfb189c31691450efe124c39590cf0cfa22ba129c73b1d82132c2d2850f20f201541298f288d77022c1918e4a8d3b181c2aa869d0d6b2b343bf92868d3b32fc24c82d705aa46ba34bc6230562075c6a488bf1a12079676382c4821711b40f283eb056200f47bc810b19da0d0c7368f0506b91a5606c8aa28abb0cec42344eb8c4e20b480287291c4a1cac37c86070aaa1dfc05882291e8a157456544518c0e02ec3168acd0e561ca43668e25067610d42d2907111b50cee74b943505aa25620f1c2d503c5011e15881d703d2340427586031bf607341a584190c421514000852f0566181c2de80d90d1633bc14182f321ce4d4c1f8830b0d2e1a7419d86b51dc6011c34a86b108aa2b3441382d908a11ac668083db19da50fc65845bd8562075c0f48d01069600042a988bf22623f8c26585bc89d70d2c310846d07d628d406e81e5089e39b408f8f0509d60d7418a8e648a5b18f429646aba0f216842dd93408d1f23147e988c6858f189c000868f0d26196c06a81d703d2038430186210e4633d41a287270992192c8c88699042e2f74163809d1d8616e400346998c42486c160856d02263d8a349c627092644cc2f091448d1f03a431381cd000214bc30d924d22662344867863b0a4614b4230868181c6227233ec5a91025185e05280a70b8d068e02180df033b05bc0ce81a30bc7045c76f86230bc602ac59a82ed184104c631384312662487c8df8a7b0efe18b4329872b0df204c220dc7030e7e106a2c2ca590bca29522bfc5850afe17962d5916b1cee41522e0ca590262295221bc43100020cac31687291c4a1cc4333872b0d9a10dc2e085e50efe28fc95a8a448483005c9db806b0c2e4a3c5da824089e710c4000857f0a2a15ac37b88af0dd213ca33dc4730156337c26f834722f6234a338c017004e073433846178c46005c9c890968c1310c41958d3c898b038c00b80010c4e487c8df86530c123e241eb84c508aa18b439886670ba5131607684c5002e000405a820903a250f409785a70396305430b83ee839717cc2f8841703960c3c1268edc87df006c104933e816b1b5c05a40a195fa0282146c4c3063e01ac241841707de035c2fc8f731a8e0824120828d076119de23f8017063e3aec72592f324ad19c6457879d115519ae26380892221082e29180170eba082c125466582ae0b8a0eec1dd0b350dee1bd80208417148c3ae90c10416092231ac08d098e19f43b6804b02fa094c12b80c9055a3fa481483b08c5f18d42fc862e82b312ec0ac87588cc716a478788130e7d197e1a28f068cbb41c42ce825f004118d61be92bc8c5f18ec263837d1bfe362c0ad83a90cc5186e00f8e588c2f0c3c85445998b3230f22f2c4370ba628f22e0ca5f14a22f3452145bd88aa1cea2d6c8850b4a16ac02a88aa8b4709648fb459984be0b722c9c36724411626045827a8b0b296422c8a668acf0df45e38c410bf21d7a2b1c25900aa16f48fb4561802e21c22aec25919910b3616687868a9f43bc00b8a0e82cf096464d8461239a00740b3450185fa345224ccce11e890d867e9894e804f0ac4013418185ae0d820a7c63b07d631cc294814e804f009c1c788a882cb082490e4027804e0ac444f40278562009c00081811146182c0b288a708ba0816376862c82cb00042ad88a10c02227425e9245115e11fc3058593115a145c31f85a9040a01f445283ed02ca14b40a088ab0866153c8064181804e00042ae88a70a02188c000862724f2045c6c78499030115762c988ad004e189c1ef927905aa) (ReplayFast.packedGroup 6 0xb54202879d166100560588095002e15540f180470562180c000852f002a432c89e81470d0e41bc2a9806d17f20d7a00ac0950162181c0f182b103ae073400b8603000200540d386b510823cfc31541a78c4200f431d80198a4649a4774872700320024480835e802b181c00a877f0452145441882d912a1005631380148163011c04a82b103ae00f4301800101aa39a40e580b1097e122418981a7042502c61638001012a0ac40eb81cb1cd2035407081e3008e073401e80170c0612240d380b10c0e005c13e8452834f188467a83451196069c9b8427d9fc21bfc36986f71c4a463479f827c858f025406a82b1007a1a0c31d800103ae072c7348047002e180c297848900be0b1c04b901b0d8d0b1e04a80d5056200f43418e690cbe011c24481d7002e0b1c3c8835a858f12240ee82d083c7011c04a81318562075c01e819a80bf18844654047812a0ac40eb81e3026203bc06c805f008d098e34383f10615017e01e8aa2808f025402f86070562073400b80010aaa1a7435a804701750826416848f1ad9078e04a82b103ae00f409880ef01b21a2c551809500be0004313863b0c060ac401e8683258a20b480287291c4a181c0eb81cd002e1554275877f0ca205142d28434826f18ec293413180be02d604a80170a95017e04a82b100be09c407480e103ae073400b80011cd2072c05a845109720de41d640b5812a0ac402f826b01aa00f43138603026e18ec098884d016a368c32d4137812a005c07480010562075c0e580bb01aa073401e81370676051631e833880bf025406a80e901c20ac40eb81cd007a189c00b80011cd2072c02f845117be12e41fd8e9f06f2196c67b93110955017e04a801701d2000415881d7039602ec02f80d5039a00f409b81450676190419c41cb81aa00f430184d9243a340467981a780121a1a0a2c05f012a035407480e10562075c01e8603000204dc3108cf50e4e13245ed91910d0e0fc40a241378002025400b82b1039a03a4303852f09b202ec56681e280bf025473480d501d2038415881d7007a005c30180010c761a0c96280bb0262191c303862d0e561b3402f84e7017615746e2405f87f61d641c281a700b22dec620805e8263025406a82b1007a1a0c73486030c764b1407480e1039a005c0008bdb016a445422840b5812a03a406a82b1007a1a0c73486030c764b14070800109920e145e3868e812b189c04a8e81026202d409b816991c611cc87b4137812a46fc05a86271d02238c2f2921e816b04c431380951d0202d410892d31dce1dd408e8cf50057351c01540b5812a3e248df80b52662118c09b8627012a3a0400082a11b3a176a05ac0950262189c740846d174e098c26280ed054202d41048f388263189c04a8e81026218841f7821102d2238c90f82c7266229ec13186f10ca61aec0e58aa2858f189c04a8e81026218841f7816908fe0b1c07680b4858f025409881690c4e3a0496982110cee009c6a381cb818e486a098c09502d2189c740800111c604c404a91bf04c605a423f84bd0c4e0254740800101da02d410481d107de4dec09785af0395098e04a83b482d302540008f890efa05a431086271d0208441638263091e4cc464f8ca10bc2194c93283b58c4e49e2163c6271d020a846658243025e07342c04263812a189c740816924f20816969862107de03b460c4131826249e20b4c0950efa189c7408169054246fc000877d202a1cc4383851504c6189c7408229039a090c0fe92230aa105a604a91bf026f45cc90f409582d2025486c80951f1e05a204ac2c7026e0814926943b01290b1e1028627249a0004899825388ba0836268873a826f0b1c102924d0c1605a400086270912083425f86bb026e109c316872b0df2094c867867d233e4032129c0010912094c6f44137863e02841b28215026d08361638205249a05a400086270a5e124c2ad91450a5a406c1068f470c42186c01e87090cea085416282c126e20a5c4e442c7840a0004926860b0c4e44cc22e862d0e521b5439586cd02d20b1c1da8f4322890ed62418ebb1e8e0f8c7b9821525f240c49b842c7840a00040b48693058e08360718026840b05a40efc62104224e449698d4709f505a60b4820508ee077c8eb820d1b1e50ec89e8c81004e3af4832420d83be10dc10241df82d208148a08169040a045c23b85e9116a010c0d08bb303be1aec2f141df82d2081402181a100d608340008687022e11dc2f4802703a2077c33d420582d20814a1d83b5249a05a410280958cb200042448c81084202546958a268843189c249855b228a12f4922889c876b05a44718205876a49340b48205034a13042448421011a05f49858c612619108600086270926156c0719144876b05a410282bd891201ac032930a841b083414c8248848f0b5448d4205848e05a40008489085612fc10284270842084e4fd83a6840b1aec244831f040a0af4109821b076910ae9268027039a22ac74488ae857b37dc5a78364826f04dc9fc424782d219c421880010cee122403592f321a20c3c18986a51caa10cc678824720ce07f415e842a886719c40b4848900d643443528e5525e60c4c1878677086200041378f3d057a09240fe842b89e610ca102c4bd014105a6000862702d20814071842b22661a4c8a2808d08c6401462983e3011a04ac23d8d05277e))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc05d82ff0782144c78d8421039a10142be853508621be41da882a8843187401583ef040a0ac40eb927b1d4a18dc22a80bb05fe108443d42ff8c3a18cc3208637056217f417f4421805610847a088768863187431986410c6e0ac42fe842b05ff33bc21685fb1dd20bfc1a2902488570ac40d788bf058a002402840198c3a18cc32086370562075c0f485fd0031108679d8948880b0b4c41a43efa4f600ac11883ef07d218dc7a082ea880715f430685ab0a161c7c2e743efa4f600ac48882310c6e3d0448943e985a61fca1d0c2d30ff90bae16987f4840b4b24102427f932e3d044cc42058c3a00ac297927b040a18dc11d817e843708ec0b44123a67e3b1c10d82c3014a048a11dc2b101d603640db933e840b00ac1024231922e0b4c3fc42058fa60b4c47d4169a7de02ee05d93371fd502ee16182c1183a06b2058c7bf06221f02015c017002a02c478e89a711c6005400b80bb01623c7445889a72126033409782a103f629fc0158a8d02d20812015cf1d0055081628b85af0b1e1cfc38892a3049a0b8c7fa814b02b6194c96e8a7482d3132c26786b314e9033615092e51882326c12c808105ce0eec17540b18176005c00a80b111622a4c4d39093020a04bc10285a90462084490d91f9032a0b940b48a69019a183c5dc824d2215081600a8017017602c445889a721260414097827f0057084400b921b134e4b4c102811d005608ea102c0170422486c07f8a7f116229a410293b914b509fe00a801704632a4c1d08a8c820b310464d82e50776113414f872481630cf40588231020a02ec00b83e904fe084490d91f9032a0fba13fc12f115e2a2ca21860d2472442c1b3824d05c6056c986827e87e316bc24c43e984620fa48fc82112436065405d83ef8c6e06b21f4c01728860fbc1f48a7887df005ca21812f24f618dc1f78a631e8229521f7c56f1209041605d80171472227409783a110fe47f4323927b0c6e04121d0c56f20aa1c843a14231816202ec00b82311882326c12c82e50742334c1dd88af115616b41f4c56f28f90eee29481570d06351c0439152846308c405880bb0742005c51c887f0ade16ac3ce81cd08060bb479480a716fe35d21d0c3a1077508c68fc8017147202c443f856f0a2a08c46b585348463005c51c887f0b5615bc05d81cd080637c42e291891ab502c62fe80bb002e264c60189a50c7e0fbc00b8993133a221430e856f13ea415430685ab07ae1d044ca87051d5218dc058823108aa26644cd81fd07d10fbe4d082110d720eec90d8523085d0f8e1bb805a87b7139c5a88e0c820b069c0668017020a1cbc3cf43bb8c7618742fe82110a463ba2163ca030a8d06766b583b8820b031c0d340bb833a122c00b8015134e238c00a8017020a06742458a8d152615bc45880bb061e4bca082c19d0a5e0b1c08243a78c1e198a16cc1a5011a4c3498584a702f90996549856f1519041600b8eb503be13ec979810504c906761638017002a0b6478e89a71162296c15081fb03be33c40ce8a8d039a14541dd830f06220e9c52543bb8ce60ce21d3d1ed0c8e0e9c35292468677395c89c42d9802a0cec18782d9002e4b244d390c911610ed639f8f6c87133db45a2433ba5920b1c00b8015134e22c454981df151a0ee437f86d303460ce652d830b1b4229a216cc2c7002e0054964940b002a4b2416c81df002e2a4c546856f07721be438e8a7f0ba6292a189c06b18f22eb4607430b94fe0c0e86a8a5a85b3005400b92c9134d0b460898e18858f038c00b801509063aa4458427d83a2511a114cfcb0121084e681802084170d2c70841a78422486a023c11722761dcc10a92f8802b011c0d38017002a0b5c16a87b683c70b5c16a8388834f011c00a92b8808f011c00a852f034e072e90e81bd802e3ada0d3c015012a069c00a8884834f068c023419f822e188c23d80d301be00846808343089d050e5d380e301d2188c0008531004e2d540de4047808e038400a80b585aa158204ac2d511f5011e02382d5002a23ea023c0b500d6011c04a814311be15fc00a8489097e0004802872b0df21b344cb81a7025e4034187819e834f122425f819f061e14cc0d3851306fa0eec0ee8794834f15ac8308a6e828700546018001008e0cac802872b002a02544cb8e6b061e39ec19581090e7502d600a8621042213ec0e6806b008e0254000852f016a04160358ce517621884108939109f6122497987b321a204143ec82ab069218a40e0901b2396170a05ac52f0656401439587290df238947f085390a6a04bc18785131996082c2b290030b4a042482640b18c5e05c204ac0150002025405880b501c2009c0e686070286223c0d34143911e050a0d3c6030a5e2b344448895009e14020a1c52f1ab102d600a80950162000429780b50286009c13292f28287000404a80b5016200542978143287615fc802872b0b0a481c4ca4143a5a613ec03992f2817715ac37b8e251f561e5205ac627249a124c2ad91448163005400080b1002e038430380bb0c5a0c0c39540b18162005419580010d2618841088c030a4636742b240b1886200541958001132e1dfc4ca409581d2011e00a80e31109005604a80150562075c01e8695016202d200ac095008e0ac40eb803d002a34042398ced0286137c0d38baf2195069e04a82b10162011c0e6801707b6) (q (ReplayFast.packedGroup 6 0x6240cb8e3680c30aa403081f50802096a030c011037e024c7da83c31e0900b60c98603061a0ac40f481d7005a34040308e69022e363c90e84d9069a439c7788e4880c3064c18682b103ae07a40168d0100ce180c034806101b21a2c6778cf321ce40441a78a150c86002434d827102f21a7a030c061032600b4033830d056207a430181d700d237ec6808019002a22fc720921b119a18fc84383070bb501a60c9830d0562075c0f4802d1a02188c0e680190c0600ac00a852f00c21a5c06c837f0216082403487d112f6255c23290830d2a251a085c10b04c63f8437b8e250e020e1421a82d310b621a49f98850821726241f8898c80c3064c18682b103ae00b4015810a805b064c18682b103ae07a40e680670032180c0158015005a188403080e11cd2035407481270a4a05140e5835709ce2d440e78237119a18fc68a8beb195a4dc40048cd4839f1494466863f1a2a2fac12690b705ed01860168193061a0ac40eb80190c0600ac00a8e6700120184247882d03961a840e7823705721a2c677805e857306bc65e41cf803200540c9830d0562075c0168061091e20b40f481cf01b20ae20e7c1af1ad901860778060805b064c00c802b002a073c1c480e900590e260c9801900560054104836f01de072a1b7c2091105073e0c9830d0562073400c8015039e038473480e9119a03141ab8fe10dee38941f8838916cd031629480c486af2c9c5a38f4116d1073e0c9830d0562075c00c802b002a02ec2f98357091e20b40e5836f039e0e16169881e86df00640c9882d091e0ac40f48e410862326c8438dc086af00ac0c98019002a03bc44182d30f690c6e1698828841315cc104402d839615cc0168b671e822c92186c019002a064c14880e111310a4600c802b002a0406080890884c70b4c436420985a621a20e7d27107b5072e4bd820912ad040616987ea80cf064c00c860300560054297865b00ce188c0e5810101de0ac406c803d03ba073c21681d707ea0dfc13189870afa36ec80891bd028a25ec4b893971eae002426786a284c7180c06c82b1007a188c21683f506fe075c0e680ef052246f48738262852316fc5bb8cab1c6a393c6fa879d15f1073e0e6852f036e07d483d81c3039e4a544c341cfa6a6188c162811f05820aa432d81cf17a2169414b85cf210a2ee4176871b029640bc0318b7313f907764c782d310dd073e633842f1b822c343ce8b128397045c0e58e6905620fd489d84d8820300640158015061a019c31180190326180c0158015039e0ac40e6803d03ae07746fd810b08561f44437886d020227c20eec2b103ae042c34b41cf8056073a029c0dd00a5073e154840480cf064c3018019005614bc0e789870c42019c07080ef05620364677823b1cce123c416803d03ae0084004835680cf073c00c81930056005429782910326077415881d70056006429781cf130e00540d78e670012018424788bf1e06009418d40618562399c00486210c0601840338f7909ce2d44351820283bb073c00c81930056005429781dd052303a478182910afa25ec104cf4112c907760158019039e14bc4c38e67253e0f2a0e7c193003200ac00a852f039e038407782b101b2123c416803d041210b40eb81dd057305141ed4209855237020e7c0190326196c301801507d20ac40f481d706de18840e780d501d20514466863f1a2a233c15c826f17b60eac26441cf86de064c1f480190c0600540d788cd0c7e080c0e7820886df064c1f482b103d20064015801508660354734838506de1a34135884d16ee35d21c2c8cd070a1a0c062ce3901890e162df8384886700ac00c81930562075c0f4865b017617bc218840504d60b8c68a8bdb096e3902218c01500322332202c1af1a9d0fa600c801511310f2e1588192870b2ddc6e443578d42232a0eec0ef105a123c10d85f107b632d40acc38503ba056216cc63b050610020c9c3cb07d2006401580150a5e2484202943b1eb22a4c2018a8d0c424364534860f134e064c24980e314b628ec7fc82d9219e278ca0d42d980aa326c6d3815b2035064e24484c1034a023435d812d05b2392c72a817d01a64c2c01087d506ee064c295835726c213ba1e5c019002a0fa41e5802b124215cc5468f8f14d229fc21b83e901c61012210c5b30bad0fbe441857311e90c361868882879700641f7802b226610c41f48015080a1084226862301c648746c78ff914b60a4c21990cf0796124ca0d86f70e0210d453a84cf12810f2e9868e3f07962b72219cd8f243a3f1412c8c9b26763b1c0ad8432889b29a407184379e82296a21ac4bb02b60b8c2c98f848867007c295876d08c110c61f48019002a2a4c53f840501c6296c00a8019005624841f484031e822a3453480df008d108600a80191475101600a801911610fbe00c8015134d0fa600c802b1d010f06864930d061e0d9c8a140198c3a3fbc00c421b843602ec0eb82b0876b0fa4488420585a61fc20f2c1e502723a920f2c1e50585006696482050c3a00ac93d83ef056207340eb8f1b084218dc05d8019076a0b4c42c91a910ad0ed61f7861d040a49ec01582b103ae18dc05d8f1b08420ed41e0857d05a63d0442143c18c3a18cc32082b103d217f417f83c10a2618dc0e684310a6a1bfc3698f430f550ed630e86330c820fbc10282b103d249ec2fe802b03ae) (ReplayFast.packedGroup 6 0x1b349b241318262206c3bc8c2282633d045164119805601448ae832501ed0256015919b00a300548d18a7714c2014422a845f1d52218a028c01514c2183c7708a768057005404a8119026200ac028912a805700ac09891bb023104c604a8131249a182c08c8001110a038c8a28427142504c608c813117322212098c119012a000400a8a610c16047c0718cd714a5047e00a88a882334ae404a410b840a243a07ecf871eaa13ba078d2e71d01033e1d0891a81772dec7428b2e815b122c543409580564b9c4d3402b8056025405d405180a23eb41c74051864245dc2ff8623022e104c7d685408057267405d800101e200ac91f80510c4607c40f38c47179e047472282c5019e07f48df812f22fe16bc68b4051817603c4000827f05ae181c197877d13aa1bba015c02b01e2079c601402b817603c4056802b0cb6000407e832f065640142ff805113324b544cd40fda43e46fc2d59263133102b62ff862125a645dc108851b24fa02b41c740f1817600548d180f102ca050c0cf896f048103c600a800104a62982067c043033e2fb205dc02b134d02b60d382c1027a302c06782ba812f005454340938a3a334a034ce330b2a0dc49944067a13244c2028c99316222212024c4d1009100ae964802a809313d479991568057005402492090c6e187431986410056300a024c0490c3a3b240288c4680c304640d640518bfa300c28e9268809300544cf402d85d6244a015c61d0bfa427428e8bcb16662fcc77440198c3a17f420585fa802b064c0168051002a0ac43b184d8802b00ac0c9802d00a2005400c8e690562188430180490c7e439c7278beb09120d746b18470809303540728e69003e0514158852509120d1480d8699042e00241688e5a803300543108051005a064c015852f07960cd48d080190cb206f4699921b0582070c0e0872f022604e450a82ed1cc2144200cc52f23420cd407086210c060aa40de8d332436358c34d8a89243604e4089872f03861884160801900920bb200cce73094a142200ac19300a203840168019005600541e5830d03ae39a403080670cb2025c244901b077e3e4432c90cb227a3e5c5c486170682345417683631ac60afa033c019002a064c015805107960c3403081cd01c22ddc44188f713e223e2030ce6901c203144664051805a064c301802b0a5e0184310805100ce03640758cef125a01a421683f5237a0d3487389b30126085c16082970ad9024e32084c120422c12034ccef01d6036415886210c060cd483d81f5036e486c160811f00d218fc176829717a101a608f8621151210bc220843f0d120a5c5dc816f0a11019e0288061005a064c03382b103d2075c6808131117e02b2033c05100c200b40c9802b0a5e05fc31084bd16fa0fac7e68df308d613b4320815105620cd40db8793064d01460308621005a064c00c802b002a14bc033805101de0ac406c80eb047607340eb8021028a2c3c0348263025a024c05d40698fa225944c6895708b6420c096894680a3019c0308621005a064c00c802b002a01a473382b1042e002407888bf0586220c13180510c7e12c2028c015003202ec0c98621117e352415881e9039a399c004802b0a5e156402880730636071c84140518c0612fc83281dd0afa01441d3884481e3064c03482b103d201847338215033600b2034c193005614bc034817e81270b1c18d406980c2064c015852f0562399c07881b680cf0184310802d0326180c015852f0c76148c77485fb042e085403382b109820364075823b0d160dcc0a283dd0ca21aac5e385bb04de2e347158b0480cf018431d81930c0618842918ee9042a4944301863b0a46030c2fd4061805a064c00c860300560054034862301260ac426080d9039a018414881d700ce0824099865920de128434382c11dfe1cf2033c9890f3a263c32c92450942019a030c19301260ac40e680eb01b200b4260802b00d2188c00c8603002a14bc944837f0d0607741fa810b085a0182049c02b032601a429780930d2e05fa049c0930056064c0168069003200540a780fd05620734099414f805a024c03484ed08d63f341f584bd0056064c311852f05620cd418c81b70f2619040a88326812701a4311802d032600ac297809302fe180c06e83eb1f9a0dfa049c14f0d2d01a601680190326180c01580150a5e024c07782b1043607342f7806920de04ca05dc2d3106d01a6297802b0326024c077821b0be217cc15881cd01d6036401684c10032180c00a928903ba042c034842d03ae056416c80bb188a0bf48e28b96817702ec7da87191f663c9c7b340bba6963a1a034c4c10c0601a2049c02d003200ac00a809307de006400a81930c0600ac1f482b1039a075c05d85ef0266025c83283a5161e220c131831b20b62372099c1dd16ee042c4f8826281270064015801506de18ec01681930032180c01580150a5e024c15881cd03d2075c05d85f1080204cc83283a5012e22fc6a48501057e3b0c2828f0505da029c1c385a10b363eec2d28fb509322622099c193056200ac0e68019002a14bc0ee810b05a62772028c1331a1e0142093d34b10bd024e01681930032180c01580150a5e0ac40bf81cd007a468425e868325120774049810b8f3a2622049c603097a01a6944806080cf019c03480a5238d01a60338f2926e638da033c735057e))) (q (ReplayFast.packedGroup 6 0x3a40118017002a0aa405a8061019600ec90d40cb837a006205ac02d24b2008a016c019005a008c31080170476005417f802a805b005400c80170056008c31086031cce085401682b125ce154c45f8009035e18cc06580c905861a443238137060e232484382e71916139c55c92af1a9d00b601180191cce085400a80170056180c7bc82030c821af2011c0230032005c01680e101de02d416a82d702e902d615880e1002e036409180010c0a03bc316872b0d9a078a011c019002e00b407082b101b2048c30e80231a3a040201dcd631f6900b600c803b005a347405a403b805a006401d8d1d113100ee0168019002e187410392c902d100b600c8017002a00b401d806105aa23c2056c2b1003101864c1800100c1028600a80a105aa2cfc58f8f4116c102864ae89731e82253a030c95d06c2260a01dc01901d2008a016c0190046187400b81e50561008e00b8015004600ae0c0898305a6218a011c0170c3a086c06e81230561006600a802b00760064011848b00c200b4085803b0032008c245801500c200b4056802a805b008c00c848900560054245803b00c20284067802c81431884800917720a6146c8e08329104a34d4087815f05862a4454b8d68805b00ec00c8023091603c424980a10056005403080ff01ee00b207fc03b0032008c24580ff0056005403085ff0cb2432c8e0913d0942103c15185a50176046428783c5219e146403e40f780760064011848b002a0184192813301420f9418780ff01ee446420340f180760064011848b002a01840158321005901868958a868047006401d80f0803300ec01580610032008c7c780cfa38201442a1853d03da025a028c05117d1008e01d8e810c6e0066015806100460064067810b8a364704223853c819f00640158061004600ec056d1c1088e00b610085428033018401d8e81046200b430e80cf0a364004752830f0c6611543208019076a0d4c05640cf807608c47408f1d24d618740168061004600ac0678ea508aa134495a87450de642c4795810a822f0c945fd853c804700ec0118f1d1d02045c7c78117007601840118f1d1d0200ac8e0933a822f00ec03080231e3a3a0489980a111b204c479d40a1a49a29a2011c02b00c2470401580610bfe00ec05081170c42146c964926d22ee414c800913301ee124c7c78d35104a04c42ab83532116169408f80228267451452d4119a3ce29d208bc0a100764cec01d80a12592045c08c8131a2660cac18141198076028403092c901ee44cc08c8bcb1d5e0a34458411980764b2407f832109260f5c7d0804914d1045e0508061063a351207fc247151903de87f8a928143018401d8e81046218740509001061e18cc752864108aa05341da863706a600b4056d15f0b4a0cea050c03b046249ac740861d00c217fc0678637040e00b41da83e508ae13442d592f1067603fc18784130a79025e2ff85f90bea147c3118ad50041014608e933900a1018601d80152256025c01d801525924822021d41d088a0fb40088e63045100ee015806111c600ac03082a10076010c0fd80a103c245d48ae8c5704960d641aa93948143010c0308f1d007600540d191ea808700ac0308043012b078484e8368808700ac03082a11e3a00ec00a91eb022e059475a847b00d6010c67881190492425c72280ad031608f49f28ce3016e3d8c97287e480c300ac03080a10261018604a80f7007611d48a09475005600ec0988095174211d403085ab0266194c23981e7077a311c1ef812f14b645d408e8a750a32394c1f3813d899635da07bc03b012a46ec0988095077a03da099c02b233604c601d809508ea00548dd91ea812b00ac04a80a1007600540988165033e22a2098c095002a468a04ac02b00760254098811703c2311c23d806b094633c4056937e826300ac01d8095174204c431b81e722ba311c5498a7f00c2194c097830f07ae22c43ef8a7507360dac60086be826300ac8cd8094823342cc1a18d44812b00545438637007501463119392807700ac02888e3007600ac04a80a183c2028204ac03b002a2984000825314ed00ee028802b11c6014478e8a69012a014401591750a42457415081e104f600ec28f8021213a3c74289919b11e650dc3ef80d30bb60d5c53a86530b4a01f204ac0511e3a025a028c02b012a078402880a1a8720e3a028c05100560284245809517420af445840a1805602545d081e100a20464197919b22ba06e41c7830f1526028453440ad82be062c06981b08143028439f86cd067102863078f6d20aa3c3c5b14095802a014401580950142294c5308a8503be2a042d580ad000211641b684cb0f2a22a2056c0150159028604a84bd00a200ac03580e704fa028208fc001116104669648050812b014408f80e3002a4b2401581df15020054530861314ee2a1495a87410e5a2a1c000832b0c5901460158051067a02540f08ba1233606e41c78c4722ea144c03094750ca629a409785a711621f7c03e8a74812b014419e801523d501868df8a8c80a300ac08c805103c22e840308095071e45740dc8c47064a45d43ef8513161e194c5348a9314fe2a340978a750b4e13346bb4061805601445d081e1023218748ae81b9233645d4752830f0b7e1154623927b06a60d6403087df04964df4273909b053e0f5427e8bb5157204c453c90550e7e) (q (ReplayFast.packedGroup 6 0xd1c7cb86470312176c5d7811b1e32394c265806683131754014827482ff50e41c7863702fe24248298189213a18dca1c838f16ed06260198193044e062400089cc832705fc15441899b92336411a8d7c82ff18dca1c838f213a00cc8e085430a7e0c3c1948be90a26146c09c849502fe01dc0c480910fbe0bd44c6898f128e2af42d38c770b15062603b824d04da089c4c6898f128e42b438b86c3073a0e7c1b38abd07ae2ffc4bd417fa38214fc28d8495071e04e484e8279049a0bd44c6898f215a169c9174033806618dc15880a0806700cc18b817f15fe18dc050403382fe00cc4ad4187803644120bfc63702fe00cc050801d0036313a0c0c5ab0b5226120bfc637012d026e04d828b280d05ee0dd824e81f72bfc07d417986560c2a0bac08d285505a600091b3002e05ea0a7c0d901d62a8c0eb814f0ed90596317800282bb000476640f783b203da0acd34b11c905468508da30cd624ea0a7c25504be05c209cc0010b2204e400b8988829b0004924414784a209da0a2c3c31c7a23920a1c16304d104ee7968fc88273000411941338b46310414b8e208263000435b403f930225cc4ae803f160e44e495a897f0b4a25f402a8938807f1d1437987410e5a2574307897310fa00fc4c1845d16ca18b201fc98112e62574268803f128642c422f84570f92038c4a7403f92e62574647894f08ae04c401f8981140e0f044b4413189a247a404683e508ae3684187900320ea25a41b390f2807f1344046897f03062c1c4a7874508ae27b2009c6590bbe04c400980170cb2107c513908d06c60d945e282fb007e347419941318026005c55585088247005c04b411f800246ca009c509002606a46628131023e432c14e81228263004c4718f490141047e5e290ca8027196428384c1144e047c0138131219619642838a270a12130408f813306b606ac013908d06ca3c140098715116104ce32c8507098214240d590cb0266196484691db05f61c5405041338cb2141c2608a27023e009c098c8e3067a269a08fc6592196047c098814706c60f4417d8715018504c619e8cc52196423414580a1024704ec868411fa1964234145835b06ca0f440a38cc5015504660009106822f134439b9138822700042868a68821f1fec9fd8800821729f42b78a76820f0994543410198d6123a07fcc331caa39b207bc51d0bfe159c12c8c45178e0b74a0c8c9b239a158c711813681e3000417440dd8fda0b243dc40cf83da3302065c00124e5028600087e6812f00046064069800226b2033c98d13122af491b404580d2070432c80450f42057475f40458c86196403380690382025c865913d050a011474180a108e63e1c065800111fd032e32186030bf6000431240a18c06033c5c480bd14660d8c21e84430bf5019e03380692552032c05084c9090e432c067c3991711028610380a08197180c32a9191012d02b6000854e80cf07040568067064600e41d583b114ca451a034c1c100d219ac03380ad959e1474142406980d2028601e806680d317fc03486590f2e025a034c0ad1796070405083e11f7601a42ed40a1815a07045e58be9062e0c3c08b8f5d019616942d880d30d16030c5588455134202844cb40cb8bae176c323826702fa034c0c593bc8187000482140bf80020cc205ac0010b2102b60018ebe814311a42044097838209847dd8ebf0b6a1762033c1c103f2005c83d40618a2e38a433086e10dc61bec36085330b960e6a02fc3110afa27fa003c2e9000d014e2ff8e2c80a3110c21e8e628083061c95b403b802e07148fb829305b9008e01191f6805b4ef405280188057195c6d7402385120b7200cc0bf0559005625d8c8a800300643018001005a00542fb863f056200f4015802303b618f431d9177069624bc8d2900124961ac45f4800708e6019a015cd8f243a085c10a93731a660d347284015805a000400c80150a361e24158401580020064301802d237a005490e8e690379005600080190c0600b48de8623002e005401580ad00a600f401d81d7085a0084604855908f24e5201dc019002e00b400080ad007a188c18c81b70b9a486a016c019000200b400b803b0bea0ac40ed80510a7900ee00c802d00020ac400b803d03b6025c3c4402d8002006419b80238002006400b80150c6e00aa000c019002e008c01680011a3a400401d863f0c823df49a193450bbd00ee01186210002146c00c860320a6400402081db0e4e1d5c94540018032008c016920b0c42005c00a802b007618fc320800124360b0408991c68003006400b8015004600b4905802b01c200ec1588009000223c201dc019002a005c011802d241600ac30180e501aa03a467a828301421224158906500be301c0838aab17cd00b600c8017005a3474154802300760ac403080090d350006000868680c3005c90d8d630d3500ee030802d0046188400c8603016a34cc7278beb25324104004803a816b076c15840618032005c0168d1d0552008c73382b100121a6c01dc6210a36180c10a82450e4e4a2c93480c30eae127c1af402d805a006406a802301ca33d407480e10c42005c01d8e69016a0284030921b058204e439783450d3215b40628a4c80c3006400b802d01d202d405080d501ca008c01d8e69003e0514158821700120184168901b1cb5018600b80e90912028201dc019005a) (ReplayFast.packedGroup 6 0x171c829851b25d608e411f9293011606640cb80bb066232ec4018489005d02160428659011602e405180450cb2029c7cb93c9014102e604280450cb2022c05c8617221102e632c8e948147021407e90ca81174ba459740858cb201143cc84e10cb22cbc2ef80bd0f6101fe03f848901e501fe32c8d2b0cb2004c2eb404f80024902022c51d159e0114865404b8592064a022c51d0bfe011489e853d009e5122022c51d0cb2168464485b3213a09ac0258d2726361e8425a80448097427428e85a104d64d2c04c82a72756012c19e88df0185012e28e8475009601fc865808519122f1c2d9931b1a4e063c061408580fe17fc32c91d90cb210848c5838680ff147484e90cb0a7a0f1c7dd81b480971474025909d03d64ccc89e853d078e5122025c2b10c761474649865917b612d40b380170a7a01140da400d81d2030a004c00d0cb200240b28655005300042a78898801f1954050400d89720034014800f0c7a2f6c71f837914e20b8a023c633014100a625c837d1986472c2d0859f028605842fc8b9d095601fc07f400d801e0df425c800d0c7a129c32586031c7d0036004800f06fa43b40e48e7d06f20dd425c80470096239c89e84dd219600a40068d2b017236d41d883530ad24dc430c8331134d012e004800f06fa12e41bc8047020643b40e48e7d06ea3e5c9499260808f18f489184b2801f44540078c32802b17f430180a0801f17b495e800909722b447d74009801e002425c8c33010a0ea40518015175e0b745bd85da802b002425c80a91866022c1d4800105de516c660400f801230cc045800f02c60954a2d8020801f30ac9e583fa80130dd40518009175e0664667400980120de405184a70c7a12e476d800f1ce6351c01081e90141003e13d8275011609540104009802a0df4051810306f20dd4253863d0972006c0078cb31af60b8c5dd8baf010a09ec1d885df0c8a1964a2e804717924d4c311811d018214ec15780092435011e32c8d7b001e006c659863d0c8a51740d7918126a6188c29d8047055d00561be80a302060de41ba84a7099612e40468db1031a2ebc0258ff51ce600f41288021171a0ec406d80c7061e176c1d785a5002a3f8c22a80e508124a9c36540e580ce13dc95386ea8147159c0728e3f0e96028a072c4b9217212bc25583f91866022c6608bfd01ca0a6c00091f681cb12e425784ab07f230cc045863d22aa084c76d80e50141028e25c91550ace38fc1ba8379014605845d780e503d21622072ccc100420b6c0eb8274814712e431e85671c7e180c1bc915505c612b405182550be617e401080e5011615241d8419f82b648cc9554175898e05d20cdc1e1174200044774193800228ac0c9881701c2230a0c9c12b018505de0bb811b01e627ba0bbc11b01e6005c0bb82c90f8d05de165811b81e6000408d817714420b4c00b892a8313138c7d441819b4e01520bfc637018505de061811b000205dc1698637143a005c49341778236117c79d4135840e030a08dc0c302361204000811b02462024079880d1c8e2ac475286b90c8e20542f98811082e4ad4187873f0df20ee4103880e824711bc92a411b8186000440380f3101a18dc7a08808820f189c06140f3867a030e09180c2818b189c04bc00121c100de01b80c902e603ca029c0c30caa17f43d3902f0fdd00b6a0681068023004463a80971b5200b402980110236025c34288331165025e0088d56805b038404b8ab1237200b2029c01105ba0ac416f803d0192014c65681b30c29014e6d48011823631b41748011056200c40298dc1045a3622029c2e90022014c63680c5026a0ac40188d4c818b0044174805301c231b41588031023605dc8fb829702fe060473480c50662370c6c48d1901ba0ad492c89328303004402980e110e105fe008805301c22ac426b417780220ba402980e101d20ac401e8c6d24922eec5f081c10332313c14081771562143c2a781ca82ef31b417480110562014c9248bbb007a0704627828103320354074817f02ee0cc466281ca82ff31b417480110562014c92480d5006249645bf8dc301ba05de5e982fc81bb0604562405398da0ba400882b1006200f4924811b1e0a025c0208af3004a08ac3dd8ab10d721f3c5bf87cb0b56367c15a8d3080632e24011401181422ac40298011014231b4924811b00623c1492c8b7f01ba247c48d85ab1add037606e82e10b56028416486b9144903766cf82251b0a370c144908880a72aac008c2e902360374147828904560044029817e82df021c13b4053814205bc47d863f00a607dc13a405384ee05dc7eb83930cae014a0bfc11b01ba0a24115890b014a028423e910082df00f401b827311f5004606e80a50022006c0bf812b024200940b780f282ff046c06e828904560a5c14780a501421ee40bf81891c8d05be0b7945c8313029432b945d02de0e4a0bfc01b002244047698655109a247c09785a91b850376177906b0316052406e411b823605fc35c891c82ff046c0bf8da882371f9c08d81891f0236a20c4c2b10fcd05fe85182870d5a35845c382a882373b3415840dd804a0372033c001153e0b245288017129900ce2a1853f20a60ca401983f7023a315a019c0670a7e14848298033043a0bd2033c63700ce11ec04b40678c6e50e41c7817f006642742a190530652242429f8c5706c6)))) (q (q (ReplayFast.packedGroup 6 0x26449e48b5280ef3a4c830814b0da21b2c360870b1c4a1b745f284cb032e180c03b8b7915be2c6c47c91cf0c7e285c09c80eb212203640484077873a1c340d1807724b62da203bc07702961304060817c8347496c47b4197952622c43868a7f0f2a030a0a8c4c70c763cac7fa876d00160a840a8418f93221fa4326418d83d650e20c0d0191fb105fe2bb890481ef2d446cd81388077096407b803a82d718f4301815b1ce203ac06c825507f6024495e923124e1056663187391f9105160009304827702c402941278d062f1a08cc00700cd007e0408087011a329c0a9815704b241a40c0801f0d06049a073c0010d5101a6034862701ae047c08e84630196030c073830f02320834089847b18f1046606b80690c4e047c073830f0196030c08e84630ae202d47f38f3b0225039e06b8627000201a408f811d08c60cc407385710af602d404b816b1606044a073c0d70c4e01a408f811d08c643ea06bc0010c4e153c063c0e1018501a600080690a9d022607180c280b7131c02d83b101120dea058c2cb0256046a028c119150d001e09180c3000e0754003927f0c8e03a431880a080870a84050401f803e010a003c415000d010e29580c6800f014418a80e3000e11b45d380010c02035c6a88d4504ae51c405885b51b46010c13b85a318220d8c221842481af014418a8d511a8a014418a80e3000e2e9c300825728e2168405883830086187c0a240c784ae02c2028c051207603a4a12868081234f2c010405181c611b45d3800100a22d5c04880d71352031a06bc051012211b45ab831501c62e9c0008d4504aa31b49829226817731b4472409188da495418a80d701d2351c050405188da0d54028818b0b0501460488ba723a20c5400380010c02351400d80510e665172048c001174e038c1a380bb018e0c546a28ba701ce038c12a8090818f3b3c1788ad9177609ca05dcba723a20c54000819918a234a41744007974e000431f863b0c7a190c93f924b000d02c62ce93cd0b41024ea128002811715ec09c4049897a12fc607403b8a3a167404983c302b100d60298017005700ac3e0805301de1e8a015c0350056041c3e8805300921f2405d87a30f7a1f0c07592a908f203640a18ea90ade00ec3e58cf5252500d602487c9006a1f2c28a802b020e1f442b7814325521f0c045865507fe02c406391b90f45031e1ff87c70ea2063a01ac1070fa2014c3d187b705fe1eec02981070fa21ef43db87a325d61f1c1ff80490f9202c40998e1d0f8a3434901813a805700ac08387d08057014c30180490f921e8c3db87bd01d618fc06387c32552050c015817501b21f343418133006a075c469402b87fe1ef431f80c70f864aa40a1802b0f8e1edc3d1805300921f243df80b1060238244ff871d0f9a437c09ac5a51c4100ae02980490f924bac01587cb01620672063c7bd0c7e1e8c1ff80530c0601243e480bb0f7e02c4704873f1eda1f1c975906f0f96031c0a140bb8f7a18fc029802b1e821f1a024c0c3067a01240d187a2809306342e487c7060204d422a80c302fe1f0c02480bb022e1f2c3e685a517960d4c8af418d8186050c3e38135031a4aa43e14135826a1f0406187c7032e050c75386550f863a341f284570be2213c29e86cd1e11065e3d1819703473cac3db419781861ae42e487c7060204d43e0817f0f86115c02487ca831f1f1c3e083e5215d022e31d863d0f9a16bc045418d8c1e134422a89b08287247c085c143131e042c4bc863712c63d044aa80ef1101061e00082cc82ef006c681416783a213a20b2c001151d058692a87fe828f0a5c110410b828e1f3c165810a828f3d244c7814380023852085c0011261042631f851b0bfe47040428c0881ff09ac2ef40fd9eb63f7a00ec11d003a051c53c401d8002050c07f816114fe0074085816114fe267407e816514fa1c2c3a19054803b059c265814301fe058453f899d122e15dc2b98a7d14ee19549548d370c66042400e85f30012058c5c784b282cf050c07f8a21021e3a7439f871102c229fc0b2810b821605da0b2c16114fe26740dc91c122ba04bc07e8a7d215a09345f482e302ae229a0b0c99d0aea01342bc857114fa096448b91f114ed042e541810a828704740a18a7d20aa050ca298a7c828f49640bb4143956212340bb411d800245ba087c91700020b2451041038536051a025c097002e012c4c740ff9462005c0008a95059224da07ec65523d903ce03580c281cb01ac05040c1834a030a05dc5a9022d020e53a8a690176292a029c0f30182014c400820709021fec19e80830fe20c7c80785f31d1a3dd43e9808d0f4d014e02980c181e60cf4072405380a603cc3f882070ff60cf406092a9018503ce083880281cb041c40186370fe61fd47a087f881831fd43fc810710063db439f86cd172a1fcc240808315622002041c10710061fe41eb80830181031e18885150ade0ee4a2586f90835020e04187f708ea1fe42678e790ffa11bc35c40838a5e11bc2fe85c907d618f425b8eeb276a0c3c08787fd0696020c0c3876a81831fd47b687450de613c44ea84f881773f7c097407f838a3b3413a404580fe011425a8be701e502e627e8330814716bc0ff8cb722b1022e3df87c500fa1f32042d3470a7d0116022807f0a1e03ca022c07f008a19640428017227a432c90a83d30516) (q (ReplayFast.packedGroup 6 0x15bc4b586191fde259c05783d7274a115c077894a812301e4077809081a3245405f8143126a01e430882b30a5e04cc824896d13c614ca065c6370115028e2b980a2817f02fc01ac053059600d205fca83011502f60028657008a02343ea8fe4816b0764007408b80a600040458165002e4b3a042c14f010902ae27e82dd05be09740a980aa8117022c0b240b38b4a16ac0c9408b802e022a057d2fb12cd027e00b809b80a6068a045c05312e101ee95985a9035901e602988a5002e21e203ac053120501ce0298914803714ac00d825f04322f0c8e4406d802e011c000893305c6052c16e863f004647dc6368277052e01b424e8c931c4239c44bd89711c1e0562036c0010046005c7fa8882808f0b8c8e6827504f20a8c0b987810012430a016c311109500560ba8170800b034400285fd0c060392005c00105dd0016002800b2825001600a800b0492002c2fe8603000a00b47e8804704ea032a023c00b0bfe180c0df8046805b002c1258001037e00142f586a913564cd42ce8331005a31ea02ec05302850016002800b18c90016069800b18ba172c634855f00162e4462e835f18aa0edc05985450bfe17f430180530162017476c82f3000a0be43378c590cf202bc5df8f59001617fc300824b00e60e4403d40658ade022a02bcf0b164d011e6b381f2805b17ac2fe86a90b3a2dda013c11f0622013a005c5fd0186005402386490bd617f42f6806b01360274053806500160d2402b83c9079e027a005c00b017e180400580790136029c04e80a900d619242ff85eb0bce19146b98421016a334c155807504da09ac12c835f005a0eb4036802702da42fa016c5ff07020ddc15b400b808e01ac04d8065001600b405ac5eb280900b632284210bce35cc02385fd00ea00b45a88ca280eb17ac2f385ed0706125a005c09b0c8a002c1e685d7245200b403a400b80d6026c09585fd00161f8c1e99229027200b49148223175232746548c91190e364c2a6866d18861a9c11c80e7186a05ec626402d8bfe17f4301802c8017011c035809b00ca0ecc09586490bfa17b425583d5001615145a88c99174a328c6468c8301660be402e400b8bfa180c2df800b134d01e6023806b013601949ef807921a2029c04e86490bd617f42f683490792027e1e884ab17ea02fc5a88b77194901e61e790d080cb029c04e80a90912396c0328078813717ac2f380bd21561224640809b016a3ae45f7809f18fa03da05ac0bd091201ac32486450169026e05e8489190242ac03586490c8a026c05ac39703424c64117409b8bd6179c2fe8eb905562fbc21d809f013602d2069c5fd0c06025a05ec0470bfa180430180bd02263d0408f40bd8bfa180c08e40478bfa030c00a90d3008d02d65bb8c7a80eb17f42df8b771951011e05e80b50bfa01d409c80470bfa180c54991170b563c4205ac5fd0c0601d409c80470ade025a03ac5fd0c0602d403a80bd8bfe17f4301805080eb17ac02380bf2696334c2c384190ae2034c65485c507a20f3464e83b3190e324417c80f30d5e19fc03a839517b209b405e40f38e9e321a069c0470c0616ac06240bd8bd61d72023c5e70c8a180c07980bd008e349c3f1805720c502f607980d3017a179c2fe85ed002a349c07f87e3089204fc06140f380163e1c06985fd01e5034e2fe80d30185015e1e8805681ff10e49f040f785820cc2065c0cb134d034e07b9403054a11ec06993e081ef4874005920501ee11ec06840f7850e03dc000821e81ef034406993e31a4d034e9f8936e81a317f406140cf83023f5205cc98b05bd02662d287a88077076401d40958102021c62084fd19362aa40ab868280b316a402c408584b2054202cc7410c9d00ce68e8032808b130481f400f801e01140848d7b075e0f4c8848032808b011400780591af62cbc32a803383360282007c001021a02140198085012a042400780a9269e176a007c00f23ed025614d826b23ed021604a853f22ea18fc042815d05be0b7469b80d11fa24a2c0e24085812a14f404280990caa18643bb9450813345d40504085812a14fc8ba8045010a34dc0ab82e301fe09bc323865502fa2aac06991890202108a042c0950a7a0c5c6358acf010a38fc8e08045017200049248c6d06a22b6408182ef09ca06a404c40b98a7a0c5c6358acf010a14fc31f91c10bfe0b7c067878d1a6e06a4068876e812b02e416e80f7012a06d4007c00f01fd06d605c80f7012a0b7c69b8163286e50e40d480a081ef02e421482de8173053428d85f10bf238fc31f91c1008a17fc9a789db036a191c32a84ab074602669a7809905ce02e4a2280f6836b146c9a785f10bb20a8402341b380123b5c71f41af8a3a2e3c69a41ad8e86199c93a41ab8356005c53141ab80a6257a0d4c63f1db601142644193a0f204e208dd249179103ee1748c6d0061014e164805305aa064a029c11b01f6014c07480010c6e12347a48ab1156a2a947a08aac81f7046c07d925900a6000407088bd080622ea07dc053040e046c24682b11d4a07bc2f880e10a7a035418b80fa80a700040588053035228ac92c848d144a2ac451484030b56288c10386371e92286c50e8f51003906a611180ca834f191c72341a3800224a20cbc001143d024649f8311129501de03b89fd16ba2d7c53a85a9002e25c40bf813901221b4420440918e16) (ReplayFast.packedGroup 6 0x13a039c0090c7e01ec71f907305bd01be037802d012d01be08085c900e601bc1b380ed193501ce39f871d03b2014412c80b322b249d4093806901bd01be03780350dbe465c0898007023e126c0a58c9a80df329c080406d80020542023ce250e02063a021c5170a663ff437b83671c4a3804628403187da05040ce402d80123102011c445018500260168003000200b407f802d001203bc011402d8012011c016804304e900b6023806f001200c401681af26b204e402881cd0a2a009c00e853702021bdc6538e2527e600d2016c04700de0024080802d0272035c738803524720dac027402d808e04040048e710012011c0808665005a07ec050402d81ae011c007805100de00c40e6800905c6052c036816b010600b2036c63f008e33d406881770141011e0378031001218fc036804705c607340f581e903ae052c028807f01e6055c01a8021000201cc06b89d3010204e405f802d806a05ac0a7802d02c902062b983f080ff002403780010047008c05d406f801201bc029806c80df00c40808013816a0214028400984b2002465682b100860022005c0530229002612c801305b600246d880b500a2002c079801701ae01bc09c80b70ae605a491c406f80260b6c004806f11da01fa037c08100dd01fe12c80d70016002405a8051002e0b6c126801309fa2eec158815504de490c0be809922150026018800b04b2035c16d824d0012347402885db049a169443584cb0bbe191c03f84af095a0c243c2407f80fe00d2004c18d001200d406b80510bb61694435807f899e04c2005c10105b6004c005826f00df435c0be400b80de07ec12c80d7001e014412a824d0c7e002c17381950332090ca2280db2486488c885400b851e002a037c25901ae003c028825505b6093401880f104f60204043807f09fa176c2d28b7b0b6e4a8c03781390e16047401a874327e501fe03f8b8b01bd03c601e81f68063432c15080a101e20b9c15082a300620ac2078c659028e002a05bc3f10b5e18340e6910b049a011a009c18b028a004a05acc710169004e0788013031604bc0d880b704ee0b6c00092b6825f470c09780c2810b02140d9930c825f0534618401381e2196403c84ff0a06004c2ee40ff81120402041c0830dca183c77b40d780a6035c00b812e805f00bc07f4057805e015a0b6c02f052901b6017806c816700bc0594077805e01da041c02f0105012e017804a827300bc09c4063805e018a0b5c02f16a105a60178abc82cb00bc584415f805e2d220aec02f167505660178ae082a300bc54c414f805e2b920a4c02f15f504fe0178aec827b00bc4414137805e2352098c02f11d504ae0178a3a824f00bc5154115805e25ea086c02f16d50426017893c820f00bc4a34105805e269a081c02f1211040601788b081bf00bc49040d7805e2632069c02f11c1033601788c2819700bc4ab40c7805e2372062c02f16510246065809681170b6c8874069819a041202dc63b00b62aa45e39341178e0964045405d81a64be2017c0d701220004198802f0c4e014468e81b9014100be31380010a9e031c000802f0a9e01a431380c328760694244852f01420314035857b02be038c06f8169020201742ad8313022504060968d47034a1db404684c702fa143c0968e55154629c42cb9470815712ac01a4091800247d2026ceb307c602aa017c0010c4e030c2a780e1012214bc3138993110a181c03484c1009a000419880a1020218b4061845500d60694017815f0292037c08a83130d06061432e8ac70b3104060348885020e12240d2832d0a11024606b862701122212026c04d0af602444d240ff95862b049408a98805f0694035802f0f2903de289813d22f503ce25d815b1ce23bcc70e874b04a205ac26d8b8d18b613f2076c15704b2049c5e3859f02de148c1dd868c80a304c400b8050800b001489f40e7800a04da072c0052055036e0028b1481a7001421740d1800a302205fc005212102f60029244815b0014817409f800a419204dc00519e502460029288811f00145f9408b800a12a203dc00520dd01e6002919080eb0014325405b800a17ea01bc0530ed200aa001c00309024a8480740038186000c07480891139000e03a803701b603b402d8021030602340c2800280b70c7c26183b1011a05cc10c8002806f01d418f80e31e6e03bc72580db00b600dc10c4075815a030c07488b080bb189c0278017030d00d601a801700f2014c04d82cb008b03840154035811618dc09d8a5d006a29b40458207149e01147a0801c808b3d240454035806a027c0cb8035806a266c01a801700e900d60228017145e0acc01a805d00e7096416e91f724920a5c047405d808a005c01a8a41017e29cc0458611025e4acc39f87430e22199c02e801d25d629bc2b78ff7033901762d483d70ba100d603c808d017e011400b8a73056600d402e8175025e168c14c92e480bb022c2b7925914dd011602280bf00b901160028091011601e40228073012201e405f8611056601ec029893f017a25b42d4910b049a24d40118ff4817b001403c8635039a07a40eb879d1bf625aa03dc07b00a6259c4a58f4112b101ee048807901de323c52040458cae011405e807a819716a4097407b927e01ec574409180a60242057c1ad22b102461c880bf0116184403c8143122a032c4ac809101a2))) (q (ReplayFast.packedGroup 6 0x2c4015801501c20cfc1c98a8324b2003c2e28975005b16ac6924029802a005c029802d0052000c016801700a602c4015848d106500b6016801700a602c401580e9002a00bc0388003002e005402980b1005603a401782b5067e0e4c8c08ff1083a2a0c92c800f0b8a06ac2d58d96805f249c4958457124900b600b805301620112014c92b004f3cec493402385fa2fa45e5402180060d4418286a5034e02aa00fc2e91dda038406a924e8037005c06e4015867a000a009c0170ee23a8c342812901710036103800280131ae4001c00300120412001c0030013005c0298103002e014c004810880170c3c00a400980e6006c010801f004e003400180170016002416f80350052008c0098017027a002406b8051005a07a4158402d802618fc04d80f50272363c05180cc8053004c0638f4101a5003600680fe804f009c05e401f800200bc00d80090006005c014814b00e6014401080d7002618fc09e80cd014600b409b89d302720e9405e836b01a602fc00f80490076372a017c0290296006c009863f013e0334016c13113a6436c0698007018d00a6027801a804300b400dc001006200bc636801300520964019906911ca00e400d84d30042032464d4033806200bc9248466806300bc014825925ca4734982402f988200a6025807301ae014400980010202005c2d4813d015e033200fc0c7062204da00cc61100b1001e00381230032048c00380a101de00a200cc0170209004e31f801300f600bc0a9803302ae00c4045804301ae03b400f805505ca025403492e500320ab401e86831276334c07c862101ce423402d80e5081a0134023808f00b901569828ac700ed010e01780130062022c01981530c7e01ec03980510b0e0004924930526023fd402180550b52015c0a880af020e005c00140578b520dac6db4055805e004c018808b02a600049828ff505de0a4c2c3863f00f6492498081570066052c0a4805506d648e4001813901d6082a02ac9d302bd00c6044802f0066052c31f801300f601cc0288c4105ba035c126851700ae000c00b805f00621c5c38886e50e3a38a40b6814900aa173a02bc0d707ce031402b92ab0e221c7493a80cb002e047a00fc01f22a500be00980c1005d00c62c68fd900a900be00984c102fa0b8c13782b10005004e0098033009e004c018865b00f1004e0098c9b002600bc027c00905bd00be039805101ae01d401780130c7e04340a484cf06d648dc09c82e3049a095461c8717012e1b94075804f19de0342017c5c900ca004c0398051005e035c2d48061027e0dac03f899102ba1c4c00386cf00c64ddc033406181ae16a40398051099e0b8c126886a805f326c009c013005e04340a5865b015a000c077807300a2005c08a857d027e018c03383e71c12018438e80d7026a49d2017c02f0005019632d80ac805f0004009814b0266019426780d7005e3f2439f86df25223e0c03e806e8027052c0098081027e01b486d89d300dd0206040802d01ad020603980510012145c03e86e30e160b3c7ec407d86d6318c8cb928d0232057203bc16f127501d605680130cb501ce68e800280df053c003815880cb023407580d9177a2a8a009c0ad0caa00246208093002603640758aa2802702b432a801280bf023406c80eb177a309c01040558b520522027c10d1c2e057a023c49107f9010e248838a807712441c6403582c600d2019c15b006900c625d8034804f12d401a402387e600d2008c0170021007600b80fa802b115c19d400f802e042a002cea902c1000e00180970256003c037812a800704ac00a804f004600d42e4803300a218fc018806f023e009c06b809126b60f9c663851700060dac03f81391eb235dc00e80770226132c22a861f0696459c07b844b000a15a490b8f69272e083c8b28120802b008c01a85c900660144095806f01ae000c00e8101011a00540328f5902ce04b435d8021261a309461e815715e2029c1e691b128b9008e011804f007604ac06b80430c7a008c02784b900ea172401980510202011c089860f00a9011e3c5865a8087008c027803300a2019401d80d702ea040201dc5670255008e1c8803b004604aa01dc12b027200cc0288031004e0672018c04f0b9200cc028806f01ae024428b80070226183c03e80350046011c09c806500621c6c713801c8047013c02f85c90076001c08983ed00460c3c6fb8eeb003a11540394023806601442e4803b000e044c307806f01ae010c7ac81670045017e019805100de035c040804f0b92047c019805100de035c3c5834b003a0f5c02f80df0202187c0c48e051c0d0206089860f00aa0402039c3d7022d01560cf870b0e863c3a01dc5a500aa0242019c033012e01cc01d407f86d6135407e40739742028201dc139025601cc2e4803b01ae01fc06f85ab02fd01fe09c80d70a3216ac027807f022601f401a80810e862c1c8ab801d099635e462340818b56146403e803503c21c2c856824d188e39c4208407f81ae04e4027807f26b600d203fc13907e601fc1b392bd020101fe91b84cb18fe0402001d281009e000c039cf2b0201000e0958003023e0144940804f0b0e13c42e48101002a0f040328f59219a04440bc4003a502000c027400f8202002416e824d001201cc77980350c7e01ec07f811f003a035c00780510a2e0b7c986814b019e) (q (ReplayFast.packedGroup 4 0x2c002856f0032043c76291388017003c0018001002a00340088019002617c4087800b0a79001e029891a800b014c48c4001801e000409d80070009000e92a800280372ac400140198c72000a00bc48d000500467528002800f000c92f8485000e004200ac053122500160018a830c6e000c2469259258601ac86885f106ca108c35282fb0152027405383d9000a0aac8ba930d181d004e0298910802301ac0718423013a029c002400f8002000c31b800f00060054029801708aa123401580370596009a007c00f05d20ac46368053002e004c008802b00823ec401240118006014c00b800f1562050c00a82e900220ac401e801d039a046c9248c6d01d2496407080d516fe006c00f81b1004200640118aff062e44ba011c95d129e115c4b94019802e014c01792af003200a449d887080333f8437d80188037000c007924924b22dfc00a80e905d20354029801702860ac400e81cd014a06440c591cd1ce6093401181250036347401f8029255e0bda014c05312c225dc7a08952801f000c014848d005a003c00b87711736029c211402d80064964014c9cf001f000c00b8053016200ac007925903a5003e01880291a16005c02980b100560054070833f07264604690800309a22a0c92c800f0b8a00b40d54031800600a4685801700a6) (ReplayFast.packedGroup 0 0x800f002e04ea000c01b001e000400480070006005402981430b56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39099 : (runProg 6 (evenMask 217) (s39099,get4 s39099 0) p39099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h63 h64 h69 h74 h89 h94 h96 h100 h104 h116 h118 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s39099 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4796 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,(R Z5293 u22 22),Z938,Z938⟩,⟨(R (R Z2157 u46 46) u58 58),Z6268,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7834 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,(R Z4918 u14 14),Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5403 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2282 100),(R Z6636 u104 104),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3384⟩,⟨⟨Z503,(R Z5062 u22 22),Z503,Z503⟩,⟨(R u65 Z1695 65),Z5755,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z7024,Z2487,Z2487⟩,Z3784⟩,⟨⟨(R u7 Z716 7),Z5180,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1909,Z5968,Z1909,Z1909⟩,⟨Z2684,(R Z7536 u31 31),Z2684,Z2684⟩,Z4330⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4851,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z969,(R Z5320 u26 26),Z969,Z969⟩,⟨Z2207,(R Z6334 u16 16),Z2207,Z2207⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4942 u14 14) u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1221,Z5467,Z1221,Z1221⟩,⟨Z2330,(R Z6696 u116 116),Z2330,Z2330⟩,Z3503⟩,⟨⟨Z540,(R Z5086 u26 26),Z540,Z540⟩,⟨(R u100 Z1750 100),Z5779,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2542 121),(R Z7262 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3829⟩,⟨⟨Z791,(R (R Z5203 u22 22) u26 26),Z791,Z791⟩,⟨Z1955,Z6014,Z1955,Z1955⟩,⟨(R Z2770 u118 118),(R Z7630 u116 116),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4872,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),(R Z5365 u26 26),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2230,(R Z6432 u104 104),Z2230,Z2230⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z386 u104 104),(R Z4963 u14 14),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5504,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u126 Z2390 126),(R (R Z6791 u16 16) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3675⟩,⟨⟨(R u74 Z583 74),Z5141,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u100 Z1792 100),Z5807,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2611 u118 118),(R Z7419 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3883⟩,⟨⟨(R u65 Z843 65),(R (R Z5230 u22 22) u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R Z6060 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2873 u127 127),(R (R Z7728 u24 24) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4758⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4891,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1070 u69 69),(R Z5384 u26 26),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2252,(R Z6520 u24 24),Z2252,Z2252⟩,Z3320⟩,⟨⟨(R u74 Z478 74),(R Z5027 u14 14),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1497 u94 94),Z5715,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2434,(R Z6858 u104 104),Z2434,Z2434⟩,Z3737⟩,⟨⟨Z641,Z5161,Z641,Z641⟩,⟨(R (R u100 Z1868 100) u116 116),Z5841,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2659,(R (R Z7469 u16 16) u104 104),Z2659,Z2659⟩,Z4162⟩,⟨⟨Z903,(R Z5272 u22 22),Z903,Z903⟩,⟨(R Z2055 u36 36),(R Z6176 u16 16),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2939 57),(R (R Z7787 u31 31) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4777 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4804,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z945,(R Z5299 u22 22),Z945,Z945⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z6288 u116 116),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7843 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,(R (R (R Z4923 u14 14) u22 22) u29 29),Z291,Z291⟩,⟨(R u71 Z1163 71),(R Z5408 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2286 100),Z6652,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3422⟩,⟨⟨Z518,(R Z5071 u22 22),Z518,Z518⟩,⟨(R u65 Z1703 65),Z5759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u104 104),(R (R Z7191 u16 16) u24 24),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3793⟩,⟨⟨(R u71 Z736 71),Z5185,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1920 u69 69),Z5978,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2735,(R Z7584 u24 24),Z2735,Z2735⟩,Z4526⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4857,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R Z5324 u26 26),Z974,Z974⟩,⟨Z2214,(R (R Z6344 u16 16) u116 116),Z2214,Z2214⟩,(R u28 Z3080 28)⟩,⟨⟨(R u71 Z332 71),(R (R Z4946 u14 14) u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1230 u96 96),Z5473,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2339,(R Z6710 u116 116),Z2339,Z2339⟩,Z3519⟩,⟨⟨Z545,Z5094,Z545,Z545⟩,⟨(R u100 Z1754 100),Z5786,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2550 121),(R Z7267 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3858⟩,⟨⟨Z802,(R (R Z5208 u22 22) u29 29),Z802,Z802⟩,⟨(R Z1972 u104 104),(R Z6022 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2827 63),(R (R Z7701 u24 24) u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4741 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5370 u26 26),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2236,Z6468,Z2236,Z2236⟩,(R u126 Z3205 126)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4973 u14 14) u29 29),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5542 u29 29),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2396,(R Z6804 u116 116),Z2396,Z2396⟩,Z3696⟩,⟨⟨(R Z597 u92 92),Z5148,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1797 100),Z5814,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2620,(R (R Z7438 u16 16) u24 24),Z2620,Z2620⟩,(R Z3982 u22 22)⟩,⟨⟨(R u65 Z856 65),(R Z5258 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),Z6074,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,(R (R Z7732 u24 24) u116 116),Z2878,Z2878⟩,Z4762⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4896,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1075 u69 69),(R Z5388 u26 26),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2261,(R Z6530 u24 24),Z2261,Z2261⟩,Z3337⟩,⟨⟨(R u74 Z482 74),(R Z5037 u14 14),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5728,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2450 u127 127),Z6878,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3756⟩,⟨⟨(R Z649 u69 69),Z5166,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1876,Z5848,Z1876,Z1876⟩,⟨(R Z2663 u116 116),(R (R (R Z7481 u16 16) u104 104) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4226 u22 22)⟩,⟨⟨Z907,(R Z5277 u22 22),Z907,Z907⟩,⟨(R u57 Z2095 57),Z6208,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2950 121),(R (R Z7792 u31 31) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4781 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4808,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,(R Z5305 u22 22),Z952,Z952⟩,⟨(R u74 Z2175 74),(R Z6304 u16 16),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7851 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4931 u14 14) u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1171 71),(R Z5413 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R Z6666 u116 116),Z2295,Z2295⟩,Z3428⟩,⟨⟨Z523,(R Z5078 u26 26),Z523,Z523⟩,⟨Z1729,Z5768,Z1729,Z1729⟩,⟨(R Z2506 u104 104),(R Z7199 u16 16),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3803⟩,⟨⟨(R u71 Z745 71),(R (R Z5193 u22 22) u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,(R Z5986 u24 24),Z1924,Z1924⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7600 u31 31) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4590⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4863,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u28 Z984 28),(R (R Z5333 u26 26) u29 29),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2220,(R Z6368 u31 31),Z2220,Z2220⟩,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z338 7),(R (R Z4950 u14 14) u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5484,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2346,(R Z6726 u104 104),Z2346,Z2346⟩,Z3645⟩,⟨⟨(R u28 Z556 28),Z5099,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1758,Z5793,Z1758,Z1758⟩,⟨Z2576,Z7289,Z2576,Z2576⟩,Z3862⟩,⟨⟨(R Z808 u96 96),(R Z5214 u22 22),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6038,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2852,(R Z7712 u24 24),Z2852,Z2852⟩,(R Z4746 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R Z5375 u26 26),Z1051,Z1051⟩,⟨Z2240,(R (R Z6500 u24 24) u31 31),Z2240,Z2240⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z5003 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1404 28),(R Z5562 u29 29),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 Z2407 63),Z6817,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3712⟩,⟨⟨(R Z625 u29 29),Z5152,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1817,Z5821,Z1817,Z1817⟩,⟨Z2635,(R (R Z7443 u16 16) u24 24),Z2635,Z2635⟩,Z4018⟩,⟨⟨Z891,(R Z5263 u22 22),Z891,Z891⟩,⟨(R u71 Z2022 71),(R Z6084 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z7775 u31 31),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,Z4766⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4904 u14 14) u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5393 u26 26),Z1114,Z1114⟩,⟨Z2272,(R Z6580 u31 31),Z2272,Z2272⟩,Z3353⟩,⟨⟨(R u74 Z486 74),(R Z5045 u14 14),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1605 u127 127),Z5740,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,(R Z6912 u104 104),Z2454,Z2454⟩,Z3761⟩,⟨⟨Z680,Z5170,Z680,Z680⟩,⟨Z1897,Z5858,Z1897,Z1897⟩,⟨Z2668,(R (R Z7486 u16 16) u116 116),Z2668,Z2668⟩,(R Z4278 u26 26)⟩,⟨⟨Z911,(R Z5282 u22 22),Z911,Z911⟩,⟨(R u121 Z2119 121),Z6232,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R (R Z7796 u31 31) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4788 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4816 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R Z5316 u26 26),Z964,Z964⟩,⟨Z2189,(R Z6324 u16 16),Z2189,Z2189⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4935 u14 14) u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1209,Z5462,Z1209,Z1209⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6678 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3489⟩,⟨⟨Z531,(R Z5082 u26 26),Z531,Z531⟩,⟨Z1743,Z5774,Z1743,Z1743⟩,⟨(R u57 Z2518 57),(R Z7244 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨(R u71 Z751 71),(R (R Z5199 u22 22) u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨Z2764,Z7614,Z2764,Z2764⟩,Z4642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R (R Z5337 u26 26) u29 29),Z997,Z997⟩,⟨Z2224,(R Z6408 u24 24),Z2224,Z2224⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u71 Z363 71),(R Z4959 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨(R u126 Z2382 126),(R Z6762 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663⟩,⟨⟨(R u74 Z576 74),(R Z5109 u29 29),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R Z1788 u36 36),Z5799,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7368 u31 31) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u1 Z814 1),(R (R Z5224 u22 22) u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),Z6048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2858,(R (R Z7723 u24 24) u104 104),Z2858,Z2858⟩,(R Z4752 u26 26)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4886,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1058,(R Z5379 u26 26),Z1058,Z1058⟩,⟨Z2245,(R Z6510 u24 24),Z2245,Z2245⟩,(R u126 Z3304 126)⟩,⟨⟨(R u74 Z472 74),(R Z5015 u14 14),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u28 Z1414 28),(R Z5577 u29 29),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2428,(R Z6838 u24 24),Z2428,Z2428⟩,Z3719⟩,⟨⟨Z632,Z5157,Z632,Z632⟩,⟨(R u100 Z1859 100),Z5830,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2655,(R (R Z7458 u16 16) u31 31),Z2655,Z2655⟩,(R Z4062 u14 14)⟩,⟨⟨Z897,(R Z5268 u22 22),Z897,Z897⟩,⟨(R Z2051 u36 36),(R Z6094 u116 116),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z2926 u116 116) u118 118),(R (R Z7780 u31 31) u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩,(R Z4773 u22 22)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4913 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5398 u26 26),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2276 100),(R (R Z6596 u31 31) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3373⟩,⟨⟨(R u74 Z490 74),(R Z5054 u14 14),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u1 Z1672 1),Z5745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7003 u31 31),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u74 Z691 74),Z5175,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1902,Z5869,Z1902,Z1902⟩,⟨Z2675,(R Z7499 u116 116),Z2675,Z2675⟩,(R Z4294 u26 26)⟩,⟨⟨Z915,(R Z5288 u22 22),Z915,Z915⟩,⟨(R u121 Z2126 121),Z6248,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z7820,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4792 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4797 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5294 u22 22),Z940,Z940⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6272,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7837,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z288,(R Z4919 u14 14),Z288,Z288⟩,⟨(R u7 Z1148 7),(R Z5404 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2283 100),Z6642,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3385⟩,⟨⟨Z514,(R Z5065 u22 22),Z514,Z514⟩,⟨(R u65 Z1698 65),Z5756,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z7031,Z2493,Z2493⟩,Z3786⟩,⟨⟨(R u7 Z720 7),Z5181,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1911,(R Z5970 u16 16),Z1911,Z1911⟩,⟨(R Z2689 u36 36),(R Z7538 u31 31),(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4852,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R Z5321 u26 26),Z970,Z970⟩,⟨Z2210,(R Z6338 u16 16),Z2210,Z2210⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4943 u14 14) u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,Z5468,Z1224,Z1224⟩,⟨Z2332,(R Z6702 u116 116),Z2332,Z2332⟩,Z3505⟩,⟨⟨Z541,Z5091,Z541,Z541⟩,⟨(R u100 Z1751 100),Z5780,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2544 121),(R (R Z7263 u31 31) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩,⟨⟨Z795,(R (R Z5204 u22 22) u26 26),Z795,Z795⟩,⟨Z1957,Z6016,Z1957,Z1957⟩,⟨Z2771,Z7631,Z2771,Z2771⟩,(R Z4733 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5366 u26 26),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2232,(R Z6442 u116 116),Z2232,Z2232⟩,(R u126 Z3198 126)⟩,⟨⟨Z387,(R Z4964 u14 14),Z387,Z387⟩,⟨(R (R Z1390 u89 89) u92 92),Z5506,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u126 Z2391 126),Z6793,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3677⟩,⟨⟨(R u74 Z585 74),Z5142,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u100 Z1793 100),Z5808,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R (R Z7435 u16 16) u24 24) u31 31),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3884⟩,⟨⟨(R u65 Z847 65),(R (R Z5231 u22 22) u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R Z6066 u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2875 u127 127),(R Z7729 u24 24),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4759⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4892,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1072 u69 69),(R Z5385 u26 26),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2254,(R Z6524 u24 24),Z2254,Z2254⟩,Z3322⟩,⟨⟨(R u74 Z479 74),(R Z5029 u14 14),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5717,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2438,Z6866,Z2438,Z2438⟩,Z3738⟩,⟨⟨Z644,Z5162,Z644,Z644⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5843,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R Z2660 u116 116),(R (R Z7472 u16 16) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4182⟩,⟨⟨Z904,(R Z5273 u22 22),Z904,Z904⟩,⟨Z2083,(R Z6192 u24 24),Z2083,Z2083⟩,⟨(R u57 Z2940 57),(R (R Z7788 u31 31) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4778 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z947,(R Z5300 u22 22),Z947,Z947⟩,⟨Z2164,Z6292,Z2164,Z2164⟩,⟨(R u57 Z3021 57),(R (R Z7846 u104 104) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z292,(R (R Z4926 u14 14) u22 22),Z292,Z292⟩,⟨(R u71 Z1165 71),(R Z5409 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2287,(R Z6656 u104 104),Z2287,Z2287⟩,Z3424⟩,⟨⟨Z519,(R Z5073 u26 26),Z519,Z519⟩,⟨(R u65 Z1704 65),Z5761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2503,(R (R Z7193 u16 16) u31 31),Z2503,Z2503⟩,Z3799⟩,⟨⟨(R u71 Z739 71),Z5187,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1921 u69 69),Z5980,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7586 u24 24) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4554⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z978 28),(R Z5325 u26 26),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2216,(R Z6348 u16 16),Z2216,Z2216⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4947 u14 14) u26 26),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1232 u96 96),Z5477,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2342,(R Z6712 u116 116),Z2342,Z2342⟩,Z3613⟩,⟨⟨Z546,Z5095,Z546,Z546⟩,⟨Z1755,Z5790,Z1755,Z1755⟩,⟨(R u121 Z2551 121),(R Z7278 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3859⟩,⟨⟨(R Z805 u96 96),(R Z5211 u22 22),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6024 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z2830 63),(R (R Z7702 u24 24) u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4742 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5371 u26 26),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2237,(R Z6476 u104 104),Z2237,Z2237⟩,(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4974 u14 14) u29 29),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5546 u29 29),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2401,(R Z6807 u24 24),Z2401,Z2401⟩,Z3707⟩,⟨⟨Z599,Z5149,Z599,Z599⟩,⟨(R u100 Z1799 100),Z5817,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2623,(R (R (R Z7439 u16 16) u24 24) u104 104),Z2623,Z2623⟩,(R Z3986 u26 26)⟩,⟨⟨(R Z859 u89 89),(R Z5259 u22 22),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u71 Z2018 71),Z6076,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,(R Z7770 u31 31),Z2884,Z2884⟩,Z4763⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4898,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1103,(R Z5390 u26 26),Z1103,Z1103⟩,⟨Z2269,(R Z6532 u24 24),Z2269,Z2269⟩,Z3341⟩,⟨⟨(R u74 Z483 74),(R Z5040 u14 14),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5730,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6879 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3758⟩,⟨⟨(R Z650 u69 69),Z5167,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1879,Z5850,Z1879,Z1879⟩,⟨(R Z2664 u116 116),(R Z7483 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4246 u22 22)⟩,⟨⟨Z908,(R Z5278 u22 22),Z908,Z908⟩,⟨(R u121 Z2112 121),Z6212,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),(R Z7793 u31 31),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4782 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R Z5307 u22 22),Z954,Z954⟩,⟨(R u74 Z2177 74),(R (R Z6308 u16 16) u24 24),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3032 57),(R Z7852 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4932 u14 14) u22 22),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1172 71),(R Z5415 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z6672,Z2310,Z2310⟩,Z3430⟩,⟨⟨Z525,(R Z5079 u26 26),Z525,Z525⟩,⟨(R u100 Z1739 100),Z5769,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2507,(R (R Z7200 u16 16) u116 116),Z2507,Z2507⟩,Z3805⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5194 u22 22) u26 26) u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,(R Z5988 u24 24),Z1925,Z1925⟩,⟨Z2757,(R Z7601 u31 31),Z2757,Z2757⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z985 28),(R (R Z5334 u26 26) u29 29),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2221,Z6374,Z2221,Z2221⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u7 Z341 7),(R (R Z4952 u14 14) u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨Z2347,(R Z6749 u16 16),Z2347,Z2347⟩,Z3647⟩,⟨⟨(R u28 Z566 28),Z5100,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1763,Z5794,Z1763,Z1763⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7296 u16 16) u24 24),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R Z809 u96 96),(R Z5215 u22 22),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1977,(R Z6042 u16 16),Z1977,Z1977⟩,⟨Z2854,(R (R Z7713 u24 24) u104 104),Z2854,Z2854⟩,(R Z4748 u14 14)⟩⟩,⟨⟨⟨Z141,Z4883,Z141,Z141⟩,⟨Z1053,(R Z5376 u26 26),Z1053,Z1053⟩,⟨Z2241,(R Z6504 u24 24),Z2241,Z2241⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z467 74),(R Z5005 u14 14),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5566 u29 29),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2408,(R Z6835 u24 24),Z2408,Z2408⟩,Z3713⟩,⟨⟨Z628,Z5153,Z628,Z628⟩,⟨(R u100 Z1846 100),Z5826,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2639,(R (R Z7453 u16 16) u31 31),Z2639,Z2639⟩,Z4022⟩,⟨⟨Z892,(R Z5264 u22 22),Z892,Z892⟩,⟨(R u71 Z2023 71),Z6086,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R Z7777 u31 31) u104 104),(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩,(R (R Z4768 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4905 u14 14) u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5394 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2273 100),(R (R Z6584 u31 31) u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3355⟩,⟨⟨(R u74 Z487 74),(R Z5048 u14 14),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1659,Z5741,Z1659,Z1659⟩,⟨Z2459,Z6925,Z2459,Z2459⟩,Z3762⟩,⟨⟨(R u74 Z683 74),Z5172,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1898,Z5860,Z1898,Z1898⟩,⟨Z2670,(R Z7487 u16 16),Z2670,Z2670⟩,(R Z4282 u26 26)⟩,⟨⟨Z912,(R Z5283 u22 22),Z912,Z912⟩,⟨(R u121 Z2121 121),(R Z6234 u16 16),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z7807,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4789 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4817 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R Z5317 u26 26),Z966,Z966⟩,⟨Z2194,(R Z6328 u16 16),Z2194,Z2194⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4937 u14 14) u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5464,Z1212,Z1212⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6680 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z532,(R Z5083 u26 26),Z532,Z532⟩,⟨Z1744,Z5775,Z1744,Z1744⟩,⟨(R u121 Z2535 121),(R Z7258 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3826⟩,⟨⟨Z754,(R (R Z5200 u22 22) u26 26),Z754,Z754⟩,⟨(R (R Z1945 u46 46) u54 54),Z6004,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u118 118),Z7615,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4869,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R Z5338 u26 26) u29 29),Z999,Z999⟩,⟨Z2225,(R Z6416 u31 31),Z2225,Z2225⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z365 71),(R Z4960 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,Z5497,Z1386,Z1386⟩,⟨(R u126 Z2384 126),(R (R Z6784 u16 16) u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3665⟩,⟨⟨Z577,(R Z5111 u29 29),Z577,Z577⟩,⟨(R Z1789 u36 36),Z5800,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2596,(R Z7369 u31 31),Z2596,Z2596⟩,Z3880⟩,⟨⟨(R u1 Z817 1),(R (R Z5225 u22 22) u29 29),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,(R (R Z7724 u24 24) u104 104),Z2863,Z2863⟩,Z4753⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4887,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1060,(R Z5380 u26 26),Z1060,Z1060⟩,⟨Z2246,(R Z6512 u24 24),Z2246,Z2246⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u74 Z473 74),(R Z5017 u14 14),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1487,(R Z5578 u29 29),Z1487,Z1487⟩,⟨Z2429,(R (R Z6854 u31 31) u116 116),Z2429,Z2429⟩,Z3722⟩,⟨⟨Z635,Z5158,Z635,Z635⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5832,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2656,(R (R (R Z7459 u16 16) u31 31) u116 116),Z2656,Z2656⟩,(R Z4082 u14 14)⟩,⟨⟨Z899,(R Z5269 u22 22),Z899,Z899⟩,⟨(R Z2052 u36 36),Z6098,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z7781 u31 31),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,(R Z4774 u22 22)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4914 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5399 u26 26),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u100 Z2277 100),(R Z6598 u31 31),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3375⟩,⟨⟨(R u74 Z491 74),(R (R Z5057 u22 22) u26 26),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u65 Z1689 65),Z5750,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7005 u31 31),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3778⟩,⟨⟨(R u74 Z696 74),Z5176,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1903,Z5954,Z1903,Z1903⟩,⟨Z2677,(R (R Z7520 u24 24) u116 116),Z2677,Z2677⟩,(R Z4298 u26 26)⟩,⟨⟨Z916,(R Z5289 u22 22),Z916,Z916⟩,⟨(R u121 Z2128 121),(R Z6252 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R Z2964 u89 89) 121),Z7827,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩,(R Z4793 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4802,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,(R Z5295 u22 22),Z942,Z942⟩,⟨(R (R Z2160 u10 10) u58 58),Z6280,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨Z3018,Z7839,Z3018,Z3018⟩⟩,⟨⟨Z289,(R (R (R Z4921 u14 14) u22 22) u26 26),Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z5405 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2284,Z6644,Z2284,Z2284⟩,Z3386⟩,⟨⟨Z515,(R Z5066 u22 22),Z515,Z515⟩,⟨(R u65 Z1700 65),Z5757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2499,(R Z7032 u116 116),Z2499,Z2499⟩,Z3787⟩,⟨⟨(R u7 Z723 7),Z5183,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1914,(R Z5972 u16 16),Z1914,Z1914⟩,⟨(R Z2691 u36 36),Z7563,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z972 28),(R Z5322 u26 26),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2212,(R Z6340 u16 16),Z2212,Z2212⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z4944 u14 14) u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1227,Z5470,Z1227,Z1227⟩,⟨Z2334,Z6706,Z2334,Z2334⟩,Z3506⟩,⟨⟨Z543,Z5092,Z543,Z543⟩,⟨(R u100 Z1752 100),Z5781,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),(R Z7264 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3831⟩,⟨⟨Z797,(R (R Z5205 u22 22) u26 26),Z797,Z797⟩,⟨Z1959,Z6018,Z1959,Z1959⟩,⟨Z2825,(R Z7656 u31 31),Z2825,Z2825⟩,(R (R Z4734 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1019 u116 116),(R Z5368 u26 26),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2233,(R Z6452 u24 24),Z2233,Z2233⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4969 u14 14) u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z5537 u29 29),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u126 Z2393 126),(R Z6795 u24 24),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨(R u74 Z587 74),Z5144,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u100 Z1794 100),Z5809,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2613,(R (R Z7436 u16 16) u24 24),Z2613,Z2613⟩,Z3885⟩,⟨⟨(R u65 Z849 65),(R (R Z5232 u22 22) u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z6068 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2876 u127 127),(R (R Z7730 u24 24) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4760⟩⟩,⟨⟨⟨Z184,Z4894,Z184,Z184⟩,⟨(R Z1073 u69 69),(R Z5386 u26 26),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2255,(R (R Z6526 u24 24) u116 116),Z2255,Z2255⟩,Z3326⟩,⟨⟨(R u74 Z480 74),(R Z5034 u14 14),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1590,Z5723,Z1590,Z1590⟩,⟨Z2440,Z6868,Z2440,Z2440⟩,Z3739⟩,⟨⟨(R Z646 u69 69),Z5163,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5844,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2661 u116 116),(R Z7478 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4190 u22 22) u26 26)⟩,⟨⟨Z905,(R Z5274 u22 22),Z905,Z905⟩,⟨(R u57 Z2086 57),(R Z6200 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),(R (R (R Z7789 u31 31) u104 104) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4779 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z948,(R Z5301 u22 22),Z948,Z948⟩,⟨(R u74 Z2166 74),(R Z6294 u16 16),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7849 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z293,(R (R Z4927 u14 14) u22 22),Z293,Z293⟩,⟨(R u71 Z1167 71),(R Z5410 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2288 100),Z6662,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3425⟩,⟨⟨Z520,(R (R Z5074 u26 26) u29 29),Z520,Z520⟩,⟨Z1706,Z5763,Z1706,Z1706⟩,⟨(R Z2504 u104 104),(R Z7195 u16 16),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3800⟩,⟨⟨(R u71 Z740 71),Z5188,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1922 u69 69),Z5982,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7598 u31 31),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z979 28),(R (R Z5330 u26 26) u29 29),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2217,(R Z6360 u24 24),Z2217,Z2217⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z334,(R (R Z4948 u14 14) u26 26),Z334,Z334⟩,⟨(R Z1233 u96 96),Z5478,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2344,Z6723,Z2344,Z2344⟩,Z3642⟩,⟨⟨(R u28 Z554 28),Z5096,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1756,Z5791,Z1756,Z1756⟩,⟨Z2556,Z7287,Z2556,Z2556⟩,Z3860⟩,⟨⟨Z806,(R Z5212 u22 22),Z806,Z806⟩,⟨(R (R Z1974 u104 104) u118 118),Z6034,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2832,(R (R Z7704 u24 24) u31 31),Z2832,Z2832⟩,(R Z4743 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5373 u26 26),Z1023,Z1023⟩,⟨Z2238,(R Z6486 u116 116),Z2238,Z2238⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4977 u14 14) u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5552 u29 29),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2402,Z6811,Z2402,Z2402⟩,Z3708⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5150,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1805,Z5818,Z1805,Z1805⟩,⟨Z2632,(R (R Z7440 u16 16) u24 24),Z2632,Z2632⟩,Z3990⟩,⟨⟨Z864,(R Z5261 u22 22),Z864,Z864⟩,⟨(R u71 Z2019 71),Z6078,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7773 u31 31),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4764⟩⟩,⟨⟨⟨Z188,Z4899,Z188,Z188⟩,⟨Z1105,(R Z5391 u26 26),Z1105,Z1105⟩,⟨(R u100 Z2270 100),(R Z6572 u31 31),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3351⟩,⟨⟨(R u74 Z484 74),(R Z5042 u14 14),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5736,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2452 u127 127),Z6909,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3759⟩,⟨⟨(R Z651 u69 69),Z5168,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1893,Z5854,Z1893,Z1893⟩,⟨Z2665,(R (R Z7484 u16 16) u116 116),Z2665,Z2665⟩,(R Z4254 u26 26)⟩,⟨⟨Z909,(R Z5280 u22 22),Z909,Z909⟩,⟨(R u121 Z2115 121),(R Z6216 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),(R (R Z7794 u31 31) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4784 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z5308 u22 22),Z958,Z958⟩,⟨(R u74 Z2180 74),(R (R Z6316 u16 16) u31 31),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4933 u14 14) u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5424 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6674 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3441⟩,⟨⟨Z526,(R Z5080 u26 26),Z526,Z526⟩,⟨(R u100 Z1740 100),Z5771,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),(R Z7201 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨(R u71 Z748 71),(R (R Z5197 u22 22) u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1928,(R Z5996 u31 31),Z1928,Z1928⟩,⟨Z2758,(R Z7602 u31 31),Z2758,Z2758⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4865,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R (R Z5335 u26 26) u29 29),Z986,Z986⟩,⟨Z2222,(R Z6394 u116 116),Z2222,Z2222⟩,(R Z3120 u92 92)⟩,⟨⟨(R u71 Z361 71),(R Z4955 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1349 28),Z5491,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2377 126),Z6757,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3649⟩,⟨⟨(R u74 Z573 74),(R Z5107 u29 29),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1765,Z5796,Z1765,Z1765⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7304 u16 16),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R Z810 u96 96),(R Z5216 u22 22),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1981 7),(R Z6044 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,(R Z7717 u24 24),Z2855,Z2855⟩,(R Z4749 u14 14)⟩⟩,⟨⟨⟨Z162,Z4884,Z162,Z162⟩,⟨Z1054,(R Z5377 u26 26),Z1054,Z1054⟩,⟨Z2242,(R Z6506 u24 24),Z2242,Z2242⟩,(R u126 Z3301 126)⟩,⟨⟨(R u74 Z469 74),(R Z5010 u14 14),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5572 u29 29),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u63 Z2413 63),(R Z6836 u24 24),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3716⟩,⟨⟨Z629,Z5154,Z629,Z629⟩,⟨(R u100 Z1848 100),Z5828,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2651,(R (R (R Z7456 u16 16) u31 31) u104 104),Z2651,Z2651⟩,Z4042⟩,⟨⟨Z894,(R Z5265 u22 22),Z894,Z894⟩,⟨(R Z2024 u104 104),Z6088,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2913,(R Z7778 u31 31),Z2913,Z2913⟩,(R Z4769 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4906 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5395 u26 26),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2274,(R Z6588 u31 31),Z2274,Z2274⟩,Z3359⟩,⟨⟨(R u74 Z488 74),(R Z5049 u14 14),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u1 Z1663 1),Z5743,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6935 u16 16) u24 24),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3763⟩,⟨⟨(R u74 Z685 74),Z5173,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1899,Z5864,Z1899,Z1899⟩,⟨Z2671,(R (R Z7488 u16 16) u116 116),Z2671,Z2671⟩,(R Z4286 u26 26)⟩,⟨⟨Z913,(R Z5285 u22 22),Z913,Z913⟩,⟨(R u121 Z2123 121),(R Z6236 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2958 121),(R Z7817 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4790 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4820 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,(R Z5318 u26 26),Z967,Z967⟩,⟨Z2196,(R (R Z6330 u16 16) u104 104),Z2196,Z2196⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1215,Z5465,Z1215,Z1215⟩,⟨Z2326,(R (R Z6682 u104 104) u116 116),Z2326,Z2326⟩,Z3500⟩,⟨⟨Z535,(R Z5084 u26 26),Z535,Z535⟩,⟨Z1746,Z5776,Z1746,Z1746⟩,⟨(R u121 Z2538 121),(R Z7259 u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3827⟩,⟨⟨Z785,(R (R Z5201 u22 22) u26 26),Z785,Z785⟩,⟨(R (R Z1949 u46 46) u54 54),Z6008,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2767 u118 118),Z7627,(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z4654⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4870,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1002,(R Z5363 u26 26),Z1002,Z1002⟩,⟨Z2226,Z6424,Z2226,Z2226⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z366 71),(R Z4961 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,Z5499,Z1387,Z1387⟩,⟨(R u126 Z2386 126),(R Z6789 u16 16),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3670⟩,⟨⟨Z579,(R Z5113 u29 29),Z579,Z579⟩,⟨(R Z1790 u36 36),Z5803,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7392,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3881⟩,⟨⟨(R u1 Z823 1),(R (R Z5228 u22 22) u29 29),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),Z6054,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,(R (R Z7726 u24 24) u104 104),Z2864,Z2864⟩,(R Z4754 u29 29)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4889,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1064,(R Z5382 u26 26),Z1064,Z1064⟩,⟨Z2248,(R (R Z6514 u24 24) u104 104),Z2248,Z2248⟩,Z3318⟩,⟨⟨(R u74 Z476 74),(R Z5019 u14 14),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5581 u29 29),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2431,(R Z6855 u31 31),Z2431,Z2431⟩,Z3733⟩,⟨⟨Z637,Z5159,Z637,Z637⟩,⟨(R (R u100 Z1866 100) u104 104),Z5833,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2657,(R (R Z7460 u16 16) u31 31),Z2657,Z2657⟩,(R Z4086 u14 14)⟩,⟨⟨Z901,(R Z5270 u22 22),Z901,Z901⟩,⟨(R Z2053 u36 36),Z6172,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2928 u104 104) u118 118),(R Z7783 u31 31),(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩,(R Z4775 u22 22)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4915 u14 14),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1129,(R Z5400 u26 26),Z1129,Z1129⟩,⟨Z2278,(R Z6600 u31 31),Z2278,Z2278⟩,Z3380⟩,⟨⟨(R u74 Z492 74),(R Z5058 u22 22),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u65 Z1692 65),Z5753,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,(R Z7006 u31 31),Z2481,Z2481⟩,Z3780⟩,⟨⟨(R Z702 u94 94),Z5178,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1905,Z5962,Z1905,Z1905⟩,⟨Z2679,(R Z7521 u24 24),Z2679,Z2679⟩,(R Z4302 u26 26)⟩,⟨⟨Z917,(R Z5290 u22 22),Z917,Z917⟩,⟨Z2131,(R Z6260 u31 31),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7830 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4794 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5296 u22 22),Z943,Z943⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6284,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7841,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z290,(R (R Z4922 u14 14) u22 22),Z290,Z290⟩,⟨(R u71 Z1161 71),(R Z5406 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2285 100),(R Z6646 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3388⟩,⟨⟨Z517,(R Z5070 u22 22),Z517,Z517⟩,⟨(R u65 Z1701 65),Z5758,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u104 104),(R Z7189 u16 16),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3789⟩,⟨⟨(R u71 Z733 71),Z5184,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1919 u69 69),Z5974,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2719,(R (R Z7579 u24 24) u31 31),Z2719,Z2719⟩,Z4514⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R Z5323 u26 26),Z973,Z973⟩,⟨Z2213,(R (R Z6342 u16 16) u116 116),Z2213,Z2213⟩,Z3071⟩,⟨⟨(R u71 Z331 71),(R (R Z4945 u14 14) u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u96 96),Z5471,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2336,Z6708,Z2336,Z2336⟩,Z3517⟩,⟨⟨Z544,Z5093,Z544,Z544⟩,⟨(R u100 Z1753 100),Z5784,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),Z7266,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨Z799,(R (R Z5206 u22 22) u26 26),Z799,Z799⟩,⟨(R (R Z1971 u104 104) u118 118),Z6020,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2826,(R (R Z7658 u31 31) u116 116),Z2826,Z2826⟩,(R (R Z4735 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5369 u26 26),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2235,(R Z6460 u31 31),Z2235,Z2235⟩,(R u126 Z3202 126)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4970 u14 14) u29 29),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1393 u89 89),(R Z5538 u29 29),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u126 Z2394 126),Z6803,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3691⟩,⟨⟨Z590,Z5146,Z590,Z590⟩,⟨(R u100 Z1796 100),Z5812,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2619,(R (R Z7437 u16 16) u24 24),Z2619,Z2619⟩,Z3978⟩,⟨⟨(R u65 Z853 65),(R (R Z5233 u22 22) u29 29),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z6070,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2877 u127 127),(R Z7731 u24 24),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4761⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4895,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1074 u69 69),(R Z5387 u26 26),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2258,(R (R Z6528 u24 24) u116 116),Z2258,Z2258⟩,Z3335⟩,⟨⟨(R u74 Z481 74),(R Z5036 u14 14),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1591,Z5727,Z1591,Z1591⟩,⟨(R Z2448 u127 127),(R Z6869 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3752⟩,⟨⟨(R Z647 u69 69),Z5165,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1871,Z5845,Z1871,Z1871⟩,⟨(R Z2662 u116 116),(R (R Z7480 u16 16) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4210 u22 22)⟩,⟨⟨Z906,(R Z5275 u22 22),Z906,Z906⟩,⟨(R u57 Z2089 57),Z6204,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),(R (R Z7790 u31 31) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4780 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4807,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z5304 u22 22),Z950,Z950⟩,⟨(R u74 Z2171 74),(R Z6300 u16 16),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7850,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4928 u14 14) u22 22),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1169 71),(R Z5412 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2291,Z6664,Z2291,Z2291⟩,Z3427⟩,⟨⟨Z522,(R Z5077 u26 26),Z522,Z522⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨(R Z2505 u104 104),(R Z7198 u16 16),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3801⟩,⟨⟨(R u71 Z742 71),Z5190,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1923 u69 69),Z5984,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7599 u31 31),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R Z5332 u26 26) u29 29),Z980,Z980⟩,⟨Z2219,(R Z6366 u31 31),Z2219,Z2219⟩,Z3103⟩,⟨⟨(R u7 Z335 7),(R (R Z4949 u14 14) u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1234 u96 96),Z5479,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2345,Z6725,Z2345,Z2345⟩,Z3644⟩,⟨⟨Z555,Z5097,Z555,Z555⟩,⟨Z1757,Z5792,Z1757,Z1757⟩,⟨Z2560,(R Z7288 u116 116),Z2560,Z2560⟩,Z3861⟩,⟨⟨(R Z807 u96 96),(R Z5213 u22 22),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1975 u118 118),Z6036,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z2836 63),(R Z7705 u24 24),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4745 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5374 u26 26),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2239,Z6492,Z2239,Z2239⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z5002 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1403 28),(R Z5561 u29 29),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u63 Z2404 63),(R Z6816 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3710⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z5151,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1808,Z5820,Z1808,Z1808⟩,⟨Z2634,(R (R (R Z7442 u16 16) u24 24) u116 116),Z2634,Z2634⟩,Z4014⟩,⟨⟨(R Z887 u22 22),(R Z5262 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2021 71),(R Z6082 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R Z7774 u31 31) u116 116),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,Z4765⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4901,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5392 u26 26),Z1108,Z1108⟩,⟨Z2271,(R Z6576 u31 31),Z2271,Z2271⟩,Z3352⟩,⟨⟨(R u74 Z485 74),(R Z5044 u14 14),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5738,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2453 u127 127),Z6911,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3760⟩,⟨⟨(R u74 Z679 74),Z5169,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,⟨Z2667,(R Z7485 u16 16),Z2667,Z2667⟩,(R Z4270 u26 26)⟩,⟨⟨Z910,(R Z5281 u22 22),Z910,Z910⟩,⟨(R u121 Z2117 121),Z6224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),(R Z7795 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4785 u26 26) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z5310 u22 22),Z961,Z961⟩,⟨Z2183,(R Z6318 u16 16),Z2183,Z2183⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4934 u14 14) u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5427 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6676 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3443⟩,⟨⟨Z529,(R Z5081 u26 26),Z529,Z529⟩,⟨(R u100 Z1741 100),Z5772,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z7223,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3808⟩,⟨⟨(R u71 Z749 71),(R (R Z5198 u22 22) u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨Z2761,(R Z7604 u31 31),Z2761,Z2761⟩,Z4622⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4866,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u28 Z990 28),(R (R Z5336 u26 26) u29 29),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2223,Z6404,Z2223,Z2223⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u71 Z362 71),(R Z4956 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨(R u126 Z2380 126),Z6761,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3651⟩,⟨⟨(R u74 Z574 74),(R Z5108 u29 29),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1787 u36 36),Z5797,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7306 u16 16),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3868⟩,⟨⟨Z811,(R Z5220 u22 22),Z811,Z811⟩,⟨(R u7 Z1984 7),Z6046,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,(R Z7722 u24 24),Z2857,Z2857⟩,(R Z4751 u22 22)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4885,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1056,(R Z5378 u26 26),Z1056,Z1056⟩,⟨Z2243,(R Z6508 u24 24),Z2243,Z2243⟩,(R u126 Z3302 126)⟩,⟨⟨(R u74 Z470 74),(R Z5014 u14 14),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5575 u29 29),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2423,(R (R Z6837 u24 24) u116 116),Z2423,Z2423⟩,Z3718⟩,⟨⟨Z631,Z5155,Z631,Z631⟩,⟨(R u100 Z1853 100),Z5829,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2652,(R (R Z7457 u16 16) u31 31),Z2652,Z2652⟩,(R (R Z4058 u14 14) u26 26)⟩,⟨⟨Z895,(R Z5266 u22 22),Z895,Z895⟩,⟨Z2044,Z6090,Z2044,Z2044⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),(R Z7779 u31 31),(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩,(R (R Z4770 u22 22) u29 29)⟩⟩,⟨⟨⟨Z247,(R Z4912 u14 14),Z247,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5397 u26 26),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2275,(R Z6592 u31 31),Z2275,Z2275⟩,Z3372⟩,⟨⟨(R u74 Z489 74),(R Z5052 u14 14),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u1 Z1666 1),Z5744,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6985 u24 24),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R u74 Z689 74),Z5174,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1900,Z5866,Z1900,Z1900⟩,⟨Z2673,(R Z7490 u24 24),Z2673,Z2673⟩,(R Z4290 u26 26)⟩,⟨⟨Z914,(R Z5286 u22 22),Z914,Z914⟩,⟨(R u121 Z2125 121),Z6244,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2959 121),(R Z7818 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4791 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4824 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z968,(R Z5319 u26 26),Z968,Z968⟩,⟨Z2198,(R (R Z6332 u16 16) u104 104),Z2198,Z2198⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4941 u14 14) u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1220,Z5466,Z1220,Z1220⟩,⟨Z2328,(R Z6694 u116 116),Z2328,Z2328⟩,Z3501⟩,⟨⟨Z538,(R Z5085 u26 26),Z538,Z538⟩,⟨(R u100 Z1749 100),Z5777,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2541 121),(R Z7261 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩,⟨⟨Z788,(R (R Z5202 u22 22) u26 26),Z788,Z788⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6010 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2769 u118 118),Z7629,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z4658⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4871,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1008,(R Z5364 u26 26),Z1008,Z1008⟩,⟨Z2228,Z6428,Z2228,Z2228⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z368 71),(R Z4962 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5501,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u126 Z2388 126),(R Z6790 u16 16),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3671⟩,⟨⟨Z581,Z5140,Z581,Z581⟩,⟨Z1791,Z5805,Z1791,Z1791⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7414 u16 16) u31 31),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3882⟩,⟨⟨(R u65 Z840 65),(R (R Z5229 u22 22) u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),(R Z6058 u24 24),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2872 u127 127),(R Z7727 u24 24),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4757⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4890,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1067,(R Z5383 u26 26),Z1067,Z1067⟩,⟨Z2249,(R (R Z6516 u24 24) u104 104),Z2249,Z2249⟩,Z3319⟩,⟨⟨(R u74 Z477 74),(R Z5023 u14 14),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5584 u29 29),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2432,Z6857,Z2432,Z2432⟩,Z3735⟩,⟨⟨Z638,Z5160,Z638,Z638⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5835,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2658,(R Z7465 u16 16),Z2658,Z2658⟩,(R Z4114 u14 14)⟩,⟨⟨Z902,(R Z5271 u22 22),Z902,Z902⟩,⟨Z2054,(R Z6174 u16 16),Z2054,Z2054⟩,⟨(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R Z7785 u31 31) u116 116),(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩,(R Z4776 u22 22)⟩⟩,⟨⟨⟨Z286,(R Z4916 u14 14),Z286,Z286⟩,⟨(R u7 Z1141 7),(R Z5401 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2279 100),Z6632,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3382⟩,⟨⟨Z493,(R (R Z5059 u22 22) u29 29),Z493,Z493⟩,⟨(R u65 Z1694 65),Z5754,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R (R Z7007 u31 31) u116 116),Z2484,Z2484⟩,Z3782⟩,⟨⟨Z705,Z5179,Z705,Z705⟩,⟨Z1908,Z5964,Z1908,Z1908⟩,⟨Z2681,(R (R Z7534 u31 31) u104 104),Z2681,Z2681⟩,(R Z4306 u26 26)⟩,⟨⟨Z926,(R Z5292 u22 22),Z926,Z926⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7831,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4795 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39099 ok39099)
