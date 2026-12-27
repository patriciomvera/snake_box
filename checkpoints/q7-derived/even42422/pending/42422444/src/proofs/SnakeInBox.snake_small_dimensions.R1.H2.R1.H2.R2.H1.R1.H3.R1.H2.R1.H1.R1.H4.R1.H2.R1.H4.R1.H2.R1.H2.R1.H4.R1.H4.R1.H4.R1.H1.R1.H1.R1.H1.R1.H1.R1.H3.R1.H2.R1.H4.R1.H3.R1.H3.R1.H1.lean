import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s28243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 10805829783) (lf 116560715481146) (lf 10805829783) (lf 10805829783)) (node (lf 12027736550504384708614) (lf 134701315375142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13503584176538181550126)) (node (node (lf 1138699) (lf 15436177510) (lf 1138699) (lf 1138699)) (node (lf 1035923583015338118) (lf 1026922976333217844) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 828743704692031500) (lf 14966972619) (lf 14966972619)) (lf 1007675)) (node (node (lf 7674638256168252833928) (lf 981886979388424203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 8486529196882861523002) (lf 11879702701) (lf 11879702701)) (node (lf 122610379350171) (lf 8560036930209727168534) (lf 122610379350171) (lf 122610379350171)) (lf 3473693)) (node (node (lf 972878685320429716) (lf 119857237147676) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823216672799) (lf 1103489670241091596) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731139018789) (lf 999890384124100646) (lf 57731139018789) (lf 57731139018789)) (lf 3391821))) (node (node (node (lf 1597573) (lf 9060401163) (lf 1597573) (lf 1597573)) (node (lf 4362346525) (lf 126458065109076) (lf 4362346525) (lf 4362346525)) (node (lf 15638077637) (lf 1103500668712976446) (lf 15638077637) (lf 15638077637)) (lf 679987)) (node (node (lf 6346382602072256233604) (lf 1144008871808172043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 126450683002932) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 7010456379322219577356) (lf 14698569923) (lf 14698569923)) (lf 140204243140798)) (node (node (lf 7748434236364146507923) (lf 1116998269764829248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1035944469373567060) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 7305676349792728727578) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 102815008776339) (lf 8412553052910864777244) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019321196232862) (lf 1103473178237517846) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029808365639) (lf 7969885257028256448574) (lf 61029808365639) (lf 61029808365639)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 1026906483658555403) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (node (lf 12175256455500754599946) (lf 134704133947472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 958517)) (node (node (lf 1695889) (lf 125353654517812) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 1035933474257109046) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 8560054939110678544396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 954848892909928580) (lf 119855827861590) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 1117019159478976598) (lf 1531963) (lf 1531963)) (node (lf 1144036915530023070) (lf 7969885240535582031904) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522869)) (node (node (lf 1279039888305586188) (lf 9371972895929856196636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 869299194305118368) (lf 1103509462390210586) (lf 869299194305118368) (lf 869299194305118368)) (lf 1108012517094375590) (lf 3457381))) (node (node (node (lf 73735) (lf 12482723851) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 8043735273822407524396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1495254455284170764) (lf 7305658325498614562824) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 16712130791)) (node (node (lf 2214731785) (lf 119855827861558) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 7822284280641524072506) (lf 4228243495) (lf 4228243495)) (node (lf 5973401685) (lf 909804097925365772) (lf 5973401685) (lf 5973401685)) (lf 3178773)) (node (node (lf 14563942551) (lf 1144034160575987723) (lf 14563942551) (lf 14563942551)) (node (lf 12685107357) (lf 1103472077786349576) (lf 12685107357) (lf 12685107357)) (node (lf 6913024035) (lf 909828290939273254) (lf 6913024035) (lf 6913024035)) (lf 3408193)) (node (node (lf 8117414157133615939732) (lf 704564) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6778560579) (lf 1103490771363348516) (lf 6778560579) (lf 6778560579)) (lf 15235375275) (lf 3391859)))) (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 134703463465030) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1704112)) (node (node (lf 614411) (lf 16644137080) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 981890277923356724) (lf 1400875) (lf 1400875)) (node (lf 663569) (lf 7453151215494289850380) (lf 663569) (lf 663569)) (lf 2007261)) (node (node (lf 5570207763) (lf 1116994970222805003) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 954868679890862144) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066907) (lf 7969849206241004863510) (lf 122610245066907) (lf 122610245066907)) (lf 3244321)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 1103466581033435156) (lf 106115691405487) (lf 106115691405487)) (node (lf 107598678076771388835266596) (lf 891817192172601406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391829))) (node (node (node (lf 1204363) (lf 774704900767711243) (lf 1204363) (lf 1204363)) (node (lf 106113677910173) (lf 15435874390) (lf 106113677910173) (lf 106113677910173)) (node (lf 15637979273) (lf 1103500669115629636) (lf 15637979273) (lf 15637979273)) (lf 2007251)) (node (node (lf 774704907278172292) (lf 102258474123275) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403964965) (lf 1117012562409111604) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 8559982881516640485388) (lf 48933972254741) (lf 48933972254741)) (lf 3195139)) (node (node (lf 29139004465157) (lf 116557292945492) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387172460461703204) (lf 8486484175180238897236) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6376054863) (lf 765696606430642202) (lf 6376054863) (lf 6376054863)) (lf 3391789)) (node (node (lf 6862900449933387776138) (lf 9150449837458353291292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 1103486372377247766) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214755541699262988326) (lf 8560199081786545356862) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 1144000076319801372) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 954857684640120876) (lf 11476983971) (lf 11476983971)) (node (lf 5436432453) (lf 1103509466953613406) (lf 5436432453) (lf 5436432453)) (lf 2023543)) (node (node (lf 1302663) (lf 139647037456436) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 1026937269984591926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 909828289194442764) (lf 52232775721031) (lf 52232775721031)) (lf 3293449)) (node (node (lf 47832447049751) (lf 126452897726550) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957843482) (lf 9371972930014716657754) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6376071201) (lf 8560054952304818077732) (lf 6376071201) (lf 6376071201)) (lf 3473719)) (node (node (lf 103914386186389) (lf 11543167020) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1103486373048336416) (lf 4765294659) (lf 4765294659)) (lf 197920146923622) (lf 3457383))) (node (node (node (lf 1122439) (lf 14227767307) (lf 1122439) (lf 1122439)) (node (lf 125355869642914) (lf 1026915279752052780) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 972878683709308936) (lf 6376005711) (lf 6376005711)) (lf 13872496543863466164312)) (node (node (lf 5436088337) (lf 125351036895243) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 8486367067296275890234) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248486510676) (lf 828753600833699860) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3211543)) (node (node (lf 10805747849) (lf 1144039658738401380) (lf 10805747849) (lf 10805747849)) (node (lf 1564735) (lf 1103490769484300296) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1044936279760633894) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 1302559) (lf 16643981364) (lf 1302559) (lf 1302559)) (node (lf 14295802051) (lf 1103503965503078436) (lf 14295802051) (lf 14295802051)) (lf 15168258218) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 12885606464) (lf 14966841503) (lf 14966841503)) (node (lf 13356277897) (lf 118759604838488) (lf 13356277897) (lf 13356277897)) (lf 974947)) (node (node (lf 1663115) (lf 94561490010123) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 116554004594740) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 8559955859918876213260) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 10403094675) (lf 954868679756480523) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1026926274868330560) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867162) (lf 8560181045397803286550) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 981870486713958428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 1103486372243030036) (lf 140200686117023) (lf 140200686117023)) (node (lf 1099005867797004452) (lf 909834889216999492) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359063))) (node (node (node (lf 1597587) (lf 85765531074571) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 126458467762266) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638143113) (lf 1103496271203270726) (lf 15638143113) (lf 15638143113)) (lf 2023603)) (node (node (lf 385035) (lf 116557292929076) (lf 385035) (lf 385035)) (node (lf 59926403915789) (lf 1144039658134208564) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308436063486509076) (lf 828753600296828940) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3285391)) (node (node (lf 10182981046450943836164) (lf 981901273039798283) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 9371972926716181774420) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523603999) (lf 828753601639006240) (lf 8523603999) (lf 8523603999)) (lf 3211569)) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 106115691421857) (lf 1103500666028621846) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608413863) (lf 8560262132181328658494) (lf 128108608413863) (lf 128108608413863)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 11543863340) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 837764094462738476) (lf 15235113123) (lf 15235113123)) (node (lf 5033730061) (lf 8191020976244990836744) (lf 5033730061) (lf 5033730061)) (lf 8121147447)) (node (node (lf 1695903) (lf 102258474139659) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 136347495612470) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 7305766414088694906892) (lf 47834326425623) (lf 47834326425623)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 139647037456470) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 9372063008604333998182) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520355442720) (lf 8191327236412815376420) (lf 193520355442720) (lf 193520355442720)) (lf 3440955)) (node (node (lf 103914654638229) (lf 125355869110316) (lf 103914654638229) (lf 103914654638229)) (node (lf 6644359235) (lf 972865488697360416) (lf 6644359235) (lf 6644359235)) (lf 15638257893) (lf 3162479))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (node (lf 125355869642884) (lf 9371972904725949218860) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 999873891449683976) (lf 7449731147) (lf 7449731147)) (lf 136905775456473)) (node (node (lf 11879456909) (lf 139646432886795) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 8486457139288823463994) (lf 12819226791) (lf 12819226791)) (node (lf 2040025) (lf 8191246162823429537812) (lf 2040025) (lf 2040025)) (lf 3326231)) (node (node (lf 14563844233) (lf 1144050653250650123) (lf 14563844233) (lf 14563844233)) (node (lf 35738356211759) (lf 1103463281961631756) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859779) (lf 8191210143922015158310) (lf 1859779) (lf 1859779)) (lf 3211591)) (node (node (lf 6375612447) (lf 14227767350) (lf 6375612447) (lf 6375612447)) (node (lf 14295801989) (lf 134702523793446) (lf 14295801989) (lf 14295801989)) (lf 892973) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 85770966892555) (lf 1106053) (lf 1106053)) (node (lf 2214846493) (lf 136352327729216) (lf 2214846493) (lf 2214846493)) (node (lf 15638143175) (lf 16443179118) (lf 15638143175) (lf 15638143175)) (lf 1007699)) (node (node (lf 3020136461) (lf 954857684640038923) (lf 3020136461) (lf 3020136461)) (node (lf 102816082649251) (lf 1117009263874179124) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839151123) (lf 8191029985643268849676) (lf 5839151123) (lf 5839151123)) (lf 14093884496544902398014)) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9371972915721065496640) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 6272613645666841002010) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 120407194837147) (lf 954848888547098652) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019871287689390) (lf 1103500665894404116) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 57731273482311) (lf 108864000081990) (lf 57731273482311) (lf 57731273482311)) (lf 3178841))) (node (node (node (lf 872488965) (lf 954848888546885643) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 136354743648356) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874094915720) (lf 1103509465611436106) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1108019663920054450)) (node (node (lf 1187979) (lf 119855827861556) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 1035930175722176566) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 7305676342096147333132) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 117108525670547) (lf 1117009263874179083) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1035947767908483158) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202699612319) (lf 7674701306558673305632) (lf 140202699612319) (lf 140202699612319)) (lf 3391797)) (node (node (lf 18143888187405) (lf 1116978477548617756) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 134702523695130) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108013067185963174) (lf 8560262136579375169606) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 1138740) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 8043645201829859950636) (lf 55528894275619) (lf 55528894275619)) (node (lf 7315431437) (lf 8191029983444245594120) (lf 7315431437) (lf 7315431437)) (lf 7986798679)) (node (node (lf 1140957193) (lf 116553870131211) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1035953265466703926) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 8191246158425383026700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 12416376981) (lf 1035947770123173978) (lf 12416376981) (lf 12416376981)) (node (lf 846779546229620890) (lf 1103464381204840456) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859683) (lf 828759099599880230) (lf 1859683) (lf 1859683)) (lf 3277119)) (node (node (lf 103914386137229) (lf 442420) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 134702523777060) (lf 14161633475) (lf 14161633475)) (lf 16712016101) (lf 3309935))) (node (node (node (lf 145136138895364) (lf 15301640203) (lf 145136138895364) (lf 145136138895364)) (node (lf 10847144907794593103878) (lf 125351036895284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 6051198665889813790732) (lf 14027448523) (lf 14027448523)) (lf 1121531563521802424)) (node (node (lf 14026940553) (lf 954865381221548043) (lf 14026940553) (lf 14026940553)) (node (lf 1369121227842879504) (lf 1035930175722405946) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12765696389844703002650) (lf 7305631311597431685142) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277083)) (node (node (lf 14564139169) (lf 102265050841116) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956063) (lf 1103472078054785036) (lf 69823350956063) (lf 69823350956063)) (node (lf 59930162520101) (lf 8191246172719034187814) (lf 59930162520101) (lf 59930162520101)) (lf 3342663)) (node (node (lf 4228112407) (lf 15435874358) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 1103492970520854566) (lf 56630687883331) (lf 56630687883331)) (lf 1648386740300070958) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 12482953274) (lf 12819112095) (lf 12819112095)) (node (lf 12027736550504854511622) (lf 1103500667773452336) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15638077617)) (node (node (lf 106507) (lf 16643981319) (lf 106507) (lf 106507)) (node (lf 126455045701766) (lf 1116994970222805044) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972615) (lf 7010429357724455305228) (lf 14966972615) (lf 14966972615)) (lf 1007725)) (node (node (lf 1204243) (lf 1026922976333217803) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 9371972912422530613306) (lf 12953460911) (lf 12953460911)) (node (lf 121510733439179) (lf 972878684648833046) (lf 121510733439179) (lf 121510733439179)) (lf 3490077)) (node (node (lf 972878684649324680) (lf 125354795368476) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96111964126363120197550110) (lf 1103496267310956556) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 59930162274341) (lf 8560081977201117233194) (lf 59930162274341) (lf 59930162274341)) (lf 3457357))) (node (node (node (lf 1204359) (lf 136348502523915) (lf 1204359) (lf 1204359)) (node (lf 4362346513) (lf 136353669906516) (lf 4362346513) (lf 4362346513)) (node (lf 14027366537) (lf 1103509464806129726) (lf 14027366537) (lf 14027366537)) (lf 111830139851395718072385586)) (node (node (lf 702640716170477700) (lf 9060139060) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131685) (lf 136347495612468) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 7453178237092054122508) (lf 14698569875) (lf 14698569875)) (lf 17114579134)) (node (node (lf 1220629) (lf 1116998268757737483) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1117009263874195540) (lf 12550824083) (lf 12550824083)) (node (lf 6376087639) (lf 7453250302382673575962) (lf 6376087639) (lf 6376087639)) (lf 3260715)) (node (node (lf 120407194820755) (lf 9150422815860589019164) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581121) (lf 747680009770287126) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 8191246185913173721150) (lf 56631493189671) (lf 56631493189671)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 1035913685262712860) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 954857684640104492) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 1103503968992739416) (lf 14698537163) (lf 14698537163)) (lf 2040053)) (node (node (lf 1302667) (lf 136348502523956) (lf 1302667) (lf 1302667)) (node (lf 103915728511141) (lf 1116998268757737526) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834291348) (lf 765688909849247756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211529)) (node (node (lf 1237015) (lf 119852807929867) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1144040757645852758) (lf 34638576050203) (lf 34638576050203)) (node (lf 139652943691934) (lf 8191246169420499304480) (lf 139652943691934) (lf 139652943691934)) (lf 3359031)) (node (node (lf 88521223397525) (lf 9371981903129110954012) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305052832) (lf 1103472079396962336) (lf 869299194305052832) (lf 869299194305052832)) (lf 1908841) (lf 3506533))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 8412670155297269645356) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 8191102041038283653128) (lf 1695823) (lf 1695823)) (lf 17114783975)) (node (node (lf 3288473609) (lf 119852807667723) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 864793388808405050) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 8191327223218675843084) (lf 66526426882133) (lf 66526426882133)) (lf 3195157)) (node (node (lf 12416376969) (lf 1035953267681312868) (lf 12416376969) (lf 12416376969)) (node (lf 12953559213) (lf 134702523547656) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 936849888703545382) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 8117414157133615939724) (lf 14630469684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6778691653) (lf 1103492970386636836) (lf 6778691653) (lf 6778691653)) (lf 1851594) (lf 3424627)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 136351925076026) (lf 14966579355) (lf 14966579355)) (node (lf 14027382981) (lf 134703731900490) (lf 14027382981) (lf 14027382981)) (lf 15570960560)) (node (node (lf 1155211) (lf 17046757502) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1026926274868150324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 7674512144379207122956) (lf 1712335) (lf 1712335)) (lf 2007229)) (node (node (lf 1812127763) (lf 1144016568994218042) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 8043735284817523802176) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 8191210135125922136086) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 32437673631771) (lf 8412490002516081475612) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405471) (lf 1103469879568367636) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076773038304034852) (lf 972881985465417790) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424597))) (node (node (node (lf 1335435) (lf 85770967089180) (lf 1335435) (lf 1335435)) (node (lf 12953329823) (lf 16643981398) (lf 12953329823) (lf 12953329823)) (node (lf 15638143185) (lf 1103503967650562116) (lf 15638143185) (lf 15638143185)) (lf 2007219)) (node (node (lf 253969) (lf 105562176487476) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1144034160575987764) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 693631315811188748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227907)) (node (node (lf 46732801187861) (lf 116554004594699) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703188) (lf 9150566961834990714964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8523604055) (lf 7453340374375221149722) (lf 8523604055) (lf 8523604055)) (lf 3440941)) (node (node (lf 8043492070650799079562) (lf 954848888681562140) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 1103489670912180246) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643271) (lf 7969930293024530235454) (lf 128108608643271) (lf 128108608643271)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 1144000075715018763) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 94563771793452) (lf 12013854883) (lf 12013854883)) (node (lf 7315529803) (lf 134705073471582) (lf 7315529803) (lf 7315529803)) (lf 8523817079)) (node (node (lf 1433735) (lf 139646432870411) (lf 1433735) (lf 1433735)) (node (lf 846773498580123788) (lf 1117009263874179126) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775720983) (lf 936849886958714892) (lf 52232775720983) (lf 52232775720983)) (lf 3326217)) (node (node (lf 10256632915856606773254) (lf 136348502523990) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104749883086422042) (lf 9372063002007264231514) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376005665) (lf 8560081973902582349860) (lf 6376005665) (lf 6376005665)) (lf 3522871)) (node (node (lf 103914386186381) (lf 102266124582956) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1103489671583268896) (lf 5033730115) (lf 5033730115)) (lf 197920146923620) (lf 3228009))) (node (node (node (lf 1237127) (lf 704519) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 1116987273641639980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 8191210127429340741640) (lf 7449747535) (lf 7449747535)) (lf 1693419988264583272)) (node (node (lf 5436219409) (lf 126452897726518) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 9150449853951027707962) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 7305658332095684329492) (lf 16711885013) (lf 16711885013)) (lf 3227927)) (node (node (lf 12416458901) (lf 1144039658134208523) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244535) (lf 1103500665089097736) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892579) (lf 101166210727974) (lf 1892579) (lf 1892579)) (lf 3178821)) (node (node (lf 2214846491) (lf 17046683700) (lf 2214846491) (lf 2214846491)) (node (lf 15369543875) (lf 1103509463061299236) (lf 15369543875) (lf 15369543875)) (lf 15168258218) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 8191210140627843104918) (lf 119859653066816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564335815) (lf 134705074077790) (lf 14564335815) (lf 14564335815)) (lf 974931)) (node (node (lf 1155085) (lf 94561624227851) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 981901273039798324) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 666609718046916620) (lf 6107603027) (lf 6107603027)) (lf 69826438225983)) (node (node (lf 12013707411) (lf 105562176667712) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1144019866924793920) (lf 3959857203) (lf 3959857203)) (node (lf 999920078253801626) (lf 8191327228716233981974) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559)) (node (node (lf 85232590957989897477251082) (lf 1026906483658752028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551866543) (lf 1103489670777962516) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 936856486981271620) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408215))) (node (node (node (lf 1597603) (lf 837755296490422283) (lf 1597603) (lf 1597603)) (node (lf 864779649745649808) (lf 136354072559706) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044953874766020804) (lf 1103500669249847366) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1859795)) (node (node (lf 647199) (lf 116553870114827) (lf 647199) (lf 647199)) (node (lf 11068532859376786292748) (lf 1144050653250650164) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311307530437) (lf 7453232280287582666764) (lf 119311307530437) (lf 119311307530437)) (lf 3293443)) (node (node (lf 10182981059645083369476) (lf 1026937269984591883) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437260579116744491030) (lf 9371981933915436531796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451415) (lf 7305658338692754096160) (lf 69825364451415) (lf 69825364451415)) (lf 3244337)) (node (node (lf 18143888236565) (lf 9371900838335818137628) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 134700241633302) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 8560289153779092930622) (lf 127008828350631) (lf 127008828350631)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 425991) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 8486340038001930223660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7315529797) (lf 6124994647185017716744) (lf 7315529797) (lf 7315529797)) (lf 8523800679)) (node (node (lf 1695919) (lf 105562176487478) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 139646433148982) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 7453340366678639755276) (lf 52232641372183) (lf 52232641372183)) (lf 3260685)) (node (node (lf 10671546515) (lf 139646433148939) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221098) (lf 134700510175258) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 193520355377184) (lf 8560262117887677497380) (lf 193520355377184) (lf 193520355377184)) (lf 3506491)) (node (node (lf 121506840682645) (lf 126455380754476) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 1103509462792863776) (lf 13356277955) (lf 13356277955)) (lf 16712016103) (lf 3244399))) (node (node (node (lf 1188959098322862084) (lf 14630469643) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 56628540137507) (lf 9371981911925203976236) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989319) (lf 5534689831825006821388) (lf 6375989319) (lf 6375989319)) (lf 136905775456441)) (node (node (lf 14026940557) (lf 864793392096739386) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 9150539925943575281722) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 7674755343157132083220) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 14564139157) (lf 94568469331996) (lf 14564139157) (lf 14564139157)) (node (lf 35738356211743) (lf 666609718919331852) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859747) (lf 8560145025396877279270) (lf 1859747) (lf 1859747)) (lf 3227975)) (node (node (lf 2080595991) (lf 704566) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 101166210834470) (lf 15369543813) (lf 15369543813)) (lf 69826438291535) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 9060122635) (lf 1138821) (lf 1138821)) (node (lf 4362346527) (lf 139650862661696) (lf 4362346527) (lf 4362346527)) (node (lf 14564253833) (lf 1103489673596534846) (lf 14564253833) (lf 14564253833)) (lf 1007667)) (node (node (lf 80999653353768227677749252) (lf 981879282806915083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550791339) (lf 1144030862041055284) (lf 12550791339) (lf 12550791339)) (node (lf 14698586323) (lf 675616917301673996) (lf 14698586323) (lf 14698586323)) (lf 140204310257855)) (node (node (lf 14161207443) (lf 1026926277217255488) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 9371981922920320254016) (lf 3691405347) (lf 3691405347)) (node (lf 14832853149) (lf 7453205266386399789082) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 102814874558611) (lf 981870486713974812) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019871287689374) (lf 1103503964429336596) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029942616135) (lf 936859785516154954) (lf 61029942616135) (lf 61029942616135)) (lf 3277145))) (node (node (node (lf 1409359877) (lf 85770967367708) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874766020744) (lf 134703731294282) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 991349)) (node (node (lf 1187975) (lf 119852807651339) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 1116994970222805046) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834406084) (lf 7453250294686092181516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3449251)) (node (node (lf 14295474325) (lf 1117009265149542484) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503480342) (lf 1117012562409111638) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 139652943790286) (lf 7969849211738563002400) (lf 139652943790286) (lf 139652943790286)) (lf 3424565)) (node (node (lf 1279039888305635348) (lf 8412697168098940895260) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557105825) (lf 1103486372645683226) (lf 106115557105825) (lf 106115557105825)) (node (lf 1044962122311188646) (lf 8560289158177139441734) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375461))) (node (node (node (lf 13221666949) (lf 1105974) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 8412580083304722071596) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495254455284219972) (lf 6125039683181291503624) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 7986798647)) (node (node (lf 2214731789) (lf 9060401206) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1144039658134208566) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 891789699415851020) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260687)) (node (node (lf 14563860629) (lf 1117012563415990362) (lf 14563860629) (lf 14563860629)) (node (lf 855786745484361882) (lf 675614719150833672) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 855785095410728998) (lf 6913040483) (lf 6913040483)) (lf 3309887)) (node (node (lf 121506572181645) (lf 12482723892) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 101166076616740) (lf 15235375299) (lf 15235375299)) (lf 1908965) (lf 3342703))) (node (node (node (lf 145136608681990) (lf 15301959780) (lf 145136608681990) (lf 145136608681990)) (node (lf 10847144912193109417990) (lf 136347495350324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448519) (lf 6124985642184786214924) (lf 14027448519) (lf 14027448519)) (lf 1121530463204868280)) (node (node (lf 11879587985) (lf 102263641784378) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 1116994970223034426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765696389844702937114) (lf 7969714098252183502870) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3375389)) (node (node (lf 14564139145) (lf 105563585773596) (lf 14564139145) (lf 14564139145)) (node (lf 34638576148527) (lf 738667312957390860) (lf 34638576148527) (lf 34638576148527)) (node (lf 55531981545509) (lf 8191327237512327004198) (lf 55531981545509) (lf 55531981545509)) (lf 3162443)) (node (node (lf 6375596055) (lf 16643981366) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 1103496269055787046) (lf 56630687948871) (lf 56630687948871)) (lf 1648378493358686254) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 119859250413626) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 134702926594110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1900752)) (node (node (lf 221195) (lf 16644104312) (lf 221195) (lf 221195)) (node (lf 126455515504774) (lf 1144016568389681204) (lf 126455515504774) (lf 126455515504774)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (lf 958573)) (node (node (lf 1543675923) (lf 1035930177937129530) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 9371981919621785370682) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510733373595) (lf 999900282413105174) (lf 121510733373595) (lf 121510733373595)) (lf 3522845)) (node (node (lf 972878685320429704) (lf 126454307012636) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 96114251527134608856825886) (lf 1103500665357533196) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 107598678076773038304280644) (lf 855785096081817648) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490125))) (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796176) (lf 139652204838996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638143173) (lf 1103490773510832196) (lf 15638143173) (lf 15638143173)) (lf 2023669)) (node (node (lf 774698310208405636) (lf 3624304651) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 139646433148980) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 7674539165976971395084) (lf 1744981) (lf 1744981)) (lf 3162371)) (node (node (lf 29139004465171) (lf 1144019867529101376) (lf 29139004465171) (lf 29139004465171)) (node (lf 102266595197074) (lf 1144030862041071700) (lf 102266595197074) (lf 102266595197074)) (node (lf 6376087631) (lf 7969759136447480545306) (lf 6376087631) (lf 6376087631)) (lf 3309867)) (node (node (lf 120409073901723) (lf 8043645193033766928412) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 1103478675795738646) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 8560181067388035842110) (lf 61029808136231) (lf 61029808136231)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 1026915279751774252) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 1103509466550960216) (lf 14698504387) (lf 14698504387)) (lf 2007269)) (node (node (lf 1433739) (lf 136347495333899) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 116554004594742) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106587207) (lf 8560081960708442816524) (lf 48934106587207) (lf 48934106587207)) (lf 3227913)) (node (node (lf 47830836371475) (lf 125353386082390) (lf 47830836371475) (lf 47830836371475)) (node (lf 11585104751532957909034) (lf 1144050653250650198) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1144036915530023070) (lf 8191327234213792120864) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408183)) (node (node (lf 88521223397517) (lf 9372062967922403770396) (lf 88521223397517) (lf 88521223397517)) (node (lf 869298094524989600) (lf 747685507328426016) (lf 869298094524989600) (lf 869298094524989600)) (lf 66527500755045) (lf 3359079))) (node (node (node (lf 319495) (lf 12885426187) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 9150539918246993887276) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 855785093397463048) (lf 5436465227) (lf 5436465227)) (lf 139654621749478)) (node (node (lf 5435957257) (lf 119856096297014) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 8043645209526441345082) (lf 7449600047) (lf 7449600047)) (node (lf 8120901719) (lf 999876090472939532) (lf 8120901719) (lf 8120901719)) (lf 3227925)) (node (node (lf 14563860617) (lf 1117018060974129252) (lf 14563860617) (lf 14563860617)) (node (lf 12953559197) (lf 1103486371437723656) (lf 12953559197) (lf 12953559197)) (node (lf 1876195) (lf 972878685722574886) (lf 1876195) (lf 1876195)) (lf 3506497)) (node (node (lf 8117414155484147122316) (lf 15301640244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6778560517) (lf 1103496268921569316) (lf 6778560517) (lf 6778560517)) (lf 1851562) (lf 3473779)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 139650460008506) (lf 12819095703) (lf 12819095703)) (node (lf 14564253893) (lf 134704134553680) (lf 14564253893) (lf 14564253893)) (lf 15570960560)) (node (node (lf 1269899) (lf 17046683659) (lf 1269899) (lf 1269899)) (node (lf 10994466657705893576714) (lf 1035933474257109044) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712273) (lf 7969660049559096819724) (lf 1712273) (lf 1712273)) (lf 1810621)) (node (node (lf 5570224147) (lf 1144016568389681163) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 8412670166292385923136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 8560145016600784257046) (lf 120410684874907) (lf 120410684874907)) (lf 3195173)) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117051) (lf 1103472078591655956) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108474179749) (lf 999903583229689918) (lf 128108474179749) (lf 128108474179749)) (lf 3490133))) (node (node (node (lf 1597579) (lf 85765396856843) (lf 1597579) (lf 1597579)) (node (lf 10805813393) (lf 17046683734) (lf 10805813393) (lf 10805813393)) (node (lf 14564335753) (lf 1103509465208782916) (lf 14564335753) (lf 14564335753)) (lf 2023651)) (node (node (lf 385041) (lf 105557411659787) (lf 385041) (lf 385041)) (node (lf 59926672416805) (lf 1035953265466703924) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623764) (lf 8560027917512914272268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3252619)) (node (node (lf 46732801122309) (lf 116557561380948) (lf 46732801122309) (lf 46732801122309)) (node (lf 11363716796102272647188) (lf 9371927890719907987540) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6376054815) (lf 8560145018799807512602) (lf 6376054815) (lf 6376054815)) (lf 3457325)) (node (node (lf 8043618171440365453450) (lf 8043735265026314502172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 1103490770423824406) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643239) (lf 8191291221909447508030) (lf 128108608643239) (lf 128108608643239)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 1026915279751790636) (lf 15235080355) (lf 15235080355)) (node (lf 5436432397) (lf 134705744560232) (lf 5436432397) (lf 5436432397)) (lf 8121147495)) (node (node (lf 1695879) (lf 139647305891892) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 125351037157430) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 972878683977744396) (lf 48934106488855) (lf 48934106488855)) (lf 3178765)) (node (node (lf 10256777031044682629126) (lf 136347495612427) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559979) (lf 9150621013826612281444) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973352481) (lf 8560181053094384680996) (lf 5973352481) (lf 5973352481)) (lf 3359035)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570601027) (lf 1103496268653133856) (lf 5570601027) (lf 5570601027)) (lf 15638257893) (lf 3309929))) (node (node (node (lf 1368199) (lf 1106006) (lf 1368199) (lf 1368199)) (node (lf 125355399856260) (lf 8412697176895033917484) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 8191246156226359771144) (lf 5302214727) (lf 5302214727)) (lf 1693419988264583256)) (node (node (lf 9731940489) (lf 136348502523958) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8043735281518988918842) (lf 11745452199) (lf 11745452199)) (node (lf 1777877) (lf 8191102047635353419796) (lf 1777877) (lf 1777877)) (lf 3277079)) (node (node (lf 14563942549) (lf 1117019160485757030) (lf 14563942549) (lf 14563942549)) (node (lf 35738356244527) (lf 1103503963624030216) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 7305766428382346068006) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 2214846487) (lf 12482723894) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 134701181157412) (lf 125908377182403) (lf 125908377182403)) (lf 893029) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (node (lf 15638077639) (lf 122058139721822) (lf 15638077639) (lf 15638077639)) (lf 974899)) (node (node (lf 15944059559941) (lf 837764092583575563) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234467) (lf 1026937269984591924) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 828744804203675660) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529118)) (node (node (lf 14161191059) (lf 105558888153099) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 8412697187890150195264) (lf 3557187619) (lf 3557187619)) (node (lf 990912328639266970) (lf 8560262110191096102934) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943)) (node (node (lf 85232590957989897410068490) (lf 1035913683047710748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866527) (lf 1103492969312894996) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099004218327990436) (lf 972886383511928902) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 864776899422322716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 139652607492186) (lf 1335331) (lf 1335331)) (node (lf 972891882010476680) (lf 134703462858822) (lf 972891882010476680) (lf 972891882010476680)) (lf 1859763)) (node (node (lf 647215) (lf 9060401204) (lf 647215) (lf 647215)) (node (lf 11068532857727317475340) (lf 102260353220662) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112149942421) (lf 8191102043237306908684) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 10537312403) (lf 1035944471588290644) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 9372062998708729348180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658223678075989245982) (lf 7969741125347505913888) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309873)) (node (node (lf 18143888236557) (lf 1026906483659030556) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 82471627374614) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805189808295) (lf 1044939574537420862) (lf 135805189808295) (lf 135805189808295)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 1105972) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 5436383245) (lf 828744803935240200) (lf 5436383245) (lf 5436383245)) (lf 8523800663)) (node (node (lf 7600842271574581133446) (lf 105557411676171) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 1026940568519524406) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 8191210129628363997196) (lf 65426780905495) (lf 65426780905495)) (lf 3162383)) (node (node (lf 86871553228934) (lf 1026940570868416602) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221082) (lf 16443179131) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585318751787155488) (lf 8560289139485441769508) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3522875)) (node (node (lf 103914654638221) (lf 136350985551916) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 1103473179177041956) (lf 13624713411) (lf 13624713411)) (lf 1908967) (lf 3260783))) (node (node (node (lf 1188959098322862084) (lf 15301640199) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 56628540203047) (lf 9372062976718496792620) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (lf 1121531563521933528)) (node (node (lf 10805715081) (lf 864793387331960843) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 9371900854828492554298) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232909840411) (lf 8191327227616722354196) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 12416458889) (lf 10469408796) (lf 12416458889) (lf 12416458889)) (node (lf 69823350956087) (lf 1103469879031496716) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 855775196047982630) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 4228112411) (lf 14630469686) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 1103489671985922086) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438291503) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 9060139019) (lf 1204357) (lf 1204357)) (node (lf 35736342732817) (lf 14227783764) (lf 35736342732817) (lf 35736342732817)) (node (lf 15637995657) (lf 1103490773108179006) (lf 15637995657) (lf 15637995657)) (lf 811091)) (node (node (lf 95118293082253) (lf 1026915279751708683) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550758563) (lf 119852807929908) (lf 12550758563) (lf 12550758563)) (node (lf 14295916739) (lf 5903651734897633214476) (lf 14295916739) (lf 14295916739)) (lf 17114775774)) (node (node (lf 12013756563) (lf 1026926274868150283) (lf 12013756563) (lf 12013756563)) (node (lf 3691405331) (lf 9372062987713613070400) (lf 3691405331) (lf 3691405331)) (node (lf 14832803997) (lf 6272640667264605274138) (lf 14832803997) (lf 14832803997)) (lf 3162411)) (node (node (lf 120407060603027) (lf 1026906483658768412) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588751483038) (lf 134700107415572) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029942616103) (lf 999917876880851032) (lf 61029942616103) (lf 61029942616103)) (lf 3342681))) (node (node (node (lf 2483101701) (lf 85767678558219) (lf 2483101701) (lf 2483101701)) (node (lf 3422871587) (lf 136354877866086) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874766004360) (lf 1103500669920936016) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 958565)) (node (node (lf 1302673) (lf 119856096297012) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 105558888153142) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 7969759128750899150860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 14295408773) (lf 1144030862645379156) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1035953265466703958) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 8191210140623480274976) (lf 122610177917086) (lf 122610177917086)) (lf 3473717)) (node (node (lf 1279039888305635340) (lf 9150566931048665137180) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288670369) (lf 1103489671180615706) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076843046387410583718) (lf 999907976310145094) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845))) (node (node (node (lf 13221798021) (lf 442379) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 9150449846254446313516) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495254455284219916) (lf 8560027915313891016712) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 7986667575)) (node (node (lf 3288473613) (lf 5771804683) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 1144040757645852726) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038389123694614) (lf 8191264172823892541452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293455)) (node (node (lf 10805764233) (lf 1117012562409111563) (lf 10805764233) (lf 10805764233)) (node (lf 12953559227) (lf 1103469878763061256) (lf 12953559227) (lf 12953559227)) (node (lf 6778806307) (lf 882806693175001126) (lf 6778806307) (lf 6778806307)) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 12885426228) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8338874188302428700867) (lf 1103486373316771876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712016101) (lf 3482023))) (node (node (node (lf 1122437) (lf 15436144742) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 864793387331960884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 6272559594774731063308) (lf 14966989007) (lf 14966989007)) (lf 1040507)) (node (node (lf 14027071633) (lf 102260353220619) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381430800) (lf 1144016568389910586) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12765696388194831515674) (lf 828753600967917590) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391773)) (node (node (lf 828750302433935496) (lf 116558702215196) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823216705591) (lf 134702523580428) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930430971973) (lf 8560262118987189125158) (lf 59930430971973) (lf 59930430971973)) (lf 3195211)) (node (node (lf 6375858207) (lf 17046683702) (lf 6375858207) (lf 6375858207)) (node (lf 12027664488512300269574) (lf 1103500667102363686) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1648386740299874350) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 125356808634426) (lf 10671579287) (lf 10671579287)) (node (lf 15503843527) (lf 134703329247300) (lf 15503843527) (lf 15503843527)) (lf 1900720)) (node (node (lf 352267) (lf 16643981323) (lf 352267) (lf 352267)) (node (lf 1035923583015338118) (lf 954868679756480564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 663631) (lf 7305577262904345001996) (lf 663631) (lf 663631)) (lf 208915397509228)) (node (node (lf 1812111379) (lf 1116994971229945914) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 9372062984415078187066) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066955) (lf 7305766419586253045782) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 972878685320413320) (lf 136349911810076) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 96114251522628260181950494) (lf 1103509461450686476) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 107598678076773038304280612) (lf 8191327243009885143088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375445))) (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 10805829789) (lf 15301640278) (lf 10805829789) (lf 10805829789)) (node (lf 14564237449) (lf 1103496271069052996) (lf 14564237449) (lf 14564237449)) (lf 2007267)) (node (node (lf 774704907479523466) (lf 102263641554996) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 24741897609229) (lf 1026940568519524404) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 8191048000041778364428) (lf 46734814781461) (lf 46734814781461)) (lf 3187075)) (node (node (lf 46732801122323) (lf 1144019866924613643) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 8412697198885266473044) (lf 29140480991253) (lf 29140480991253)) (node (lf 8523604059) (lf 8191120065332397817882) (lf 8523604059) (lf 8523604059)) (lf 3326251)) (node (node (lf 120409073868947) (lf 8412580074508629049372) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 134702523662358) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 891817187206545470) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 1116978477548142603) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 1116987273641361452) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 134704670818392) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007253)) (node (node (lf 1695883) (lf 136348770959412) (lf 1695883) (lf 1695883)) (node (lf 846773498580123812) (lf 981901273039798326) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48934106587159) (lf 882806691430170636) (lf 48934106587159) (lf 48934106587159)) (lf 3260681)) (node (node (lf 47832446984211) (lf 125351037157387) (lf 47832446984211) (lf 47832446984211)) (node (lf 11585104751532957909018) (lf 8486529214475047567450) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376071249) (lf 828753601907441700) (lf 6376071249) (lf 6376071249)) (lf 3424567)) (node (node (lf 86322065875085) (lf 11543150636) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 134702523744288) (lf 1597507) (lf 1597507)) (lf 197919140266084) (lf 3408231))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (node (lf 94569074278532) (lf 9371900847131911159852) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 891813890416492552) (lf 5436465223) (lf 5436465223)) (lf 2039929)) (node (node (lf 3288604689) (lf 125353386082358) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 8412580091001303466042) (lf 11879702699) (lf 11879702699)) (node (lf 8120901717) (lf 8191029990041315360788) (lf 8120901717) (lf 8120901717)) (lf 3162391)) (node (node (lf 14564139159) (lf 1117018059967332363) (lf 14564139159) (lf 14564139159)) (node (lf 12684992669) (lf 1103489669972656136) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 999900283486847014) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 8117414157133615890572) (lf 15435874356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940565910645915652) (lf 1103500666968145956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1654954) (lf 3506547)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 116561118134336) (lf 14966579351) (lf 14966579351)) (node (lf 15637995717) (lf 134704671424600) (lf 15637995717) (lf 15637995717)) (lf 1007735)) (node (node (lf 1400971) (lf 17046790270) (lf 1400971) (lf 1400971)) (node (lf 10994520702000933650442) (lf 1116998268757737524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 8191020978444014092300) (lf 1728595) (lf 1728595)) (lf 16376365244)) (node (node (lf 10134659219) (lf 954868683179196480) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9150539929242110165056) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 8191246163922941165590) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309861)) (node (node (lf 85231410240267290920763402) (lf 85767678754844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117039) (lf 134702523645972) (lf 140200686117039) (lf 140200686117039)) (node (lf 1099005867797004484) (lf 1044939579503476798) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3539285))) (node (node (node (lf 1335443) (lf 85770967105564) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 125358956118106) (lf 12953329821) (lf 12953329821)) (node (lf 15638077577) (lf 134703328641092) (lf 15638077577) (lf 15638077577)) (lf 2023635)) (node (node (lf 647185) (lf 105562444922932) (lf 647185) (lf 647185)) (node (lf 59926672416781) (lf 1117018059967332404) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308434414017740820) (lf 6272640659568023879692) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260675)) (node (node (lf 10182836931262867980292) (lf 981901276059746388) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461588500) (lf 8486529211176512684116) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8523604047) (lf 8191327230915257237530) (lf 8523604047) (lf 8523604047)) (lf 3178801)) (node (node (lf 8043618172539877081226) (lf 8412670146501176623132) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421881) (lf 1103496267982045206) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805324288199) (lf 8191327250706466537534) (lf 135805324288199) (lf 135805324288199)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 11543085067) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 1116987273641377836) (lf 12013887651) (lf 12013887651)) (node (lf 7315480645) (lf 5460866824533992112136) (lf 7315480645) (lf 7315480645)) (lf 8121147479)) (node (node (lf 1433759) (lf 102263641554998) (lf 1433759) (lf 1433759)) (node (lf 846773498580074636) (lf 126450683002934) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641470487) (lf 1044936278015803404) (lf 52232641470487) (lf 52232641470487)) (lf 3195149)) (node (node (lf 10256777044239291965446) (lf 136348770959446) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911276699) (lf 9371981942711529554020) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520355442768) (lf 8560199067492894195748) (lf 193520355442768) (lf 193520355442768)) (lf 3391803)) (node (node (lf 88521223348365) (lf 11543429164) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1103500666699710496) (lf 5033746499) (lf 5033746499)) (lf 136904835916005) (lf 3342697))) (node (node (node (lf 1630343) (lf 704523) (lf 1630343) (lf 1630343)) (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 8191327221019652587528) (lf 6375989323) (lf 6375989323)) (lf 1693419988130267224)) (node (node (lf 10805715085) (lf 139647037456438) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 8412670162993851039802) (lf 12819226795) (lf 12819226795)) (node (lf 16711885013) (lf 8191237155624174780436) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 12416360585) (lf 1144050653854679160) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956091) (lf 666609718516678668) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 7969849215037097885734) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 4228128799) (lf 12885426230) (lf 4228128799) (lf 4228128799)) (node (lf 15369674949) (lf 101166210785318) (lf 15369674949) (lf 15369674949)) (lf 7315693613) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 126456722931776) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027382921) (lf 134705745166440) (lf 14027382921) (lf 14027382921)) (lf 1007715)) (node (node (lf 1946296333) (lf 954857684640038919) (lf 1946296333) (lf 1946296333)) (node (lf 12550774955) (lf 1035944469373550644) (lf 12550774955) (lf 12550774955)) (node (lf 5839151171) (lf 7010438364923710062604) (lf 5839151171) (lf 5839151171)) (lf 14093884496544902529086)) (node (node (lf 10403111059) (lf 981890280943468608) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 9150566950839874437184) (lf 3557187603) (lf 3557187603)) (node (lf 999919527894007962) (lf 8560289131788860375062) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711)) (node (node (lf 102815008792731) (lf 1116978477548339228) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 1103496267847827476) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 999907981276201030) (lf 1892455) (lf 1892455)) (lf 3490135))) (node (node (node (lf 1089541) (lf 864776894657298443) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476048404616) (lf 1103496271471706186) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1728691)) (node (node (lf 81605370723245044590002182) (lf 5771788299) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532859376786243596) (lf 1026922976333217846) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307415701) (lf 7010528436916257636364) (lf 119311307415701) (lf 119311307415701)) (lf 3326211)) (node (node (lf 14295408787) (lf 1117009264881107028) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 1026940568519524438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699612367) (lf 8191102054232423186464) (lf 140202699612367) (lf 140202699612367)) (lf 3375413)) (node (node (lf 15944730714125) (lf 1035913683047989276) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 1103472078994309146) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108013067185963206) (lf 8191327255104513048646) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 425995) (lf 13221601413) (lf 13221601413)) (node (lf 55528357404707) (lf 7822284272944942678060) (lf 55528357404707) (lf 55528357404707)) (node (lf 7315529741) (lf 7305586267904576503816) (lf 7315529741) (lf 7315529741)) (lf 8523800631)) (node (node (lf 1187857) (lf 116557292929078) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1117012562409111606) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 7453376395475658784780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535)) (node (node (lf 10805764245) (lf 1026940568519524363) (lf 10805764245) (lf 10805764245)) (node (lf 855787295844155546) (lf 1103463281693196296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193519952724000) (lf 828755801064947750) (lf 193519952724000) (lf 193519952724000)) (lf 3244351)) (node (node (lf 121506840682637) (lf 139649520484396) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 1103475378200330276) (lf 13624729795) (lf 13624729795)) (lf 16712016103) (lf 3285391))) (node (node (node (lf 1188959098322862084) (lf 15301927012) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10846928735012479320070) (lf 119852807667764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449862223) (lf 5903624713299868942348) (lf 7449862223) (lf 7449862223)) (lf 1121531563521933496)) (node (node (lf 11879456905) (lf 954865384644313146) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 1026922976333447226) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765696389844703002698) (lf 828747003898052630) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244315)) (node (node (lf 14563942537) (lf 10469425180) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956079) (lf 720652914447876108) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731139264581) (lf 7969885243834116915238) (lf 57731139264581) (lf 57731139264581)) (lf 3293511)) (node (node (lf 6375596059) (lf 15301640246) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1103490771497566246) (lf 1630279) (lf 1630279)) (lf 1648386740300070990) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 102263641554955) (lf 1335429) (lf 1335429)) (node (lf 2214830097) (lf 125358553464916) (lf 2214830097) (lf 2214830097)) (node (lf 14564335813) (lf 1103496270666399806) (lf 14564335813) (lf 14564335813)) (lf 811059)) (node (node (lf 95118293049477) (lf 1116987273641295883) (lf 95118293049477) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 125351037157428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (lf 17114775742)) (node (node (lf 14161240211) (lf 1116998268757737479) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 1026937269984608340) (lf 3959840787) (lf 3959840787)) (node (lf 121510666338460) (lf 828753601236353050) (lf 121510666338460) (lf 121510666338460)) (lf 3195179)) (node (node (lf 120409073885339) (lf 8043618171436002656284) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019871287591070) (lf 1103472078725873686) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 57731273252903) (lf 8191237178713918963774) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 981870486713761803) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 139653412798566) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 1103503968455868496) (lf 1663051) (lf 1663051)) (lf 958549)) (node (node (lf 1433745) (lf 125351036878859) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 1026926274868150326) (lf 103915460059301) (lf 103915460059301)) (node (lf 9002984002601856041108) (lf 8191120057635816423436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3383707)) (node (node (lf 117108525670533) (lf 1144030862041055243) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 1144039658134208598) (lf 16644571321) (lf 16644571321)) (node (lf 139652943790238) (lf 8560145022098342395936) (lf 139652943790238) (lf 139652943790238)) (lf 3506485)) (node (node (lf 1279038238836817932) (lf 8486529180390187106332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869299194305118384) (lf 1103496268250480666) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108013067185733798) (lf 1044957166723465310) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424613))) (node (node (node (lf 1105927) (lf 12483354682) (lf 1105927) (lf 1105927)) (node (lf 55528894275589) (lf 954857684774584364) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495254454881517580) (lf 828753600028393480) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 17114800375)) (node (node (lf 5435957261) (lf 9328836662) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 1144050653250650166) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 8560199054298754662412) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 12416458903) (lf 1144034161180262490) (lf 12416458903) (lf 12416458903)) (node (lf 12685107373) (lf 720650715424620552) (lf 12685107373) (lf 12685107373)) (node (lf 6913024067) (lf 891813892429758502) (lf 6913024067) (lf 6913024067)) (lf 3375425)) (node (node (lf 8117288054694580748428) (lf 14227767348) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1103489671851704356) (lf 1613893) (lf 1613893)) (lf 2040041) (lf 3359091))) (node (node (node (lf 1187977) (lf 15435874315) (lf 1187977) (lf 1187977)) (node (lf 95668720124038) (lf 981886979388424244) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198023) (lf 6493920523659648335884) (lf 13893198023) (lf 13893198023)) (lf 1007707)) (node (node (lf 14027202705) (lf 981886982408585274) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 8412697184591615311930) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610379350219) (lf 8191102048734865047574) (lf 122610379350219) (lf 122610379350219)) (lf 3440925)) (node (node (lf 972865490509791368) (lf 10469687324) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216705567) (lf 101164466003980) (lf 69823216705567) (lf 69823216705567)) (node (lf 59930430971941) (lf 8560289140584953397286) (lf 59930430971941) (lf 59930430971941)) (lf 3342667)) (node (node (lf 10805829787) (lf 105565599039546) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 1103503965637296166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13503584176538181550126) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p28243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be23adc7ad0eb51c56170806503ea3b9c38a8e669d830b840fa83431cce0e1c38ac7150fd61d5a3bfc75d0efd1bce3fd86f284e309c413e404381060374155804301351c6600b8ec10e313c76082814a9e3702341058f109e33080406a4f1780660fd278ac0bd0182151238fc4cd14511b6e38f828e816f1b6c05b4f1381fe11ec06a4f1181fe3c3e23e80d4878b08bc1e24f0d85420be2785c3a504493c263b786c08d6b018404486b51df93c1e1e784408efb1ff43be46d5811e0b9c06a407780c202dc36a87fb0d8201dc0038eec9e0b0c2406a45358d2614d2748c0b71d220532781c06d05d20352780c1f5010a3c0277cc0611df139ce1988e729e03042c1988ea89dff15d41354efd88ca01841e783fe9df701841ff4ef9801201d236fc6df016d3bde34983869deb01840a64ef386d60892356c0610d593bc636a80b69ddf17341344eed84e209e23f0c8030fc2188a4f6c36f13d93bae030803d00e53ba618383c29dcf0d0c1c14ee58d8a1cca771c0e105aa39ca770c061007e01d274ac3a505f939ce0308e950f5a1c6413b8011000e39ca74ac0610d921bbc74a47598fae1d6276fc2a106193b7637586f69cf3005c05b8e790d511c963d687248ef31d743bc4edb80aa0b0412182668daf1b5c05b4e7b868602dc73d818e9db300ec03080e1036601d4371812e9daf03c41864ead9d5a089276ac30705953b4e03080d9013601d436286d09da3042c0a54ecf892a148c27c4e5d80da3972766c20905d60e72145c08705153ae631d8eb89d970dbc1d34ec990221d3e401874e8e471f5c3914ec784120bc41ce4ec581e20b141864ec38fe21d8a760c7ad0d6509fe174827e9d7f19ac75ec6870fde200c4004e5d85d2397275dce070aa13ae6325866a9c7f20443d0c8030f411d3671f874c8fe31fcc3f846dd8dba02da3c4c8030f113ade32083130655390e1d38e430e991a6632a852b0d313ad618983289d6717146e74eb186320df41a3480d901e203472746e38dc61ff4361471f816e39e438f471d8ff61c72757c7eb0e293ab638486c58fd61b12755c3a305f93aa603180b71d220542753c80f0e993a9632083291c9a19aa751c08b01491cc638f873105f11b3e3fe86ce9cc7398c17c4dd18c461a1c6e887de9d431afc34c4e998c761afc7274e6b8c4639ac3dd4e8f810e019411d8e99051a1c4c3b9c7fd0e3d1c460328e988d73037415582f88d6b1de405b86b90dbd1a9e38887190d4e1ad436087771d1d1b6636c80b68d5b02dc36a86d90d4e1ab436087731d1f3a3c03b4e9f8fd61dca74ec7190f5a1dda74dc73505f13a6611d82789d2f0f3c26984049d2b01cc002814a8e631ff43984e93812211e406a46b18d6202da375c7eb0dd53a4637587eb0db11ac635886da8e6b1ad439a4e8f80120ffa373c7fb0dcd3a36031803d1d170384744c0731cc302dc73086c09d0f0bc4742c06d04fd3a0e3eb86f88ddb1dbc38346b18d621bb40a54e818116028a737ce6f0e2139fe0f9814a9cfb1fec38846f58ffa1bd23b7c7fb0edd39ee37a8e798ffa1b5a73bc0bd061939d637687d70e2d39ce0a580731ce31b9c737c7fb0d8139b63fe86e29cd7203c3ef4e698d6a1c62138c719016e1ad436e426984d2007c13841af811a06ba733c23b04ed06be08b81ae9ccb0bdc731c0b70e5e39863fd86d49cbf01b41788e5d848209fa72dcdcb0cd13966010803304cd1ffe34b86bf901a1afc3a5c7ff0d0d0e6e04681ae87330e6c06783988d7b1af43a54e299c521d3272bc24b049a18e272ac4ef1ca7190c19e86789c3f190c2758e1e9ca3048c0bf4e4f8c9638b2710ce210e9939363f7873990061ce235dc7f10d761d8c1d34e4b85e60e9a724c0d30a8538ce34385531c66200271ace350aa1391e3218e1e9c8b37bc01a4e438d7e1d7a720c6570d3138fe35f875f075138f61d483371c771d7c3a1c80f0e8538e62788e1a9c6f153c71ac7891c67200c3d84e3184420ea2717c21502760782716c67d0d311cee39d83a90d761d8a715c80d1c53203c39b4e27865637c63438df10e7519b631d866c8fc71f8c311478b8fe61e2a3cfc79f101e1bea712c65f0d3d1e1e3c38e23901e1e7a710c80f0fd9387e2e986749c3b03ec1864e1b8c86177c33a4e198d761d1c19b4e178c461e8c3f987e28f23203c3c84e158dfe384e3f9873a9c230c2c18180d49c1f0d943474e0d85de0a7a705c6691c13153c703c7f10fe61eca2c7c6450b1d381632b83750669380e2418de69c030e341aa4ddb87ae376a6ffc35f06b137f605e80c10a7937ee107853c9bf30d8c3474001801200140008467099a0ff40a68df78eea37d63eb86ec8b5f16ac2d786389be71a1c3df8df18fe620126f7c245048e18e26f6c65f0a7537ae03786750cc210226f4c47d1bcd339e67a8ce7099a33c26f3c2050a79379629385529bc702ec06482328cf7190c33d4de18c86197c33c4ddf819e08ca6edc09108fe111a29fc09107aa376a29dc53f01a214ea6eec20508fa15026edc479088d376634383a71002200c3b04dd786ce1a3a6eac4f71ba71a1c3cf8dd1901e1ffa6e7c63b0cd6161c3f787bd90061ef26e6c6870e5a1f744034dcb8fda3726407880c9b8f18ec328866c9b8b127424f80349b871a0418c836b06890a1e12482ed050d370633f8523092a13da334c63b0cd1) (q (ReplayFast.packedGroup 6 0x13ea7f2c78d0fee19b27f1c78b09593f86310834a9fbf192c3364fdd8fde19b27edc5690ace00d2782c3011e093f661af868e9faf3b0c1d44fd5827612f27e9c12b037d3f461b483a89f9f3a9c37d4fcd8c4e17927e5c2970bc93f260b981e09f8f1bfc38287f11f8b1a1c307866c9f8715942c84fc18e960c4c753834a9f7f0a5c1a94fbd860e18227ddc313069513ae2758e1a9f733af43364fb79f5e1bfa34dc69b06a93ed604280831f6708840de4fb19d5a1e8c7d7c7f10cd93eb624984fc9f5701943bb8e9f1cd21b6400682789f53022423887b69f4f022c07780d48fbf169c3e487de9f4b015c7404fa381fa08ca7d0c3cf1f1d3e7e24181ff0a1214f27cec20501fa3c3a405c06309a6202c6fb81509f370b5c1d283829f3319141364f97807e3e5607180749f2715ac2f14f91807e3e3e1ff8f8d9e1201d266bcce10b4a335a7c5c01d1d013e26103811703513e1e2cd85fa9f0b07e4198814a9f0716341fa84250a3212f27c0c11103fe070c0d44f7f80ae3a8a78fc5731e3d3df623e85429ef7168c3f04f798a3a1a3a73dc08705ba39ea36dc08705ba0d0c36d4e6f9cde09e2768c3311da239d413b4f77807a01e21ddc3bb0d1d3bee77d86f69eeb080c11948038072200a7b9cdf51ee31b1c03a4f6f846e3bac73782769edb0ee43474f6b80a63a8a7b4c5650b1d3c660358f189ecf03647a54f6585be1b627b1c211072d3d7e1a182dd0de61c747af8011051d3d860298e809eb303c402a8f589ebf0d0c0fa818e9ebb1b1403c438b871603527adc2eb04223c427acc2c51d453d5e1e483fc9eab043c0aa4f53890610227a8c2d50b3a17ea7a7c5650bd13d3637981909e9700e403a4f4986260d127a3c7e90f06117a7a2c3290e721d841d34f439cea09f27a0c14d1bea1aba0ecc1d90d1d3cfe3db8ef483b703cc0ed8e809e7b190c3474f3b89a6054279cc4a902613cde0a68edd03213cd61e984089e67165c2044f318d8a01ea797c0551d013cb6071807a9e5711ec2044f29839e3a02793c04d1d013c961b281e09e4737cc2c44f2181de3a8a398c23b05a61cc278ec3a3067d3c4e36080749e0f03cc7404f0186820e8c1cb4efb8d8a01d277ac6c100f53bc60798ea29ddb1a1c771c76707513b660fb87b683ab07540eb868e9da71d0c39b4ec185a60a8c11c87318e620a32758c8050f6a153a750c45b0f0a2012051c053039e028a74ece690d9201ea74cce9d07fd3a5e0328eec9d2b19f475046b588da1ad2353c0670d4d3a360f68e8c8df30b7437c4e8f80ca3b02720c2d71d2937ae0448f068a6b11dc29a480f85c23c02405c46f1d2d20260838ed8900f19f474c480381063b4a400c6431bd51ff60f68f1c8ff701bc78947f383da3bd23f5c1ed1dc51f8e2338efa8fbb0b6c74747db8d023ac23ecc67d1c8101e6030807880eb018403a407b80c201ea27dc67f09f513de33f84f68b1318f42c4418f810a063a13bc06504ed0a36043828c832302140c84195810a0652200c06708010ffe03383fe8137020c04d43fd80ce0ff2202c0670809100e0338402832702140c9427d80ca09f213cc06504f109ee032827a82a3018c0a8414d80c605320a7c063029d052e031814a865b1904196432b8c820caa197c641065d12c631f84b0895f18fc25744ad8c7e12b2194c64106510a3e043828e88830224220466b8c7619aa34ac67d0d290d16340834489fb19fc27e44f98cfe13e21a5c68106950d263408348868f1a041a3466f8c7619ba255c63f09551a5e33e86968b1718f42c545858c7a16122c3c63d0b0d1f5e3f987e28f2b1fcc3ca47478fe61d1a3dfc7f30f7d1f4640188008f03200c3c0472990061ca237ec8030df91aae3f586aa8f971fac3e546e58fd61b923dbc7fb1de11a963fd86a48ef71fec3e847698ff61dea3b3c7690ecd1d563b487548e831da43a047058ed21c123dac7b70f691e9e3db87a68f2f1edc3cb478d8f6e1e323c2c7b70f091c0e3db87028f931f743e447838fba1e0a3e0c7dd0f811ade40786b68f8b203c3e2475d8eba1f6a3e7c75d0f9d1e763ae879c8f5b1eb43ec47cd8f5a1f32387c7ad0e1d1eae3eb87aa8f371f5c3cd470b8fae1c2a354c7fd0d511db63fe876c8e1b1ff4386468790161a1a402c8090d0d200640086868fd3201c34347e7900a1a1a311c7e90c451f963f386228fbf1f9431146b78fbe188a00bc6b7002d1ace35980168d5f1abc00b46ab8d56005a354c6a9002d1a96352801680e7038403080729cff042c0318e7e9d9f07ac790427f80da09fa75ac6411d693ab633f8ece8d3319f434c4e1f8cc2387a706c08f1c19111e04884468153022c05445918c8a1642141c06d05050a060368280850b01b4142429f811e0a7a33ac6430ce912f632384bc82ab01ac0aa40a181160282053c08b014d164e32285928b2b19142ca44c38c8e130a25fc647097d12ee32384ba8983191c26046778c8619da33cc6430cf106ae04681aa835302340d441ad811a06b2723c6611c8d0a1e036828680e73ab40394f21810a041c0d9818e9e3f15c401a472d8fba1cb20efc363058d07760ef868d03b93b9e16b80e71dcd1be604381f506861be40c74ed183ea01941988ed09dcf0e9417d40a3811603bc05140a581160a84052440980de1022733c6eb0ead1be637c828e8e4708142a146f98e46) (ReplayFast.packedGroup 6 0x451e24d85108adf15bc01a4e5b8c96396c34a450d823e14341cd51458902142c2a0497392e6260c12d8974a2870a5c16351418c5a189c3198e5705d20a0289fc5ed0b094316326855b218a19aa89ec4e709ca24a289dc3111ba143962d290e4a24b06e48925139892612aa89bc6951b9619b289ac23721d91aee35d866ea267142c0d5513183da039c748512f84ce1652896c867104a04ac42a470f8e1e0982895c06b030544a60fd912789a60532892c2ab0135448e31985e48fd70cc43f55121838a3a0288fc64f0cd939363358e4d0655447611d8e968e230b6c388511b901a3ae288cc2ab1cc5445e7578278a22b197c33a5113a0ce425284dd09b1d6d08fe30a832a847b08fc11e86b6a2231dd474f8df50db2002c0a6510f8d22150a886c84504422482885c77d0e2544262ad8584a20f0b8473945bf8e720cba2ddc5bf0c5a16ea882c64b0d2943be33190eea2070dbc727505783e6415a880c7ef21ff1ce4194458b84b617bc2c54f8f802a001c7c746778cbe19da87ec21502f943d61b090f48edb1db43614f919dd61b0413a87b69e8b12442554dbf86223d126dec3c91f2119e633c8c6f1c7136ee84b83289b033b9417c4c6f819a03246c046798cf20cf42788c6f00da35ec0358d130196032442d83311b5e0e7c68bc65f0d3931be2788c6f00d601bc687806d19fe177c68b859f1c8e21f2637c679067a01b4037886d099a35e427880cb0192216c1988da3073e197c70d4c5980de01ac0348c6f18b213346364d7186ea35c233cc4f10cf201ac0378d9d1b2e3414266886c8cf3033406486791b03197c2a1415184fa39d40a84d7f9b7635fc6bc859b1b0136ee6df8dbb0b3a36f26dfc59f0b4a36fa87dc3750fb243e61d390f78ece205a87ac51b033e0782879c53d0d4143c628d868ea1df01bc03685be9f331a2c7cc4ef98d8e1dd477c83fc9f3707bc7cd50ed85aa3a5a353c6a704f138f60f981f51c7943ae1af8354a1d313944da50e7846e43961718278a1c7147425d402d8042009c01680331b8a12fa870c3d5088d437e16c80dd0db11426284839aa1bb13d40ca4ef783fa0b9477b50db80c607ec36e50d987b618e286bc50b1bb5435616d827ca1a7016c1fa84b70875434608d81549e6f07cc08581b31e6d433e13c90cda19a1c6a393c28d0e4e43363ae85faa12342442fd50cb9fae19ba864c189068d15de31e87370e821adc3fc85770cd1431e43b825b10a943163f787bd0b09430e3cf81bca1830d7434750bf8cc61a72795c4391e5610f2842c6130c2a421285ec203206d18763258668894f187425385889ed73dac0f045d18ac6174285dc5f1013211863f4878308c10fce29384f687d70fac1f98034a1730dd41d440a980ae02a2847c641211d42de3f38e13065142d61f784389cdf39bc03a50b38f2213622e8c5d10b1d42c6331869ea15f156c31e8dd0a15b0244046851b0a2542ae31985e8a07340e42a850a98122023c31685e88fcb1f94853c78d095542961b290a38c8e3de2850c25b1d6924b6272892ca13f02440478f4ea13b0cac84dc7410ff219b200dc08b0036023c015826d059942662c390978f821cf284ac3110655424e045808d0a3a04ec0f250918f5a1b7243dc87b0b8a2202809d0130d0d423e6f88eb4a11b1fbc39c8eb4a117189c2f45089892612b283ec091011a146483e50878e7e1e348105085895a420e19590818e821e3a83ec49b0a293b5676a907ca0ff022c04782cca0fb0d8c045801b011e00ac6fc8f999f320b3283dc7e90f8216127d0c46d1f4141e600d802b04d93b56346808b011e3b5283bc6810fa141d6048808f0bcd41ce32890729c33386440950678e82419a839c3370cda1af43fc50718626389a837c52709f13b4e328831906563b4c19b506d8ca20c641b58e3ca0d71f5c4094fe39fc61f9a834d00b0955419e3fc866aa0cb0ba482f42b18c821ce43e882b1065d093e12782510c71418e6e084e50a461e843d88550a0c3021c16986dca0bf0904140505d80ca08dc352505b88e20f3c2d28404a0b31694201505782163a4282ac2e103fa1b62829c0f1057a3a8a828c20906a206a2827c0fb04060352826c0fb2097081406a504985ce412277fc2a11dfd412615c904784860a7a406c80d0fd9411681b80d5011a0d62821c44d208311246424f8d9f1a0ff281fc4470bd51e763ce86ca867703f40778c8a86670ccc30a833aa07b07cc085818ea0770bac1cb50398f6a201279cc0491e7140de04782ef01a91b8e25486e300e940d6082810b18e91b8e3718130a067075c1195031823a0e6a817c6a90d853a460318e909dbb07cc0c78edd029940b6169823905460a32815c4750b360ffa814c207022e0552813c20906a20bbc1cb502586a23832811ce130ec5408624884e109594076248901ca03f1ed440a501d89c21a64256901b8f16204a80cc58f07be12aa801c0830bda400a80bc2ef073d405624d84baa0271c140df50118cea18b42c8500f8bb23f0a806c3110e820ca2805c78d100940262938550a00f146424d84bca00b1e243de85850c3a12aa801c3e308bd400624d84c09fff0dbc1a44ffd8c8a1a3a7fdc5651ff3176c2c74ff786220dd419b4ff58ea2384c75b4ff3852e37fa7f8c4e31fca12b27f7c3610d1d3fb62b285e29fd718ac3474fe98a36067c2884fe78a4e))) (q (q (ReplayFast.packedGroup 6 0x38dc89c52978f461e2c89c52218a56488293bc4f124ed3c86790929580ae07921f5c3eb0b1d405e1ac901706a93f260bc8fc8a52703042a146958fa2204434a52918622389a2c9c5630b254a3e229854e9c1338243364fb9892613e2790c1e11e42079230acfc50e820ca430d86151f7141be249906ea51b0c443288334a5174a141a94253804a094c14c80d4a513120468b52878902150a8bdd17b1556148c552517b8a56149c54e4dad8c7645ea6d5c35506ae023c9424d399a7236b42a68d3c9a7315242a38d389a7734ec6d5854b1b5d4a16190832300694a0e1708f6ea50319b4328864f1579389e3208e26a3e747cc93d527f871a0f0293ec3690d413f163fc8fc4a4f70e3435052798c96427293bc33d0cf538be0c48e2ea4eb147409d84ed098547362478621239912ce31784b30ce943e68e3837521f149ce091909ca39b47342604ea584aa3a928f0c49523c149c632891eca46719fc919526f8fa249b63b083aca4d70884934d25f038147ae27091ea96f702645bd526785560cba8ced19d0c1e186c84e50ff9b9e1fbc30f90fe9b7718546dd40a180a60282932c5ed1009498e091926189de401a92fc6410dfe1c1470986870c360caa92cc5ef24b1497624a84f6a3b3149c8ec525b86ea1a6292cc25b2415495e12d89d4a33b18ec8ce52558c763ee2761c2211d85494e31a8352a4a33aec336524b9c261efc196924b0b11493e0919094a49b02647d9519da3da1f9c30a919ca4970f7c09184c0a49313b425e5247844242e2905c641241549161ba8dd8a487384c90b524185e618226dfc3751b7d48fe24a8b22a14f17bc3e847c3a14e1f0a91ec491167548ee12d89cca4731eb43bb52379d0a1702910d2210a9d48d62f683e320d148ce24990689fbb0c443f08fdca4630f8c802522f844246da916c5df0cf548ae2f687d0a16f137c21d50838c8242da258d083096148a629586948f8b1f143f652278bde096c759c55b0c9a3aca912c3110cb61ada725c3691c952a462728a90a343468481051a58a564692834c63f20d144068808dc6a447196c31e85c51d7d48862428604a3e319348f8521f890a182290ec5c324370bcc305521984b6485e1888328a1b30f6486c521583121442909c25b065d44be0198021225d484604c845ea41f03fc186520d86c2067c28886290d1d482e8068686a413373415a4f4781323d1a897c3db07aa44ba903c5db0b2148162739203825642124d5c4e5135547e618891f8a403088477651ff86ea3bb28bfc4e7210b42148bf51b786ea46da1d5c7050ece08841af8dff06a606241b48fb30756024c17982caa3fb17542dd51fb8e860cd28fcc255065147de2b185cd0b2147d623c8608a3e718c470051f18b8a19aa8f7c73f0e821e343438619095d43162f690c4a3db19047dc51eb8a5638d4810500ba01612c2596c52b20712b1e5638375165947a62498491166d479e19f817c9be737cc2c35101862244028f2ceb706560c4455b45bf8b7e19b28f1c0911b8a12ec25e83d5027200d28f0c53309ed477e32a85331d29477680f854ea3b703441cf51d98a562cda7d7c64b1f5d2abe31d863d155d475e1b58fd6a3ab0dd47eb51d38c76190446151758c9e45d28e8c2ef239f08241ce51cd82460caa8e5c2f3075947263108328a38f195c1ba8696a38b089c06a51c3831207928e0c0fd03c538a67148f48a0e31a0432090709ba7374c7d651bf8cc617028dec251048616428ddc1b3075145fe33687ef0e721e248bf51b984aa0f7c2ca51b78e7642528cac67d232908fe3e887e70fde384c11f866aa36b08840e051b3a01612ba2dfc5bf0fdd46c602e826c9d870eb4761866a9fe312447f851af804209b28d6c6250d1d46ae7c78184a3533eec7148eb4a34f203433651a58d32407c2a851a3825640827f8c12b0c9e3fc28d0c78f0e8242528cfc64b0caa2a8a7ebcfd71b8d4676709832aa33718ec31f8a98a33307fc06a51979c2642528cac7d10fde3ae272dc59f1cb5464e33e87d10fde18728c8c4e709c2252a8c7c58d0c1546363f78668a31708840dd51898856104c2dd51878cbe1a828c2c1110281460e0ff8232a3033b2434b517f895a18841954fc18d023f02809c63f0256404a8bec67d0c963ee28bdcebd0cdd45e627384e1154545de19f8c0ea2eb13947dc4fc78c763f1a7c1c05d1f0539ee0fa8e7a8db707d436d50c58b8a4312892c0e722493be60728ef8a1bf020c86f517381d60bf282ac06520a9202e0fd880a9f0f11d47c34ed185c23b4235ac0e50d6943760fb90dca0b311d482c5033840a40ca827c2eb209d3b760858edc9c83039c720517188e211026f5c46d1bd514d60fe8534a29701748a5514584164512899c20b226545be1ba87d89f4708147d147fd80c61ff2700c35d1c0114261058508a28316b48a041db80a6076a8b6c5a505f545ae04280871f7545a633e87e8a2cf19f433f8960a2cb096c15a51638fe219aa8b0c2411d09457e6e682b2a2bb18bc33a515b85d20a128acc02f003a09b28abc241050510061e484009f1f3d540c34ee781e6029a353c2a31dcd0bee7c786a6814b0b6436c821b014a0bea86ac23b21a9455602c8140a2a717c45304b518cb2193c32a8b508a13047c2845151846e0b8413b4f2781da3c9a8a7c68d229b0a54166514b857216348a4c24304d5) (ReplayFast.packedGroup 6 0x25a25dac4c107de25a42f69174974749dc272911f0fde1e24295895f0a422154312862f1fd221245ad9021127a14648604b5b824604ac1e8893c870b0e149a0886c91cf13b40358069127a4084091812b02fa08bc42444db8256048c49483d189da401a1c2c86d0cc61a44290885524ee18ec32484e50a5a148c29488e711d62564188911f20e61fbc3f687390e860ce41c28491266e24d21c2c3a3070a0b843c884db047a1adc1e883ff0eee39a413c438585c21a041948385046e445c3ab48e78a4614b493b84e50d22148442a863b074619240358069269219b43f687430f22136c4738311067241cc2d182751fba1a045ad909d070a00ec7ae875691cf1924272866d0fda1e4426d87ef0f1218ec470934b11ce192403585a50b462ed435b48e780da01ac5d186b70b32156c68085db11cd4d2e312862f0626233c1ae8fe9105e1a3c28c91a311ad4d262918521092221c49a3c867266f18943179336a687124426b4e5b8b4a396a859d1a7066242cc88f4d3380d60cc46824ceb86ca43c2630c06f00d201b4630817302f233ac699812b025a01ca93bd34324ee22129a2cee118c54cce248806f00da01ac0348d7b1a2633bc40888150f121ed4255854f25d70f7c242843499df1924716833111d93146172854f0aa211ac07481ef016e1edc38586c1044a06c4095814118a23b84677527789e249da4afc95f0a56149c4a05277819201a4011801924ee0cf48d5933325d54d0e44286790cbe31bc9a086250c5e25442938941266f146499b8510a68314ac445533f89da359299ec3ef1ff14cee4b7852b12954ce609d81a8a66f032401190c10d1e0d940d4533591b614ac477525189ce4942999c22f02813c4e01e905d1e2540be8178074a5bb0c641b58334a5a30c1c30352a58f123d127dfc35f1f7d49b627f85e2a4a73f2c14b92528ba30fbc2e85267a27a138449b4719846e1c648a85125808244928b9c2d922e5450e28d92d0a2771474952511186be450a819c0ef2065429e28d92dca02b146480a4aaf8c822aba052c73301493e46320913a9f1b01947c846b180c61ac271ec1eb1c793be603191109d33169474c90e48fe73be46fa87f3002600147c65057810a415a158d0a7055f1a0c15782b124d9429e3e887e70ec2384c93383aca03f18f4853500b8a9e407c71643058c7e402a17fc30505fe0352998c12b1d6d4cbe1c8838f01a949fe1ae927ea047408c91e480d8442154230ec80d0c394cb629387d8a65718bc31881208acf03b475143ed8ace0fb42c7532986de3a525a0c64b16814ba6942851d1b8a4ba401a53278ad2098c2c852fda5fa2c720cdc035033636aa992c52b1d61405e1019016a6474c54304531986264c62990c5f10fcd4c7e1448f48a63b0a242f2530b81224c2a98dc21106a94c661b78346a5bb067496e53178a86144a987c0d3261d4c5617385e4a3ef15948fb9313a0921792988c2e7053d17362e686069cef033c73b530f81820c32986c20907354c2e1ea8034a61304140a65307860e0b3a982c3651ff90f661ec8446a3370d848cd53038aca17928cdc51d1ff92cee293852b16751cee39d8328839b07343474b518c82466a5a0cb5116814c061788280a5ff07140e381869fef195c7fb52fd960e0dac56f523d86de0ea2715ce2b1d692cae91f923d16554bee0cc8510a5f316946de52e9844e04e41b0819b024205840f04ac3a5d22b0a978c9fd141a0dac50d49eda5e227b44f752f7961e0dbc57952f5817e02f41ce52f3841e0612978c37506fa27fa6e5c64b1b9544de325913695872bac1be8ac286930dbc7168ec90691257e4af852312a123de47b84e111f54bbe49e84e112a1089e28e8dc5006a04e425e41e583ce0794113839aa3030dbc8c083489f8319047e04ab586de0dd455a52ed86de0d12975c6730ce205540c152e986ea0dbc55d52e78e8e204a089c113022a18e2963c4f10ce9471632592c6845b08b48e252e58a36143a714ceb506de38a2971c36f25c314ac47d52a7a54e471a96fcf3d0a36111a96ec4a30a214ae62b28fca87170dd495c438987120e2a96dc367013a0c1416552d98032009c034806f07ea10d296bc019004e01a403783f508714b56241843aa5a7124c94c52d1833e1452967c62f09752d063298b40a59b02fc05e839ea5970bac1cf52c99026471a8e4c74123914a6694c874aa58f195432b8ad0a58b0e4c34f523f892648fa961c51d097936ee1888dbb24e145d631d91749b77137c6dd84bca5830da48394dbb8246389a2b7cdbb0b0d15b62b6856e8aef19442bb52ab8bde4aaa95bc63d0bde4ada95fc63d256d469e32591a69f5f1a647d78812a57b13942738a5ea16742cc3f652ab8c7a096c3f387bf8f7e384c19783290246187c95584c09f6313947d852bb87be49d23ebc3110cae1f5a95cc52720de38fc3ec52b784b6185295ad0bf0c0e3d6c30245778c7a0c4435b87e50aee1fb419485810cd13f763288fdca5671fbc9405081a10212ba958c25b13ad490e12d9242a55f0c4432e87d6a55b177c93b52ab87be1622954d16f254f38ac90b52a5827613bc25e52a38ca63a52811d02306554a5e240853c9f734a5c7dc52a18a423f448c3529f8cbe38e294ec05d04cd372e3368dcb0d2d3ec63278fb0a2fb18ec8be52218f62488294dce6d0ee14a6671184f89c6f)) (q (ReplayFast.packedGroup 6 0x17c96e8335120e0da41b883610d361edc1aa895b0a7a1b040c48c631dc23ee2025c31104ea09cc2d18e790c461f94025900c8d3718c4317869a921f18c4317867f0d02256c483869b833e3fa41b0869a91f70c4403580690e721e2490b832b1e8a048c0be817f119e1f4433f868112b6241c28d819f06c23f22467c3df04aa160c2ca89648f67124418885510f621ecc3dc87390f121e543b3921706563d1426c8499075a0ea40258331178a316c3f080e3119d23ce33c806d00d613b44aa910d1bc633ec2a88d3517a213447bd87b09157010441a8679070a18bc4558041106a19e446188ed06220e1446b864900d601a449b849109ae1e4c3ca87390f66393c195484591ae010441a867923a619244b7867d11e6211449b849109ae1e4c3ca87890fa21ecc9478f4491e720d433c8041070a20ac06680c90a8623cc4b780cb019201b4476839f1ae123ce06688d70192150c41a8679008225bc1c2882b1186208c32480cb00d601a4476839f06ea43ec9548c6b1a16469480582d508ce3a32422c385008220d446b84ed019a03242a1867912de20ac317806d00d64ccc6bd8d13126e33bc40a87b5101a255442248d7808220d433c894a906b0e14020882b01960324037806d106a252c32f8661073e4cd44a4895106ea13c46c58da11ade19cc2cf8db0906b20d40208884919f158481748ab80de13b44aa910d1bc63502424c06f00d636542698d02906b197c9a0482b924219e432f89250a56244a020c385008222ac63885210c9218b4317882b1226234c88082550cda1fbc3c4831122024274091883507a2243a41ac12b1e8a20d41ef8fe911e61a048ba85830b2a246a415c9170a46244a020cc710c9218b4317882b0cda1fbc39c87890082257c33188490cfe148c8f688db1292485c5d18255125244e41ef85830b2a2512424c04110e120667a292eb0aad01061c280410a32146c6f18667004600640a08848808331c44158649070a18bc2908511031201040f8822304422064188909d02460854333884980d601a48f348198c5e1484324866d0fde1bf43a788190e7218ec02f88db0a5214ac41788491fd2394446788d71eba1a041898b5b1d6a0db47dd8491024e04b436c82390fc2157c355404198e220ac1c28040914f20ec7f488fa909323bc33188ea8083192433687f90ece0eb43fb87b50aae03ac02f83a905ae07f4234862f0a421fbc37e874f10321edc3608511031201a44538de310923ecc8c5804108ae01d45af91ec914f192433687f90ece0ea41b485210d4618bc2908fe90c9219b43fc876707520eb416b81fd08d203ac02f87ef0dfa1d3c40c80b70eb21ce445391d506d6242a453c62f0a423fa416b81fd25c60e1c75a8ec11f7521261b485210d462124295883a90333ed440c482b98e2148431788a31b8e1fbc3fc874f0ece340446488b50a4622e441583690d4520ae4158fe90a36229c2888319219120ae718882a9a0314ac45a45558ff21d9c3fb87b50446155407583ac8933041424c84d898e3192433687f70f6a31c44068e990fde1e241c2862f1a0220ac7ea8c6111613f56333806b00d2393c8104d018c923a64638862f070a19b43fb87b5101a39447ae81230cce01ac0348d009ebb19b43f787892042427418888d69ca301ac03484ed12aa378c417817f062249ca638ce99070a1924317806b00d222ac469831118e2243c27689551bc6394484e4c718cce19b43f7878900d601a48109251024631c274cc3850c9219b43fb87b50cce01ac03488b511b60c4484e8e4f824634062a88c71842a479a636c91306ea236a5dac19f12d30d841aa496388ea08dc74c4959887e178a4aac51d1fa924be036806b1af60cc468946ed89221fbc3f687f70f1237243c887b520423d14727910509ae153c2a8812b079207bc23a80e9044a1bb41ff49058cd21fdc3da854f090a3ef21c2c38510aa49dc40f86490cda1fdc3da854f090a216c8808fbd0c0a21342ed90c691c30634756484380de01a463685a518e1207e272886c870b215493b838512d221b4324866309ca19b43f787890e72133c29185210c7618b440f88eb12b2210c48293370d023ad449a8fdd04aa3d142bd83df0b2a258a421c66311d618bc4708fe90a32210c49a88ff8256425240fc64909ca19b43f784cf09a6148c0fd85210c76207c5da93470e72192431788ff125e1a041898eb709da1f84091855b097e0fbc4aa4bb58c5e032401191f3176a06ac4978c618a3a04ec9244bb591c2146443348e18c4a430240fc789204204ac5da88e0903320648b58fe9103d238631288e119d620ba5dac4a50e9e18bc5da8123094a0e8c0358069225a21c4117851b1fd205fc288885f18c206241988b5a976b048c035806902fa08bc8964ba389da2e8c92784be97470f7c1f790c5128923fe47d852311fd2d6e189834692d30e140fd852110aa49dc4af896912a22d6c970831309e619243178ba30cda42743f781052612136c3a786e90dea06443ed88da9747032401184df227a146480393390a212d6e4b4895f0a42215493b86490c5e3fa441d93350622136c84a909d0e7e44f42a487030a3248540dd4969870a133c295927709ca257c42a863b0c9218b4317911f0fde1ce43c48ba312161a041898eb51d6e1f8412a812316b6212428d8bb5127a3d141ef857b0b2a) (ReplayFast.packedGroup 6 0x5e4477806d00d601a42959137091e33fc69b8c6307f633b2247c06f00d616944218d431a1e33c41fdc0e10ffa00ec7b942718096032c09684df223e1fb46e4864f0c760334064854300de01ac188888b0cfa14ac34c925b226e08f413883310b4a343a138c06f00da01ac6bc8cff0b42134435b423d8a56193c26f86ed00de01b427691fd126906ee26f911f0fda37243f78789019a03242a1823d04e206ec473427189be08f488f87ef0f120334064854311ce01bc036852b1b2e359c72d91fd11d508f688f87ed0c9e18ec06680c90a8601bc036806b00be0fec99a881d11de234c60a9137234e34146cb8d670aaa0b9423a837909a2396c11e827087f7447c3f68dc9111606ee036852b03761a62096c0cb0096137c45a812d024625447ef87ef0e72425446d43858ad63f2a096c04b019622d41c2895109be244c7ef87f90ece2084037806d00d601a402f84ed12524214093812d07f614c42978c6d0752372c1d3822305b23a4436c8e9f0d8a01d4629905918ad0fee7ef87ed1b9245bc46d43858082012c06588b51042254426f80cd0192150c034805f004600641d183fb09da0e1449489411fbe44dc8d387ef0fee1e243da913907be31421fdc951019a03242a1895f070b192c33e84df09da24a41fd848f1fbe42143f784db0e9e20ec1c2851b045e3c92247c06f00da123c31985bd129218ec46d866d1fba1fbc2ad8789203225121fdc5c30c76464c2f685db12890e160c488db0fb6421426d88a68197012c27888848097012c06680c90a8601bc036806b019619f41c2863b0c960fec7ef87ed1b92168c29586991b6e35ec6898ce7125e0b842688e5b020a07e40a5823d1e85168e1c280cb07f6012c06680c90a8622d42d1895f200e24a47ef87f90ece1fdc3da87ef0f1201bc035806902fe08542ab9085090a136c21a883b07be08bc2558913091e48f445345a380de01b40358db71af6344c67a9137234e396c23a8403020a07e43ba8df502990fee06583850c9618ec33e804b00de01ac03484e5227a401c4af817f042a0fec1f789450bda38cc8ca84850b8610ea1fdc439086a170c242866b1c0e154a1c2c0cb070a14ac33c888487f317b471943858082386c4a540cb80960104035806902fe08541fc895100de01a4272911f0fde1fdc3c487b50aa2257c80388191279012e020804b11920e1406543f99c3625ba1c2c951070a048c70d896f0c9e427418888ee870b01bc03584e512de19e40b584cb0992152467c40cb8196012c4a8804100d601a41c284e512de395409d8de303090e160258951019a03242a1884907f1032e02589511192048c020802300324bbc49e814120421e3c3c687410fee254406680c90a86032c75b890b06c2447c4b786791ca6257c1cf8fe9033e18dc1aa404b82460334064854300da01ac0118019004a012c0a081b1070a14ac62c867924ce35ec6898d9d02d6351407083fb125e0b843f58f6f1b0e354413382a1058a200c67143fb8a56469c80e8936870b012c0918041116a24a41c2917f0b450e1633c9191210a252a025c04b10d906ee6998d668097012c4af867923a60334064854303760e144ad84950caa19e433e812311da0c4484a87371c461adc6e0855912b10fe6037806b1a0a36742668d96870b06ec32a8123019201bc036806b004613946db8d7b1a2613448598385036206ac6978e7f0dde39a48d391510b7d0e1632a84e500da35ec0358d1300de36dc26890b30376048c0648023027606ac69781f3021639fc37486f52136063a0ddc6550cf201b446188b909ca12541fc8d7a80970334064854300de01b4035804b0cf206ec32a8385118613946db8d7b1a2613441fcd0b311450e1680a83850cf219f409183ef12ca17b4713831111d90e1632a849b0a3214440c48123019201bc036806b004613946db8d7b1a26134485983850362188c0d48341213a469c18b82e103f23e147338382870b126c4aa882e837719e424d8123116a252c0dd883b114e0fe418992788377126c45a85190a22048c0648023036206a40dd891304420fea0ddc6472181012e09180410a5622d402581bb1296192c1c2909c8c473edc8c541bb8a5639540dd88da8b47386c99d41bb8a56126c48991b70442255441d404b8a56126c06680c90a861464288818902461524025891311b606ec72a933a83770fe441d90951c2a06ea1c2c52b0622236a025c5490a56126c28c851103124054025831307de229c4a2918b0bda497a025d0230656229c39f870323150106317804b0b4644ec025865f0cf2257c3178c6f0b46146c28881891fd24cd40208549070a199c41592ef11ee1f6c3a787612479168e1c2804109be01ac0348de302fe0e14025865f0cf24cd402085490cce20ac0918855236e222a025c041103e012a1fdd1b711b50fe626f89552279012e1c2804109be01ac034804b1bc60cfc0c2404b808218bc025894a828f43dc91e404b89be25549334041870a1924316862f019202ec02088350cf2474c46188d7108a198c4b688ed062222ac4798937009608541198551121e1ec43e887390f12485c4678f44809719e431786491056198c4b688ed062223cc49b849107f20fec411862d00da01a402f87b3221a086c11188fb0e8a1e4c48785a309b2051c02545a38cf223b441186490c620334064806d00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x6142458ba1181904d609a8232927b03442bb810f02222ee4322915917b200bc180893d0422304c38f802300520c040178577021e19148ac8bd902222ee449e904f178e03845d3810300623bac36086c70dce2d5489481b518122df420482bd12892d560f98df51d0605342918190927b2e9c6028e8517e208dc76845778e3e01c431586430c520c1c2bb8153024207fc8f34577986a258c32291590c86191c5d2816102ce045c5e3893d17722f645aa8b8f0366260c4be897512fe261c4bb84910cba47b42bc8576974b040c32291590e3e30d401180291e0a122c6e58031003a191c5d28be5171a2e7c01d8e0700ea2f8436086e722522fa424083f517c611245ef4ba58e3e30d401180291e0a122c6e58baf17431c7c01e846300e2040c018801d005e1914323830105e60a8470380750d821b0c3738e7d07ea10dc2ea828117ea2ecc5d68ba10b4a2e925facbfb17ee2fd4894844917fe12045fc4bfb8e1a00f40308647046e09845fd8c2507c60f8443486a897f744a48728c2f189611242408c3a975f1c7c01e8103186a0c0401180291e0a122c6e5802f175e378c36086e71c0e30c48948c3f0c0a12042ea8c37050202241e7905d17f5381e20c86049bc73bac38f4dcb81ca03845e68179181930d64b18307185b190c8bb49639802314238fc64522b200bc18083071b961c7c20e85d508520a044b18c178c860cfa600c6430c8e13842728a2292c72f646038c1918122fc41e4896297a3287c51c84e3144d2eae017827e919f132c628471f86020c1c1848dcb0c0a008c014802f0c4e189420b8423091610b42db80d50502054c4678c2d175630946148c010e3d233e31286270b6e19148ac86430c8e305c5f58b9f17ce2f8460084cd119e0f8c5e84c178c4e18942db8c170b02378c600cc010b3a167c61a4c019802166c5fb4de38c8a28da6e5c3071b6f190c19f8b629b3b05cc5b14d9782a604826cac28720ca0b326c5c4771d19361e3138d81857a179260bc643067e305a6bdc03300423e626bcce911df235c600983fc9adf456c46989449aa337fc10483529627150449780d495a72bf4569836b16251b4e4ee923b14291b462f882b48d9b4c54303418f82161b4436686d30dd61bcc3858e7f1de6063a6a2c4ff11f5350e205858e925b139c496487ba13e21ea6a0c49109c612b243dc08f128a21ea69dcdc71c42370a69cc64b0ffd222631d926e90f721ec4444925924a45ba497c0c70186024404693168f9f18c431a85b68b9700e42e5892f0f9e1b2a69bc313204534d6340822124dd222644490a91c7134ce63c8581190934be1be8e949a27024404785e89a1f3a7c1ff4d05818e030c2a14d03852e0d7c8888d01859a33fe0788e8099f70c5c092832a99c719146714cf987c62a625d2cba5175a2eac0728dbc99eb142c6f34cf184da33be14a82ca99db3b9417e4ba5975e180c5d24ce78ca2419c90b4ce3858a09a264fc61f06511e663b7879898e3229c2014c6f9e121682636cebd23e12ba62f78ae898c739ac2c24c5b9e1201e262cc55b20f5315e0728ee098a7190c32380d5227a252a628c64317a2139c5154c15891a18325e8c64714392f168ad860697471a046ec4b5f887e3e4a5a6c64706ce3de258dc38d077d2ba612d856e958340148c6496f89023e4a4b6c20b2635259633185b892bf19140ea48f391e63baa4adc6470a321a3a4aac5272209254632785231c1520ae28e882a8acf01342b3494980b612ea1a2c37d06320d124a2c56b0bc9250639982f8822b044408a851089831474260493d8d161a240f0493796362ba41be8ac0926b11d48b6492f81b201d2494cdc306d6390a492d0f72171248651c891ba4ae27a248bc0390135244e085814c92171594485490f82160642485d3151e21241e1b281e291f71204870407383da01ca47bc24f1c1923ce77282f691df167c17d48eb879e11b41ff434786320d1a473c087010a327a46bc2d305f9173e69c8d3a8ac7158c2e7859091a709241768e84919f2cbc2738b4c919311fc1eb840891731674873871b0f9e171a458cfab07fe22ae00780151d2d229e91c85fa914711dc300488b80c6019419c48518b8a16a224bc6eb0d56125c984456f90a218442b74851a1fe19aa424c0e31b0201d2422c7ed223d210e2728fae907741ac71648358902111a417c56b0b7120ae6e284ba904747d42f14821888a143a40fc4cf066d20761b18ee890370c647d9836b0df63a9c1a3481980ba4c2a3fec4f51a3d1fae32b8e190fb11ece0ff81a88ddb018474446e3811e022c16488508cf300ec08381b301c23bec0c8463783f6132c984462388e63d5a2dfc467099a3d5a099c6e91cda04ca2dec0f900d2084478745a3811e0bb406a45a188da0f3c1fe4555820e07ac0c84251853e09442f144db822e44ca24cc03b0dc5123e0f9814c87630ec4347427183f63cea11ec0f308f23a040108446837714648a3412d8a363cf2065d0871d6d017e327909a8097033406485430096032c09681bb1192137c88f87ed1b921a64295913705ca206c3fb87b50f221fbc3c4864f00da01a402f84ed116212448108f4524a2153c26c84d7093207b407484670db21ac436290b3268906ee138804b019604b40dd848f11de137c88f86671e3a08f2247c2710096032c09681bb09be0334064854302e6) (ReplayFast.packedGroup 6 0x23cc780828a9817134c6054c4188d6322a61fce5f18f130ee0098015029a39d413c4c398eea1ddc6fa8e69029a004413c4c378c06324261ac417191530c603480f701a930be0f782d70f6d30b604382dd0db130ae0af8c80984f0cec612c46b1925308e2149042983f2e746394c1b85b2324a5d6c1fb03ee2eb46394c1798fe03ac16c828705f20a8c63e4c0b82aa31ca600c41d082e18125ffcc7d18f231fc16482a313a12ece07280748a5b0a8c17c421b88ea1f8c77e8403043632242968bb3191d2fee8b08c788e4f0b7c3934bf99cfe31d25fbc3cf0796321c2088c8497eb021c88e4be998fa409c63a417582ea32025dbc2e308ea16945f18bb697cb32040bd8175191a153463b4be38b4a11d474f8eaf07fe00548724be1991a2f7e0bd8c8096ab03ac5aa4bd781ce07c45e54bd397a631f4866871097a7120c1088069206e03d463b81ed205231ca5e6c59d10f60b547a885f908ea11ac23b8691190e322c6478211179a001c11d8c7d05de16f462780750d921cd4755839e979b167416a82791d3a105c6274bcb8b3a0b545e5800d219d2f2e16a806521211c7e2ce871f178f000c0068e6e978302242328076977f01ec6274bbd9ce631ca5d9c467177a1f4c74f83ff07922ecc6424bbd85b2119c2fd4bb391f6142c63a81f30e4b31cc1e3cbaf1901086e1e78c8907923214004800f078e086c64882d901d6119c03386df0dba1d7439285fb0b2e169463d8bb3191e23ec2838f8318f240b41438c7c976703ac16c85470a96323463b81770dda313a10dcbb322e6166c16c846704360ffc3bb87ad1f0d086e16c859b08ce31c416c859b08ce086c5dbc7d30bf5086e00782d901d62ecc17c859b08ce019c5b78b730f96171c2e485ef1f0e1d7436f821b0a5a139481c4bb385b21cbc3bd8f86975f057c63b81eb175b40a463a4b9d82c632025cdc367013a079a428c4e716191f168f887c510a124de49b8b0506d62b7258ccadb16320dac5814abf972e2afc1be8ae6972f0dd41b78ab6957324dc1ba836f15712b0e56192fc90a3156c4284b8b81c208925c4c35f1aa12c3e58789a902562a3a5c3c51b25f52e165c28cf308a2322a5c2c455089232225c1c0e71d812e065f38b9f174a2f825bcc3c920550c2618383091b6e258c616842d086218120a7c1ed099a053a49ec1050d6115de0e78b748613361c1838309182e2df2184c309127a12143458255059a01c42bb82a1100611542268b79060e305a5bcc1b10c8a191c6038c0b07aa0fd414b805b0c0a2e3c21281b7030e1ecc5dc43098d1624f412a82cd0aee191c1848301060e0a845c48123170a2e2c0a0801900b62e0406c88031e961b045bc90511706180c5cb81b517a62e1c5e54b97977a2e1c5e04b83979a06d45df4b7981b2020c0308b83183e2f345bc81ef036a2efc8998c41187e0b945cac4770f6d2e0e06c808300c2180c5c18451170e30e45e98c4d184611e40da82e503de1b545e087b7041611dc6244b878c8a190c32385811472287c8bf89e49707020c60d8c2f179607bc17281b50f6e2ef423b8f1b18552e0632286430c8e2e0c5c08603170e160450f8a3913ca2e4e90289829717190c0d88803067e2df25c2c08f02da05ac0ab8b8b04063dd40d8880317062e14600848b18a52e2e4698ba716fa30145f880d906624a0a5c4c68b127a095416680610aee0c2418382a117262e5c5b8808301b2200c7a58b9d03621b045ca8b8b1f462e6c23b9183171207dc3db82e51eea2e425cac1b1010606d45c49051172207bc17287b71f5211dc5ca913317352e4e3218309060e0a8419f8b92974b13346284b9396fa200c0d881b9036e2f1c8c18bb896f32fd4613493d97ee361c49e80610d160c24180830705420b345bc808f0106036401c807510061b040d88b9317ca2e947d18bed17be2fa4228847717c611e478c8b9f03f61edc17282e317ba2f54101806d206d2e4e6c38b79060e0a8440181b1127a19143238309089a11545f18bdf07aa0fd402d8b8d036e460c5db4b7580a6050249ec301060e24f407080d917863b145ba493d975e2eb4322864706020c1c49e8be5184e3b1415c805d1af60fd249ecbaf0aee191c150893d17662f5c5e58b81100606c40dc915517252f5e15c8d7b0c8a191c02e83f49767191c5e18bdf16f2200c0d881b9171a2e8602d8140927b2ebc3228647058a2f7c02b893d07aa0fd249ecbaf058a2f7c02b82bd17ae021c5e180610aee1914323830117c611945d9807500762e340a081c7176e24f41fa81eb07a62e8436f82df17d92e865f087791dfa165c1408ba097671b043b7854d17ce103449e8be1084a3bf45f585970b3e0a045ea4baf9b0e0c1c1808bad175e2ecc5bc8bf785723f325d9c57705422eca5fac451186d2ece5d9845517c92ece3238803036206e48aa8455172d2ebe5e18bcd1d8a11545ba4bad8c06189c3128bad0b72189c6c08e5d0d16234c1664bad8c4e2eb414385e4975b189c3018ba5175a0ae42f24bad8c8a191c5f58bed17aa2f7c2ce8a3707c628825d2c6030c8a189c3128301081616dc49e828123622e865f68be117aa2d561718934927b1914323801f1e2d1c7e17180768aef190c183833f0aee1c7c00e8309127a038406c8bc71e522df249ec577021e1c7c18383090c8a45645ec893d004600a4782813500e2)) (q (ReplayFast.packedGroup 6 0x2fe46488531189e05d42a58c768a63167417182790e361d742984bf9881e410a5cac46b08ea11c46458c87191202443fd4b8588d60b9436c4b73990607e463981ef1407057c63b420d990a321c1e4846700ce0244247800d0902324c5018c77041a01a407b8c311e061b541758c7b18fa320c2d281ef1a1e30b2106cc93190e32146278b730b2e08325b9c467091e36f2501cc8708ce3214247800d02ea03ec6278f0325f231ea4bcc59711922e12407c0e100e910061fb827d8c0616ea115c71b1cfa1de436083ff001201e2106c5a5029f456c63d40b585be0a32058cef907f9009600682d105b230c463f400d816a322c61280b51916083463b800d190608440b2400d816a322c247822b101e313c1068c77001a1004639400d804a31ec03280b51916123c00681e905c21b64757833104fa0044358400d816a322c247814f190e009463d8085016231d41038209041631cc6418c8f001a132c20d8c8c901f083463b80b51916123c70c8164841b02d4645848f004a31ec0f4820103fe080c1068c72891f03940748a028457165c0a78c870456313c2088c85029e321c46480b5170908ae115848e8497410c644422b804a31ec1708275190608ac125448f8b2e203c646848f00063002407c14f190e07a42068c85007e1bb40448b728e3f01d400483fe829f02d4645814f18e6080463b8401841e05962a58c8e829f02d46458467004a31ec0f4816518ee03a40a784d3191e0844105820d990631d481a82e10662381a0a7c0b51916059463b846701d21fcc627814f17c1059605a8c8b08ce009463d817503fe08141018c4f18ea323c64180e509a6203a0a7c0b51916119c0128c7b099a053c63b817503fe080c6278c7519060394407414f9c1a02d605a8c4f02ea31dc1068c8d02ca1bc42008c730e3e009463d814f12f22fe2200c0b5173a313a106c0b517bd05963bc820d192202d4627802518f610b420b8423191a321c642859f080213242668165191d1c7e20b8c86841b02d42178c4e82cb083c63940b5816a32440b28c8304060834104821118ee31cc81a8c8f01c2108420a8c85190e00fc7b9912882cb02d46488d8b02ca31cc1008c7701c2081c63a8085041e323c0128c7b05c201940f48e4119262e543974165804a31ec05a8c9103d2441c0718d8a816b009463d80b501c231dc10081ff040631cc63a8c83066205947688df5000e1b1c03c448f804a31ec70c8c8f00f61b0436286e720aa320c106820918e631d42659035091d02d60128c7b016a07a438f8c929803009463d806503d23a240428c75040e0824600471f85c61c7a05ac0b5192538660128c7b03d2083c1088c73220e320a05ac0af016a009463d81e908ee323c107821118032ef46414bf98662320a5b9c8c919112dbe07380e3140731dc0ba8c4e92f307a41068209042231cc81a9127191d0aa616c82fc82cb08040ff816484970834104816597f231ca012c02502ca313a012c24b004a080463b80e100c2083c647820d190607a403a86c511a631f461684771925092e067803d17f505ee2d88280804b31cc012817a845737d4363807a82f7033c7428c770406320c0ff8c7501a2033c06480c316de2dcc1258241049231e463e835b068608b4115897913fe070438287030d0e1d9415489cb23960b22012c025192505960678e8511a6092c6008c7d190e05946398c8102f632342668e190422082c6418c7506b60d0c5014e19990205ec646817518ee1524647416598fa0834103820f02ca320c63a835b191e32341a184c9140538566468e0d8a9a322a6c5c60318fd1eae3d587748287134c2014025817a033c74288d3050a090463e8c79010e0b7c0a18d8b004a313a0a1c8d318fa0b7c04380cf1d0a090463c828503d232040a18c0102f6321c6468475099a35e40748c8b084610bc6428593192216045134143989e050c7468c9108ea16c46434e0b985a1b147754e07810a1ac20a1cc93189e038464180cf028631fc720873322c21b147758c788287313c070814318ea082c7038c8f08ee397463c8e8d028b234c0438c7c8287381c0f48c4f010a050c643859b08ea1ab20a1c2150286062410980851c0e03446278b711c1600cc1268241049231e420485b51d1a395c23881451911382e0678e849c0f033c16f8c7d04923a126f1c06f10f6035481b82d105e20bac63e8c7b18fe08ec62682790e361d747a8453185c6118c241847b08fe17fc6478c8b191203942988bc09b9703943764d8b8406084463b8d8b191d00960128db79802321a012c24918fa324c16f808704820bc4017802b0b2e11d401284031b6e35ec6394db78eea37d40ba8c7703da3be40a680e701d240d463f8c8b0412361e2458f02804b00bc6bd8c73004a134c1088c8e828b141c81f402598f231cc2668c8d09a6323c11a802b004a035423e8481191632240a28bdf97be313a0a2c3cf00ce00f477e86b50ee205143544d8185be324a6bdc20d02a935464698c7c99e713340a58c8d03da05e463b4c5381f63c6245ccc791a6622e2626c59d1925312e2cb82ed18fa0ba463f8c9300c60b4483087ad0bfe034c06786910d2631262a18c8e82a30bb463e808705d231fc649806305a203ac2359090801b07e4031833100161b647548eaf002209f2005c00b001a0542479cc891192321a145c2d30546) (ReplayFast.packedGroup 6 0xc13e8c73004600341988711190640dc63e45b384fa31cc0118029001a16ca08ec031023a10222d9cf5b01fe320c781833118f509ee22490d71911047613e8c731c0e040c231848308fe11ec6478c89191607ec044848f1d2211ec645848f04fa31cc03184630906323c0fd8e0708fe322404487b70d82132c646840d083632147708c4e8007000c2418c8f04fa31cc23181fb08f6322c24781031c0e11fc64480890d61000e08e8df50d8e16cc627827b18f6000c63f840196de01ea001c00d00060ba4232427b8b66313c08e8df50d8e1bbc7348e07080209ec63f80af000516ce0ba84170836385463b427b9c0e09ec03a44019f2a09ee0038276823b09f46398401190616cc05981fb191e047463d8e0700620034204859704f6324c38d875d221e17fa08ec2f1023916ce13e8c730206052a200c27d18e6040c0fc814a800709f463980631c0e040c018800305d20bac1738c9318f6320c63e81f9010e100436c848f19161054648859d21aa39a43778f84878f39d486a400384fa31cc7038103004600a400680d51862035c07d8c4f18ee07b40a586b11bea000c7b8411d84fa31cc0178b7103f607b40f98c8f18ee31d47cf811d0b660a0208fc11f18fe0f1c5d58c7a88cb2e5464943c784fa31cc0fc808700c6381c19887d508c6120c05b8c8f19261d6477b411f84fa31cc0fc808700c6381c01883c718ea1eac644811f18f60cc438f84010eae1b641c183871f36119423783a30d2231dc6458c8f1f4606746ee471f88c6120c8308c8f1162324a08fc3c718ea047c08e802f16e216cc38f80d3050122c63ad8ef68e3f2dc41e38c75023a047c2d9871e8f570f1c63a811f023a00c45b8847f11621eac63d48b188fe1f5613e8c731c0e00c411d833108021c8414744019d5e3ccc86a43c784fa31cc0fc8103078e06542798401090611fc64784f519111006703827d18e607e4031840120c21eb4649871f0c03165c2fd4401992611c46ed8c88878f09f463981f9010e018c70386f71d061b1405b8c9308d6322c2058417190a3e5c627427d992609f41e38c7f05ce0ba463e8c7b0c021c4c20085970e211006300827d078e31fc1748c7b00ca045c63a8401010a381c47986d7173a320462780e114051c7e01884088c03045c63a827d078e31fc1758c8305ce31f41a182e918f608ec7038600878f09f4069811b023200c45b883c718f61c7c64387ab8b66102238fc3c718f62dbc5ce8c4f08ea045c63a8401010a381c01782830b2e1ab22d7ce4119050f1e5b78e07003a00bc1e3846b08ea23cc6458c870b2e102c20b8415190a313c6488f9711721b2439a87cd05f23bfc2e343c780ca2dbc200827d022e31d4042811b0232381c01886dd0e6a39a41e38c830b5e313c0ba8e4118ed16be2008065022e31d40428e070db209f406980310b5e2f8c64345af8812165c03b43c781a602fc1778c7d047643941e38c86880309f406980bf022e31d408d81191c0e00c405580b303d607d463b8c8302ea0bc46498c4f18f60f1c49a8c86878f00345b88de3192216bc204427d823604640188023005200345b8827d01aa100464383c718ee03f46298c7f081248742d78c90878f324c0148023001a09f406a83c708d6123464545358b6a32221e3c11718ea07ac2008c87078e322429a85b58b2e232229ace0d18f6019408b8c75010a381c0148023001a09f406a80d70dba1eb42fd8c928803324c0148023001a09f406a80d71c1a31ec08b8c751c0e169423a8400878f324c0148023001a09f406a80d71c1a31ec08b8c751c0e11c41e38c870b4a10062008c7703d622c2200c0d702ea24d462743c7878e09f408d811900622dc420486630b690f1e64984710052008c006827d01aa035c29a8c831c1a31ec08b8c751c0e040c6248065010a07dc05b8e8307420d0486e427d878e383463d811718ea046c2478c8b192611ec23e8479190e323c28b8c890b4a13d413e8c4f01c6038463f8c7702c232342648401167109f663a848f191611e4644847d191e13d423d8c9302ea31dc0738c7f04fa31ec2478c8b08f6321c2d28a30878f0f1c2318e0d18f6019408b8c75010a381c36e87ad19261c7c23f87aa8e3f045c63a8e0d18f632246498463010a381c03286df0efe1b6436286dd0f5a1c7c27a8c8f09061eae64385a50bf51c7e2318441079e0f2c6438c8508222efa300c773051d14d608b8c7503ea383463d8e070206008c014800d1926180406b848f01aa322c23d847d08f2321c6478c890b4a1a4c27a85350992323438f87d511451c7e2478c8b08fa323c23c8c8909ea3a0c0c8821f02c231da29ad05b0f5614d2300cc930c02045c63a80851c0e07d47068c7b00ca23cc36e87ad0e3e323c70c85a50b3a321c64888c9082a32242079041191538663498e0711451c7e47980311ea6321c6408e0d18f61694032811718ea021470381f50db21b1474f81630e3e313a479c47508e223ca300cc931c1a31ec0328117001a3864331860108c611dc62446018b2e324c63a81f5010a381c36e87ad0c021a4c647896f001a150a70cc11b02322dc42dac56b0c7116ce2d985b50c71381e168802f1d0a381a706c02f1d09381e63d8d8b85c6324a687c69d180318b42f14bf9985631da126c033081223246448c9317f231ec124824d0bd52fe62418c8f046a))) (q (q (ReplayFast.packedGroup 6 0xffc74f806702ea31dc001800d0b76013c0aa8c731cba234c72f81ed18fe31f46418b6f1859013e00780250b762f94645842301f201a40068593009e122c2d140b185b21b62027c00f19222f9464584231a6603e443d800d1b0e2ffa012c02508f6003c3024025801e324443d800d004a31ec0278c7f01ee3c0a027c417001e486a012c00f192221ec012817518ee02c464781f10166320c0bd8c7f16de013c720417b8162323c0598c830d26003c648887b004a01a400680f70daa31f4388871b0eba228a059c477001e324443d817518ee00345eb8c7f05d630c2058c00f192221ec012817518ee02c405981ef03d6320c5e98c748163003c64880b118fe2dbc3ab8bca809f01940078c9110f601a400187330e5e3abc7d4827921ce322411a8c7907ae013c01a40b1801e324443d802500d2003407b86d5186231f41758c8301620cc460f40b18e221c5c3ac87130efa000c006817b033a3a3c0588386833b1c44389877304760dbc147417b8006003438a8383016331d41a0839b09e6142c644847117ee1102007c00f083a321a007c17b18fe306c5ce8c73085e322c0ba8c77091e2f8423381ed099a02c40078d7882f710a42178c8b02ea31dc20e854b1846323c1068c88816307b426680b0828709340bd411f96de3cc208ecc7303f22ef2057d05118e901de0708bf8800b21ec5b78c7f091e322c006807100fe1fec64380e118ee31cc00284cd191a05e4640400598e621ec5b78c7f091e322c006807100fe1fec64380af015602b40028c8f1e2201b463d859f187630e41ff400598e621ec5b78c7f091e322c006807100fe1fec64380af000a01dc0a1806d0b3e31ea002c7750ef237d43658005225101fe62780e118ee30ac6398b6f18fe0ba463d82eb19060cc4649859d05ce31f43888e7d0d821c5c6fa80ab02960016002807880ef003406b848f191621ec5b78c7f19261fec06a8c8708f240ac1e78c88805301dc0148c7c80ef10fc7c9828680531c74014902d187d00a6238877b18fe18048ad400b8816321401f8415192221ec23d806f090a003406a87fb01ae0cec63f807518ee1b04364877b0e6a2f342d740038062000c643807718ea002c231847308da323c1388c888017324c005807f18f6381c0018c870b4a229c82c400b80fe31ec0058c8f0006321c0068029091e2dbc08f8c8b18fe034c2d982e70a7a324c63e85a521aa442c1e340298006321c13e8c7300fe31ec0058c8f00ee31d40818023005204740f681f9029231dc6418175189e0a0c6498c890b4a0f3c0ce8f9d19161f8c3ba8df519e632020cec0bf01a61c8c6f3838f033a460a08ec07f18f6000c643811d1906101417582ef18fe31f464980870476169487644058a8a1014649454584fa31cc0018c87099a32340318e070db21b1403d8bde823b09f4639807f18f60cc4649811d04fa31cc70381030d6210160018c8700fe31ec2d2800b191e01dc63a802300520034043808910fe31f464484810a16035478a85e1237d047603f8c7b0016323c03b8c750006321c00680d3023a021c0448c7d1912142c64985450bc216948df887e823b09f408e8c7280ff383403f82e918fe2dbc13e8c7305e2320c0fc8c4a878f01dc63a8003190e13cc2858deb19110a0e2408cf484ff1204138c50b088d047e0118029001a035c24780d508fa322a005c02f001631ec7438c83001631ec5d58c7f16de09f463981fb005e0a0c6258e84801709f4639800b06620f1c641400b84fe31fc0018c8719261694138827d18e607ec2698e070206047c0058ea8878f09fc63f8003190e324c2d2827100ee31d413e8c731c0e040c0118029001a32041d9902718fa021c1e380d7091e03542458c8a878f07ec2698e9084e3000c643827d18e6040c17382eb18fa320c19883c704e109fe6498b6f04fa31cc0fd8003190e134c70385a51f5622ac20240779926000c643807702a32edc63d411f8006321c13e8c730206008c014800d01ae123c06a8c8b08fa11e4647880b191101de03b807f805e0a0a03bc02f1d0e320c03b8c910b5a01fa08ec1031c0e1ac203fc003190e324c23a827d18e607cc04280631c0e040c018802f175631fc5b78e8511a61b5c0698c7d0dea0d0c0ca84f3207d01de13e80030312170c99587cf0b6e18cc090400380fe313c08e8597000609f46398e07023e31ec1988c83190201dc05581ed03e631dc63a83b5204e31f411d8e9d04f101de08f8c7b005209f463980030662320c703811d0b2e1c7c03f8c4f02a20034640827f18fe0ecc3fd8c8b091e2fd463e902718ea021403b427f80fe313c38f811d0b2e381c5b78bc700ed054617582ef18fe31f45b78bf4823f1c7c001827d18e6018c017827f11a63a1463f8c7d05e22dbc64181f9023e41841b5873511ad01fe08e8597000609f4639802f02ea31dc0f6807f02a2320a03fc27d18e605d463b81ed0e3e04740118029001a101c20b841d00fe322c64880d5091e0bac1788c9318fe2f2c63d4151866231ec742815118691c7e38f8c4f19261d5e20b8c408e3f1c7c057807a8e3f1c7c6128c8a8e3f118c08180b304fa31cc36086e7029a01c40018413191a132c64785b318fe1c7c613817e8e3f1b2439a86c11cfa02bc2318003004600a400680d50e3e31ec17885a31926320c63e82a906d6047a38fc11d0b2e) (ReplayFast.packedGroup 6 0x1dc63981f318ea01b40148c7b006e047463f80d7017e003c6278003001a03dc63e80af187d03de8288231204d02be11c828a80ff01b40148c7b006e001406b800f189e018403f8e88806f001405f8003001a2dc40438089010a31f46448c7504920d448289025073614145cd83b1072d00a6036807718e6001406b80bf001e313c001800d005231e411b80250d821b1c38e870b1902047c63f828b18fa00dc1d183b518ee07b45c58e8d036202140574037801e313c006802918f208dc00280d7017e01b401286c11cfa09dc38e811f18fe0a2c63e827900ee31cc07b90271f1a07cc63a4029800a035c08f8c7f00520e8c67680248053047c63f806d00ee31cc002800f189e03dc01481ed18ee0cec01286c11cfa050c01b8c868287001403b8c7303da31dc19d81fb191e07cc63a80c1017602e4001814304f632120a1c05d07a600d411a82790b2e3cd2012c00501ae0092014c0290009047e0368c81076603dc08ec07718e6001407d8c7703da00a606b800f0052313a07bc087010a2fa2036c00501ae003c627807718e6320c0fc806d220e31ea036c00f189e01b403fc03d18f2090400280bf1d0901b603b8c73190607e40078c4f00c2001406b8e8900ee31cc641814518f60cc442e400989ca139c584400580da321c03f800509062eb4647400580da321c002800918f601fc03b8c7303f2320c006806f206e31f416a8b6f01ee1b043648e7d0e6a1c4417c852d0b2e0a8463c8e59081103de0078c4f0802001203fc07f00da321c002800918f60b540078c4f16de03dc642803f0dda2f1c044853481ef01fc002800918f60b540078c4f16de018407b86d9192604742cb8bc6823b01b4643800918f6103c43f859d192103de0078c4f023e0012059c1ed18ed01fe0368c8700de00140048c7b05aa003c6278b6f001a118c03b811d190640dc63e8c251916324c2058c85007e01d420a86c1192239f42ce871080ef000c006815480db324c0078c4f000a002463d82d516de24d201bcb55192500a60308f3e801300149208009000a0b4464982ed18fa0bc464180d316de003c62780291dea021c5b7800f189e0184006871d0ed21dec3db85fd03fa07d4348837f191e31d42a0828f228a13cc00a9171191100a61688c9305da31f41788c83001e313c5b7847508e211dc6438c89191e102c6428f970d821b2439a8e4105fa31dc1d18fa303623d7c1418c74801301b4006800919163a4c64480370052321a01bc009191601b4006847b01aa21ec20a8c9080530024645806d001a10fc0148c8f08fa168c2f3402988da02240028b6f001e313c64982d900521ab43768597007a417c63c4029801e313c0fe8c8300523bd2004c009000a121490d4009800a01dc643807f0b2e324c16c80b316de003c6278bb3006e002401f803d0fc6321463c87770b1a090439a8f0d04d502ce0078c4f0d821dbc10d407f800a0bcc0078c4f20be31e401e8bb30d921cd460b8c9280ef16c40a1400598fe001464880b300ee31ec2d8915a80ef01fc645848f18fe02cc0378077001a32040a786d501ee118c241847f18f2323c6448c93046e022487382e31cd2059474b414f990201fc645848f18fe02cc0378077000a32440078c4f00c2003463e808705b61c447578e6902a2053c06a846309061b746478165975e436c639414f8122053c440415198fa021c247800f189e01841758c9319062dcc5c2414f8b5617aa07bc07f191631fc059806f000a324400686d5229611fc125407f80fe31fa059c0051922180c0598c87001a322c0a78c7d011e3c0c07b8c7a829f321c03b800f189e322c0a78c8902ca05d463d82db02a21c9435a41758512053c002817519210596144814f1912321c64580051922059463d8175a28217aa0b2c077001e313c77e87710ee608ec16d86b51902324c5b980b505d63b7a0a8c467001e313c247806119020ecc6418b73066230b475790d4829f02cc00680911e0631ec6458c8701ef053c64940b3990e001464880b30d1a03dc3018c931916053c63d85d51b29053e171800f189e123c49a40f7800a01dc6488c93001e313c3018c8b091e4c3c2318061029e31ec07b8c7919020ef41d98c77190607bc4698e0b18f9053e0078c4f05c632041de83b318ee320c0f786b5191212040b240f79dde4192059cb7101ee02cc98740f7854201dc2318b7119261a3c15d82c318fa31e411c872681673db4640407f800a30da03bcc93009e31ec2d28c87000a324420a840f12f23212027c59722b500160028597029e3134002c00510fa0014037806d0b8616ea002cc9310f6003c627800d009e31ec00286d501aa31f403f8e9d0e21013e03b8c9310f6003c627800d1e06101c643804f191611e464483cf20561de43658e5d1eee31e2027c48f0166013a03bc077029d02ce0078c4f007a118c001800d1f4201d464486c109021dbc6478c0b080501de649887b001e003400286d501aa31f403f87111cfa1b04012400585c621ec0078c4f001a034c231800505f6321c3fd848308fe322c6478c89178214c40fb81fd047631d46418c7d06a2412411b8c78800b003c62780770009013e72e8c78804b2efc007cc93001e3244012859b1b6d00960128c8702a2013c1438c7d22b6455c63f82c918f20a8c4e9404f804a321c23a800f17ca322c2118c850792)) (q (ReplayFast.packedGroup 6 0x12b47a2804902461fdc3da82b1019202ec03580690f1e155c2bb8c570d8639b40be8233036211540978105020e32540e28cf6856319dc431806b00d20ac40918041030605f426f821500961f5429088ed11b619b43fc876724fa0ea2476c67711091f56442878f91b649422bbc06f00d601a462a84d318cd0ac68bf88630cee1e3c31f84a500d601a4011894b030a060c3ea82150aee06c49338c691822333415888028f1f137c842894b20421e3c3a0909511d92ef629086a2976f21b46a088668cef177c33b804a975f2d046844bad853a0d625d5c05b25292e767f58ff291b7193c32888da973701a48954b95887e3702300c6010656186c31091b2971717642779010823b13b408e459186261ce475a87e104aa15642c84b73831a3f025b8c08d23312dbe041808919452d56283848107b117fe23582d90bfd029623580a496832d0426984cb1b412d066d184cd1b5d2c6e09e84be87cf12a402483e6963318e4251c4a3094200d21d2c3a51cc92c2602a826c958319f43408b06957f17b47e04abd8ae629be14a85e494630d7c14b82ca9407069c4bcc4a3024125960428ed8926b15c42b9813c922f0d741a94913930e17144c248f38cfa482a28bd2b113d5014602883f484ef062413b851705de23cc2b884450bd523ce0c482770a2e03d4101823302d20bbc062815d00d223cc2f285e70a0618d42b989168a2f03d41018233076e01a448985170c66208a28bc4430a2e11f43044913a0ea0352479c2ef1f9a0ec213bc1890a3609dc47991230a2123ce0c4827711e602442228507122618d431385730a3601a40c4868f02ba074448bc12100fa00d2489c18904ee1792479c51b2156145213bc51b04ee110c28a88e78c66178a0eec1dd03ce146c98648d78c020caa45cc9fb1163139c4f848ab810e020c65c48a78992132c68348a38bda17c4537488186ce261a43ec5652679202e09183d08ff7194c2938e2c85db0bb41d4474d86d61d343c347f38bda267211fc63b047d1f962ea85ae8a4b1a843da852110190b4e1b583191b8e3f5c83987ef0ff204143a787671b860d1c1d3808705a63cdc29291308ddf19441b583191da60cac39b87390e863a9c3b0928d068e0ea41d382d51c7a042c073814d1d361bba3f1c031004205023eac019004601a43ea47dd851225121f5d32707d51f5e20a8d428fab05040c147cf8d020dac77647c5a2063b2498c47ab8c9a1f123c3c36b068d1df6110923c8eef264c1108a8a8eaf04ac3ab4771a32e1bfa16ec2e105ba355a3b6c28726051da60d9923c8eaf088469b4733957e2c62393c607085e1822392c37d0d311c7e1be87d88e3b471432e8ade8e372cec5a5413d826e04f401a47178bda48c233cc1eb0cf11c5632a92288bf319f42fc45af8b5e42c2389c4ed078d09de03482768e23119c7ab470b8ad625920efc30703bd188e26486228aab06cc2aa46dd8d222d0235ac08311cd06be10381ae8d6303cc7d240a581ce0292356c67d23fd094e19082528d4f18fc3f2419b86c2066a30ac6410c29187631d8fc48c0318fc8f745f98c821f5a2d9c641255d16c62f791648b5f43bc95a45ad8a3a478a2d5c363260d168e28d920c8b270d746d5458d81de3e922c3c63b0c822aa22c2c0ef2241051628581448a8b0164722454183e6244a29ac2a5122d037606e91188a63082481b427ba17e09ec858452d87c6139c560424d900a48cc3d3824d09ed0a0e14182ce893313bc8ae913a891f14ac2004465881616ea231c30b0bb63052229c52b1a5d113e75d911e888310f479a843a880b126c6304401844224921e3c13d07e212fa1c3c3e909750dfe0c69298868718ec8ca433ba5ba1f746e1432583e207bc30e430d8a6e1a7215bc0991b9a0ada17ec3610259046608c832485f7355c1a18d5a82f7156c0bd42f9892a112c22984f70f0e3d12178c63f1fc50bb671d833485d3194416dc63b1d7d0b361ae8b1a85931a0418c87e0858719043f486870f821d0464f8586857742347ef42a989ca447a153c4e1015d0a3e1b7869885173844006428399e209a213ec4670fe506b60d481ad0416143a13dc2f11ec509e62ed8fc284ef03d485e42718b0201e43b683e684d711e4223424d8892113c758424b820e12620f0c1e300a60782124c7e70c2e161211dc36312b508d60298f0684372ad455e420d8be217b453641fd852e0d7c166419d8c8237620bdc3e3227d05d630b8dce82cb0d9c0f0415181221204825400b8016331465682a31981053e2958b38828b082c94b41438be23d1a08fc5f10132482208ec3ef097e18cc7fc407f86c201fa07bc8d31bb616ea059c33709961f62058c4e3015f12441f184aa80ff3fa48a1896d250d01de108854280db0a5c2f4403786c2428a014c67f0c7e4b4a012ce0f0619003e07380b0801b0d941e1400b8016360c1538d4a80170aac1528d48800b015c9854003800a31ec0018d811aa100166c58003800a000c6138003001e00a4002810118ee009464380bf189e003463d800b1925003600280bf17f6003c627802918fe001406b80bf001a3bac36086c90e3a1cd401b8c7d0d4e02bc64140378d921cd4360877b005231fc00280d7050e165c64982a91c820e8c64192cd0d2217e2014c003000a02fc0068464804b11d4649400380ee31cc03f80b3000a01fc01286c10e3a) (ReplayFast.packedGroup 6 0x152477641a18342365a232c4650c090ebe43d83ae8b7303f400c456d8ada16e21e0c16d02e60f020f3c05500b2079a63ecee30c391afe35f87149897139c625456987de13b42b44c7b8b863f0a63cc5c31ed12bd63408af4964b122c3024b1b89ca2c922b4c5c307da21ec2c786330ad22c6a63bc5c325a131d62b4813c98e70304068823298d302a42b3843c98cf0dbc8ef4c3589da401c61a9014844f0fa41134115a00e06ec28c81151f121ecc0c24a3f89ce287a483ca3b0b8a28fa114c22906ca146c0cc890684a309442f349079ed6241a62cc52b144d315605e929298a7122c24680d4989f4a944084c4d85e6181a625c4e51439312643686049883082c28a4b09858e2c241654c3f861239da4a4c949097930ee32585271c1130e610880d4986f1a0480f42b78be20ada61ac3e9027930c62728a268fff19f43ff4c2ba2ea289a613c843136930961af925298470c447524bdf87122f7a60fc49321023ada60ac5ed0d0d0d1e1be8dc91d4e1f642908c15068d306e2938e94982f148460ac18903753046293892498170b2c6f78b0897ff18f483d404b80961a7a020c69f0d4618c4316804106a92fee40e86a31bd23ef2227c4e5089d0bc686184fc80970bc40254bf9817e377a5fbcbf717f211342248cc697f3364422a8cc897ef332c6cd84511b25007e00f829e97eb148c7194be98b862ba25b8c0f1014d006600c8b709633006458c4b1b80322c6a49ac0191269151600c8544827b006409e45938032164a1f5c01907d514c600c853082a300640a8456d803215b2145c01905152f9600c8e92800b00640024819803220625f0c0191fb52c4e00c8b1292170064485482b803220aa5efc01925150bfe00c82fe97970064997419b8032066a116c01904592ef600c92e8976f0064985438980320e22113c019044d2e7600c92848b5b00642d64b9b803242f236ac0190da925be00c904c92a3006481b48db8032411245ac019209d221600c8f0490ef00647d3487180323e72436c0191eb5219e00c8f1a90c7006470840d58032035201ac0190069217e00c8dc4909b0a5c426485b9f960a5c31a862d0bce37fc0a2869c90ab1124704484d80961a7241ac06b1f95113e291844e904b0f8c353482189c241a238bc6a30d3a18bc3168511204e1792350d0690c26495233bc3e30562184430987c3227d128e38b918c85e30bbc12882f111ed116e07881e28097179c02585e4878b15ac7c9896f1bb6111c01992368773121422d43b58032181430390751a1e178c7ad862d0d3d0ebe2e185ae85e318bc5aa869c859b0d7c5ce417d8d0638c43b3861c828300642518821006903260358638817738c4406806f86d22ef2035c0191e3d01a614e85e4809715c441a4041828a178a011c67f1ba9006605d8019067a19dc00cc023017601ac03480190b862214436864f09ca19a43f7878900de08bc064817d0766010434f804a8193048c09d902110cd01be44280190b8621b4272864f0cd21fbc39c806f0246215484a885a80df221400c85c310da139432786690fde1e245f0912d176d009e24882f08033221400c8023017601ac0348027030a010402583b70d3d009e0138019004602ec037806b00d20ef41dc843902fe4b5c32384b90d1d009e00c88b50599006600c806f00d210dc27683df11b62f7c3f7878910ce2f2c436401989be008c05d806b00d2121406480190096010446d80271c1225440be40c9817608bc24284df00d601a4025804111b619b43f78739004e05f493f81231099009e05d802307661a842908e08804702ec0138485076a221442a80c909be008c0b9885b17c2012c3288867008221b433687ef1c121ce43a785210a4623fc350927b10e220941b483af10be146c5ad81891f91008e05d802306ca0f12011c85509da218c433401980460064276814081930324166c06f00d2216c43384390ca2139c1ef866d0fde1e245f440c98096010446d82cd0192215442d886d02460c44272909c859b012c05d8b9b059a2154436812310be139402f43b5804e10ac2e180bb00d601a41da822f02fe221442a812310b6236c88943b5910a0ed4433885510c744b48bf43b58b86009c2428421202a21c41da886c909b215475b885e804f215442d888500de01a4013843b0bb62f943288bdf0fde1ce443b9219109a4b64323851d1bf202ea013c8850ca22f7c3f784df09da2fd40378069004e0064433887707ea218c21b4bf589da22143288bdf0fde1e24037806910ce2fd42ed843697eb137c1ef8be99e8a21b25f2c65117be1fbc39c882511fe42540918be110cd2f8e2f6894a97c313b403580690306012c02080c897bf01bc034866b0cda170c85b4bd784aa0aea4a8c521076e1a821dac4e512a103361d7868e819302ec06680c900d601a40bf9007076a43ca5e9c4891cf12f3624886a69797499c7a24bc78a3240025e0c4f3088d2efe6da8d750b3e369a5a0c367058d252e33f87e691db2d0468548c389ca113a45ac06f00d213b485a48638b861c5a3eac6170b111e3e05580748aef39c42a0452d892219f483442b18bda14b205dc0bb067e010471c412f8bda316205dc12f10ce032405d806b00d213b45cd8185027608ca097c6770562230c09782b1116904be273806b00d2447c24887ef0f1212b409190fd0922139c88f87ef0f12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bdc46183fc8c2326645e3899a87730ed4302843f0771087631d867d0d5a0dd46ec8217043a34e440382d908ee4242124c63b04921844307907a8c9717b446b45ab8cfa1f9a2d1c2ef0bc9154e12d8b7a89f317c44c5423f847e183c30d8e4c88a719f463f444b8c7a318a1a2c65508a50436031810c828336440a043038c5e4b92158d175153d08a611482b105b7170c025c3b50c0e0c1c181830b0c0a2f941c8869f0d4618c431288670a72380402542b184520ac476a8fbd090a323c3358d0f0fee207435187b5042a14842a942b1856208a413c8d81068a1b8c16d43a1851216c21a2c22904f2360437189db17c2276216dcae913962f844e442b184f208a46c086e3140e2f844fb423ba0ea1f92114c22918ee0ac41148363068a08ec851867684770ac41a282db04520c1c0ef911105120e8411d85ed16e628321d0c989240a28921a2c2b105b608a413c830703be16ac888828901262c0c1a289c1214a2cc4273866f001a1fbc1b4874f1e910d169028b3104762d240c68fbb0ea21d4c3f887030f4e19bc33581bd0c26152427c42b1868a08a45a68c4b07420d1411482db03be0a2475c87ef0e9e192c117881d06d23d2415843a1874208a40ef828905b60d1475c87ef0e9e09e4117881d06d23d2450343a1868a08a413c85a3045e20741b491d9223506ae14b8d031ada33c400e8bc71f9618d40d58ff2868b0d0c2f68c4b1d721fdc3da87ef0f421d3c39c834304f20b6c11485ab03be0a2414983a123ca360c3f98bc719960d144d08aff15ee139422547f3994648144d083450fe5328e577834515910e860518f610742207216dc2db13d5312e1148307222125a64b6854285b708a463b82da925f487c61d42db994609e44f2417582ea333416d422984f2350c4b4822913fa24bc51687410ff20aa2114c2290b8611964a280f71902234c23242298452362c2f68c4b22f9362e33e85f1185508a6325867d0b86251430280f711a6181c2329189045240546c592bd24a9361e75c87ef0cfa407a33bc6771449162e84b858a8fbb1f7415a4d4384f225a448389d30dc619f46a185c513ce49644fc4d438cfa30aa4e9c9d10b8a274a4b4c2791a86275c51d8ae913d5112e61d9009089606cc7f3492f93ae28ec90c89ea801b08bc00645a3833e168c67585210c56446c1b489688453146c497822919d6218c3138d869b230234048851296e32dc4773860c9b1717b453185f1148a48144c5470d8c661c3426041e58a3a007409f81e496e728d45b989889a7318ec69c4d878886178a65cc36719712ef614e8bbc86970c641a54d83860e16ac35886089b030e341ae80409af31a045064d7586d23d226b6cd0300ae07f26a8c20b01a9352e2f889c68307061c0c1820102a92f7e307916285330a645ef4d498be229326a1c64b0cfa0b6c371c5ed0be2274207bc94501ee3e4a045c09d2381002e047887b0116002c3714cf798a61822426c29719ee21320d5cb890355170657984e115f509ee2b5866304f63e4c6ed85c085630ac45004d41871e42c269bc289087e3d3a647c64f191d34ce34f86a30c5a49b2697c2891a7504be1f1812e8e9b08843a64bfb97f6343e1c783911a17314c7de4ccb8fe6332c55b4d09989628ac2708a229a0f26c427089b888834b542204d018c7a3c8a676cced0d3d3326573822113412b9633f868115c9012e1da804b199233de31685e499eb0fc45e34cf38bca179c2b8844699e3340c02981fc99db3d8c34e4cc78bda331a666c611129d332e56a88e1159933263038605262200cc135404b80961a72663c5f114e12d2e33e867f16950e7e04c915e86a70d4c1cf835304120d62571d2f323552b4e0cf851b0942111428a4ab581a6476a253c59d0b3635b21eec62f0c5a0f72182c7e9060a41a43e084a684372b4c10d837d156a2b8a34ac67d0d29298e2f68a62998b34041634a638be2298a4a7c63d1be524ee2918b48925b24b449d84e1129d33061358ddb08652cee3408b028e372cec38d852316890e8605e83a082670414099930883bb07741e1459f998216742cf8d989983357c2cd8d6a99170edc6454003807600e40014cb98a363ff23b4d3190ed23ada651c5ed0685325634087e698db22c46d642498cd61fbc3f887bd04912f8634082e897a70f845e9414986e6052419b470d827e04e45f042618e1a09820d0c323034119de27386768e3b193c38e453581b214d20bac60f02e909f6070827c986b41f461a4b6f810a2dba059c6550165125e3208c6c821b043424b42498c7a092238cc0650e3120ee33e883a84e301848174253807a09c20c7c1f5031d00ae015825282eb1a0c0ba4c2f81ce30ba649c641244926ae340908e9217427c48548db89ce26aa06ec08301b90e4e1ca839311b5324684490091d9e41ba114c0bd04510dfe24a853306fd322e0c28c8b1af5323e32889f29523139c5484c8d8c9e19445664c8b830e043c0c2486d90da1a72644c85f070f13b425e84ed070e04f2643c4e715292b66328864d15b1321675a9217156d2c6e2738b1a9573221415c8b88926f2ae449b414f8a4e053a504ca070b8a2822641ca150b8a285a54bc4e7152d280e1918a02851702fc05e80c104620e841454bdf86ba2f7a640c4ed2029235e188812b07c6235a634cee718d112c609584b098ff1d2c6e4916f06ea) (ReplayFast.packedGroup 6 0x102036cff30c6a01b230ac817051d01a63f787a100d10b5607182d511dd163e1a790308b131b9c3b784d308e635c4894457ba3b224ea2bac8a711d915be4f692f08aa7405c8754507a1b2111a27ccd5f08e6359a260c3ef0e1a163a24bc67f17e90fb63f18f2a823b176c99e811d07da31d2229c5070a790fce82385e487a318f491543b98256288a1c8c36702590a2e31e828a871319f46bc43738a3a04fc5d584c0868f04fc67a412f8c7a04ba182c67d15e90ac633e9324852b313c38a428b860a185c30c87c30b1109868bc8a98846f0f8c59a4227852a0502111d27518c20fc43198a6f10bd079604f81e4843b089c4154183867e060a0a0c51b214e0502106c033235d0776016857503ba0036114818b20f20c1c006838f072233da0eec575005a0d94106801b060e08a4006821d22b20d9400d83071f7a2af4245826d16120e2404f80591736077210ec28b052e4b6a106c575031709a4114417d9b4a16946b94179928a234c38541258ab6324a054c29706a501a64ac83f2805b15d4016405f8ca2308c00b402d80d2017c05480170bda095430a856f10f6170c4a285af048600b458d8c3501ed00b67c9861509be15bc2e1863b0cfa23cc3f486870f821d04194832f0c3e048c2c483df1162401c0168cc08153005c12a85ed1d6618542b785c30152049490b87390ec2181c1798221075902a627289b680df45d4567405f80d217b400b82551d66087402f406980be17b42a9805f002e170c968826880bf17b400b825502e9005e00b8279031602a4034805f0cfa19fc4dd8b49044213940be806f1185017e02f917480d305e40548279002e062c02f91750cfa1a041068ff10446146483e849b046e098415884df0dde401c4a4893500d23222158c5c3233a447c09187ef178e1e041ef83b884c319f400b827900be09840d5822109ca29c44618fc7182e493211bc279002e017c0c58179015245d433e820d1fe2088c405823e844728fc24b8b310c3a371c3b387f70f6a02ea106c279002e017c0c580a902f245d4874899d046e440434089a110b625ca0bcc0a904f208a400b818b00be0ac41b987770cfa19fc4618ab104462a9a054c279002e062c02f89b5159a2a7c9028221163e08342e180a9166e19fc6268888815309e400b89b500be146424d8dbb0d022bdc0d58a69013249a40919007178e02a45bb817916fd083613c8017136a2b349028b1f00be0ba411f867f02460f4459b418b845209e400b805f134e2c44545917509ca481433f919d161a202c58a412989ca475a02fc05f045217c400b827908a604a40d584f9148a29a40c58221089e230c10682238a42146438b4129845209e400b8c8d04460d1c2bd866d0dde192c33b82a9025119de1548acc8c970aa454f457b8fde1fdc3fc87390e9e1ed43b386770af61ab484a864b06d646ec3c3457b8ff21d9c3fb87b50d050d1e6468b97068e19b426f857b0d720c4437781290e321cdc3af90952172048c0d9900723b21f1238ccdc90e8602ca377c4e515ed1ae64218a9e8af7210c5664347972e1fb43fc857b1b921d9c71690b923b20d1c6644223991a43a44ce89b513420aa48eb8d3b06d61fb43fc82230e861d9c96e8731074d192e3258af68d5b1ccc7184683953e192c5584677959a2b6c325c4e5017518463f787f90e721d3c3b387688b4f0fc4261457b8ff21d9c3f7874f0e7229e43b48ab688a708a413c801700be32342f88453147e0dcc33687ef0fda1fdc3fc8dc90f6a1d9c2bd9203092e2c7c92d80bb166115ee51f8c8d0d0618ec4ce89b5135e496c188849113821f8442d8559134234bc2f24453802e09e427c8a63148a3fc4534405f845209e400b85f1134e2c4452d845303562b9c54584e50552017c3f781230f4223841e88b1488a708a413c8017134e2c3442892031515098633e8b3a846f18ec4ce89c108a645f20c5ccc7149a0884917840123aa048c29384df200e0832094c6ef02520884188865106d61d3483682ed0e76062c984823704c21ba224bd20515910dce54a8a790eee321c32892511fae475429083690d462ac21a1c63b0ec21d8c5ef87d0864f3efc725911084f713cc6ed4017845217b400b887b0b8a0c9c13c855306e6170c31d827b0fca181c4fc82f3240a125c69a8a2113a606ac504427b845217b400b887b0b8a0c9c13c855306e6170c13d864b06862894483894501ee125c28c849b13ae0a541c34327930a1f94193455390f6170c6418a110b5e45d433e8a1a86e708a410e89dc868718ec11086ac864f262433e917512fd09ee4fe867d22ea27ca10ec87b0b862764429897510ae279c10e85af13d5005e2a985ed0b4e15bc12c825f0686092411f83df07c60f842bd8123064e184400b865105d219ac33f86810fda1d0c4458372802f048c12f8ae9045227f44f889c9178e06ac13d801713f118464be8977178e0ba433f89808b4f08a42a989ef045225ec2f68ae905d2192c4e68681141e06ac4ff45538bda09241ef83e313b2277c174867f1902278a24bd2b709be0a8492c8c690aa50dce328866b0ff21d9c3f787390dfa33ec7618fb51c621acc357837306e21cd474181950d723eca092c4e5159d005e09182590c9a47c424b87ef0fea1fe433f86810dfa1f243b38611044204947da8e310e321eac2d3806708ea1acc00b875b0ef2)) (q (ReplayFast.packedGroup 6 0x3546a08232822b15342a38d311c06359a051c4b71aba01146b1803902763d8410b4045814635740228d61007204ec7b0809b88a232c2022d33f08f2028c26f9015088e0f646ed8033006200841ed84bb1abe16b402284cd06da33f2022c1db1962357c6ae8045085e317c6b58f6708ea1b043b78f56808b35740ed8cb1008a137c23c80911ad210e436686c902d234c406d85491ace44cc2de820f1a3e356c67e81b51dba063c04d834105420a7c2f240a3896e12d42058d651abe108c2108d69014614fc23c86650d921c245c381bb034a0452384c20525e51b2643d8d5f007203541688d6b0b3e11d46384665899a132467e8d67041e3d52051c4210846317c2058d5f096e359425c84b51ac2028c6b383b50a7631047be40a3899215241d88d31014632c230cc79909d117fe2a08d1e8bfb13341d8cc6f1ecd0db60ab8d310a9237ec6b342a585420a941558d570c32351a112cc5f010a2fc41d883bb1ab6356416b8dca820322d430540f582c233f2077c46b1ad503b633c8d1e81af01c403d8c5e80871534698403981da359401c8cb101de040469840398172030401c80bf044a34c44b78d5901ea317c04180610a42010c6b180d717de113422b84551ac235741ea827f1a3e35ac23582d91ece1b043bd87b70bfa17ec0fa92a281eb03d4698822581da3594080c04301e315346b140ed8086358c0768cb101e203ee22a8d5c81e3109c01c80ed008602e406080bf01f6357c0788d3112de1822078ccb118be010c10a870d02021bdc38482f31ece1b0404180431ac6119c03380d717de37f4279844d08ae35842858d1f036a07ac11281930f6e0db45d140ed81da03c462f8d591e5a010c6b1803901f603bc69886651aba03c46ac80c10d821b243bd8735084a35a47208d5b00ee1a446b5859f0bfd19960768c5f1abe035c01f80750d8a010c6b180ef1a6203c46ac846700ce11246b081451a3e02140f585c7801e35aa07dc0431ac610346ae84191ad203ec65880ed01e2317c6ac8f970d9211243e68d611192165c2e385c90b0200b46a3809d0cc903ee2068d5d0086017622a8d62807302f405f80c10086358c6b3854b1a6221dc65880f518be00e407d8d591ad60b644248d6308aa35746ac82a105560a946a38d5700ba463c8a4470d8d8a3d9a385c4f321c10bde2268d60842f115465840fd88923582021cd6b01f2317c0798cb10072035c03a80431abe11d417b8d6701fe356416c80f918be01840798cb1010603f469880d70d82085c3db81eb1a3d010e02184131ac90bde07e8d3103e203cc65880f918be11dc07f8d590e16357403090df0d8a3e5a02cc4511ac1010e07f8d5905b203e462f806101e632c401c808301fa34c406b880f0d82010c6b3847703e21eda021c0d701fe03e40798cb101fa34c43858d5d18be00e440780430d861b3c36280611ab2085c68f81b503d6114429a809b0496437c6b08d57054233a423a80591abe17843eb9148842f1b0c36786c10e16357407f8d5905b203e462f806101e632c404180fd1a62035c10b8c2f0f6e356c0f68cfd08a2358428584db035e06c429a83511aad085e23a84711abe435c6b040438d921cd436186cf0d8a356416c8c5f00c2351c8928043055633a422881b1036a0bdc6b08d1f042e044486f913308ee359a385c0ff1ab20b6407c8c5f00c203cc6588039010603f469880d70816357c23a841f101e1b043db81ed19fa03e407e80bd1f1d09061208eb48ddf067c166422786ce0b3c163809f044d1ae612a8c7a8d5b4cc439b8e231d4e3eb469b8fba85ab4c0c2b282d48d07190434086870eaa26ac12a819d1e920bcc1448b408c0318fc300429185220b2a260c5db09810df632b837d1835199630c89448b2719f492245758c8241da2a2c575175d08ae29591dd0e2900565e08190800f11d42d2822b21ca00540038c5b07fd140e0438f6487d713cc29d42d58c32481a15fc02d1235099e7e78fd2848f08444a8420d841a111a122c657066a4b9c3ec4147828e0a3a120c2550451077e12a827883470d7414b830703be2c241238fca83071d9c3a087550ed1046e2ed81128007000c03a411991b6341a089c605004b024423c85651f863da487083d500ba068c089841f1c36123499e84230816099c30f864502323d540878159019e00d41f58545174209141208503176a4c14012856f057d04668148f691f8601742b286450236164c08c86651631046e08d8b9d0231046e32286390236060a08cc2450231044e7b481a31f8611e4870811305aa20645018677a606412430342d58cca3f0a089c05d07aa15940488645022600d412185e4834715947b48fc304ce187c16a81a30ccb090c98141a3881616ec20f847921c2024440c81a30d9a314c0a98213265619940b5867a8347068c325c6cd18a50b5672e85cd0ed90afe6c68c651b1236146ad8d8f08e60b5203dc0e100f5099e7b48d451ed23f0c02e85650c8a1a3c2f282bf237a099a30fc6a30902176c7b486050c0e438429c890a8c3b019c044846d0db103de2ea840501ed15ee2bd91d9167d186613482430bb64a747b4426fa0ea0ed4303860501fe11e413786190bca18b4436869e8c330b9c36a85390e2e1a8c28d8395208e005a137c3b50c0a11e430380ff04d633cc0198021225e0b9c36a829f04de0e5400b804186c2) (ReplayFast.packedGroup 6 0x31bc03a40039ac603ec0ad8d651ac6037c0128093089a358404883d50a9a34c40b68d4504fe2d5447d8d1f097a13cc0288c5f00b2000a028c3d504ee046c028416d9ac608cc6b2415b9ac603ec2138d63004a33a462f84551aba3d9c360844d0de63584048840d1abe056c6b3814511f6347c279855500b234c20adc54b0b1203d46984059804a33a40db81070d821b0c37986cf0322009467481b7007207dc0fa8d671ab612045cd88b500b1035e06b842d18bd035e6af80d70d821dbc20f8d5d085635a45bc8d6a8087009467481b3020e35940ad8f390086317a007c03917ca11e40128ce90dee3b3c0078d590daa0bac17d400f804a33a408381eb0dee06442798d6b001e05a66ed8d5e801f07ac042806708ea003a0adc02519d215346b180e10496357429f84f30cf1055e279853e8277085401284df030104d620b8d5e821f039c78540fd8c464a6c79c40a581fa358a051c4491ac5026e01f880e80f7108c6b140798846317a02dc41f1ac901666ab85351ab1014e0f986e70de61edc73f903d05a20dec1a083971ab5010e2118d5c804b01640d8804300b632c4012842f0c06317c6ac82a51005009602c80251a62074c0e8804597e21a3a012cd690086014c02d8cb100b200946ae8045024601e46af83c900f635940b88c5f1ece1b043b7902b1ad501ee26f867b008a342203cccb103622fcc20984171bb6359433d8c5f09e63d9c2a486c11ace1bcc86b8d1f08b207ac0c98191063e389c038ca9104c1016e02c80790085016601c8f610086016462f81711aca0114217867b1a1101666588083008600946ae807100c23d9c06c86c10d8a1dbc02c842b082a35946af86031ab235ac16c84750db23d5c0f484cd19fa055c8d54059804a357402d8059004a3fec8ac405b804a3574022915500b335a46588d470b02005c2e5405380b232c4022805300b6010c02c8cb100f3076c5f881d880b7043c5ba4059804a01646ae40539ac2010c01c8cfd00a610ac20a842f1aca357c62f84cd00b60ec410b40539ac200946ae807b1aca01e4029809a80f7010c2098d5f004a35740b88c5f007e35a403986c10ede167c47540799ad221ec67e80250086011426f8079099613346b38d5f08fa105c03d818510e23e8c3918d4107d901ee26f8d61004a35742288cb1039e061203cccfd1ac200946ae804300f2105c6af85a10eea37d42a08d1f00f6071c04d407b804a35742288f27196101e667e8d61004a35740228c5f007e016c03986c10dce1504051407380f2317a02dc0251aba00fc2288cb1039e071c6988d1f0aee203a012c043008a016c20f8423081610846b28c5f1abe01cc67e84cd004a35841d885a119621dd43588df5038e17fa012cd5f1aca33f42668d6907aa11e41fa80250d92080c0c240738086055c6988423083e35942a48ae31acd010e6b1804302ae33f407780a51ace010c102807b1aba016c0398d65007204ec2668d5f07a6103c2418f531ad21c8c331887b01aa350409a856c8277010c03d8d5d00b601140ad8d5f027607cc68f81c32309056e0528d67040a01ec6ae805b1ac600e41e9840f0822120c6b48c5f10f6039406a82d120ae347c08881c31f02460c14c8034827701cc6b28d630002004c360813b1766317a09dc169008701cc6b280431ac5004e3b786e707fa004c0a640a5814a358a08ac5491a6101ee6b1807b1ace029603980a18a8e359203dc07b1a6205a401c804500e60f7c03d8d311aca358c21a813b090604546f0892d0fc6063c7a9407b9ac601cc2a68d6480e7358c01c816d02e2056c6988c5f19fa018403d8d5f081a10646ae8d6918ae1b142a58d670142347c04280731ab211546588053014a35aa050c14501f901ce62b86c110f6357c0f6806101d2021403980ef0f6d01ce62b86c10dce39fc01f803905a201cc6ad854b1ace120c61c407380720dc416e8073036206d465882bd014101ee0b68d3102b633f40f6817118be01846b180e917de119c13e84d309a2359c17b805b06da347c04283d90dee171c6ac807b196206d422b890f089a008a03dc17118be05b4698815b19fa07b46b180e904fa134c6b382f700b610941b68d1f010a042c6b483df09a213541fb84f109be01145f78bf300f61b043b786e71cfe3d646a3803d04e235841ea8fc321a509c61e788eb04e2166418d86a70d6e211451143d99e62317a1b6cc5f00c205146b08f3108ce18746b5850305b211346ab8d5920a632c217bc15b19fa05b46988d6302e2317c23383f701d200e45f78bf31aba10dc01f8c57079236f42e186c10d861b14373845519620bdc68f81c71ec10bde13e84d109aa07b403080e9010a042c73f86a9063615843f087df0e8a2e1419a42179ec232c209dc1cf042d04562248d6109021c8c97985428147461468f4045814604ec80a8d65008a358c17b81151abd0bde09d80a31aca01146b183f705ee10d209dc13b014635940228d63007212d41f48429081e317c6af836d196231847b0436d86da133467e815700850db67b386c10dce0ec46b0854d0a8e34c46b3815704fe17fc67e413b814635940228d63027610ec17bc169008504ee09d80a3008a0bdc21e90151e4e376c5fb42f7827635a405180451ac600e47d2841119620db446482f686db21ec6b28039080e063c119c5471acd063e57182050e46))) (q (q (ReplayFast.packedGroup 6 0x946748039082611ec20a8d651ad218dc43d8cfd01aa000c6b082070ffa03b203dc0ad00f6317c0128ce900b2357402480031ac2004423780750d821dbc7ab8d5f082605c203dc011085a05c202dcdf50d8e02b402c8ee11ab9016602d80218a9200460018d61002211c46b540119ad601646ad82e503de000c6b08089004a33a40088c5f00c200ec7454011802235740108d650a9a01ea008c0591ab60b940f780031ac2022404d8c5f0022019c6af8449082e358a008c0031ac202240108d6500b2356c0f782e50136317c00880e901b6039c6b18cb11ab210bc6b480a10ed61dbc5bc81348143000c6b083cb004a33a41f385811eb2351a008c0031ac202240f782e50136317c0128ce90db21b5c7d486e50ee61c1c2288cb1009a3c9c2b381b10542043c79c8d590022414c05a8d56813701840708e61013501760838d1e80b3359c1088039008a11f44a880030bcd011601080f11ac9010e7208c2f0e5d008601080031ac200146af83cf08da0094674841f084e10946b18c5f1ad203a401d80750d821dbc2cf83fe8043000c6b080051abe11b46ae800f085a10ac62f8d6901c2167c6de400f9aba000c0524005800635842068d5d0826028a001c00f000a32c40018413000a32c40108d310006035c0074005804234c40218d63000a1204022400580b20084698800f004a33a40028d5f1bb6435c279841b1a3e19e462f4005800a317c2b382a11e4e06c402680431ac6119c0338059004234c4074802519d2051468f8165010a041c0f5851b0a7a08446ad8e7b1aae414c6b58d5905ca0e92002c0431ac6119c0028d5d0792019c02c8521004234c4074802519d2012421f8bef17e6315c6de86c10ede1bcc3888659028a347c042810703d606cc40481911d9e1a9492e84950626158470b4059804234c40218d63008b152c6b34043804234c4007841301ad00860128ce9000a3574024800f0042104c6af842d085635a46b58b7918b6317a010c0051aba024401c8d630042317c03080e518ae1b040218d5f08fe011406a81510032080c6b38d1f1ab611a44b282e51ad50116048800f1ac600840218d5f08fe10640b08cfd000a357462f8c570d8a033c6b18c5f01ca018401c81011ab607e430580ef0daa30b46ab4043801e03d4233800f008600146ae802118be315c36086e70d8a039403080392252359c0a281511a3e0b4404281f30db1010e0128ce9020a03d2010c177001d005689484d30de21de47ab4005800a32c4001841f001d00161ea800f00ae001427683f4800b003c212805700723a047bf9327000a0054870851b004100560078425083e358c00a840d1abe317c07283d90fa6119c6b4805700723a042408d67214e35ac2cf85bb029e17da010c0391efe015c0228e80802b109c007c02100ba003c2088d5c801f010c0d8805d07ae11fc02c8d1f001e359c0fb802519d2041c6b28f390dc21bcc00a4043808632c4010804d00723a0202ec0431962008402680391d02003c6b38d651abe00840128ce900b2347c08381b101fa357421180fa8043003c6b380431962359421f8bf118be037c02e80e301c2358c6ac8d3102b63d646af81d50992009467486b1002e357425486190c45003e240802519d2016468f8107008632c46b280390142357400780a71d46159c0d8802118be3ce412584470dc202ac2798f4c801f009467480a11aba012424080591a3e041c0428043196200e4150800f0042013402a844718be351c27980610cf234c40a882d10526355c11c828d0e421b143558c5700ea0f246b1815b1abd003e0508d5d008632c401c8e810362003c69881d70089003e0128ce91aca016468f81071e721b942a68d63001e083c09d404586ce0112050c043196200e45f88f7f1a8a375c7d24059808632c401c80a11ace01640d88f8b2265016602c8d631aca02846b384810a1643846ae802519d2036467e81051e721b843b785bf02d103660508d67008632c426d92ff008632c402680a11ace142c0d78117012220d42b340a180b202846b1405d98be039406f4059808632c421f803917e201646b380d90a0a01740d88f2718be037c07180e11ab234c41dd918280bb00e40218cb100b2359c6b2805d03fe045202ec0d90a0a00948038039008632c46b28ce900ba3a0477386b11e5e00746ae8017035212a44d8835f1e79017601c8043196201646b3805d1ac9036601c8043196201646b38d65047a01760e2811480b3142c105827f006200842b8839b1f963a8a021c0591a6205c46b38043028a347a021c0591a6205c46b3802519d206e40018d650276083c00786e5008501666b28091004a33a402e8c5f01b23d9c0b68d1f036e092c02c800302ae35720b6c05d087e05b46b3850b1bd2000a02ec185082e0614208805d1ab906160c28d5d0846000a0c2cd6502ba33f422a8d5f004a33a410a8bef17e6061422c8e32830b18dc6fb862282e315246b2416d98be036406f415b9aca00946748ddb200e102c20a84171aba35a47b48c5f0952038c6ac8f591a8e160450f40df9aca358406f80fb8a8e358a076c02519d2080410380ed1a61037e2908d65004a33a462f803b00ea1b043b786e70ef618dc67e80df081610846af84f91ad213242cf840281bf11e46b280251aba188c6af8187012200e478c82d11ad611dc2da85fa80a3) (ReplayFast.packedGroup 6 0x2b433e868115fa16bc57c407f805a000c03f809f015e273c33f8005070a2ce2057c3e30bda02b627386a0813f193c05884e31fc901fe2f6802d03ba000c03f917516420e1452f407f8cfa19fc03f8005070a2ca203fc26f14cd01be01680030bda09240ba834307c6095404f867f0c1e186c33587ed0fee1d0c3da807f015e08fc091806f1492225c44c92bd14be298405690f5042a31f44618557075a0dc429484891cc502be5218005152501fe2f6824907c601fa04fc2e918d901fe3408a0080df0d840fe832720fe027c191883480db062421f806c80830d9c28d822703ce0502001c02d00de0104001807f015e03243f78c37006e2c12047c34715a6067c0478b9d06b103261548b42815f03dc020407fa44e01bc02080030bde18ec46691f10fde1fc461b8a8500fe252c555406f805a361c2e280af008203dc33e85ef24b201ba057cd870b8a19f402085ef01ee45d4550407f86c2126c569819f00fe0dcc5ce407181e22f1a020c0030bde010458d92bf0006010458d8aa515360aa43f78789015d01062f78667008201c48be40418cfa17bc92c88b122f9000e15081dd030e077415080030b8609ba001c0030cde1fbc61b802d0bde36b433f860f008229fc1b084a321462a4a020c5ef000636b4307824907be19bc3f78c37005a077402088af14fa2b4c34d84a3150e191c24d8bc7068e04e45ce80c880830774001866f005a1fbc61b851b0ff21d9c3fb87b50e2e14842a784850c120bcc1d389db06d20102001c18509ca263c2f78a91000649d20c3cbe904dd06160d8802c82ef3ed44164171957a09b20b6cc0b058d05a650c8221130d059650c8987148219f4900401d952e265400e8a8c817f02f405f80b9061633da0adcb8f0d1d05468e2871d1689053e64c84cd19b105262ee90108277120c7a985d7100104d62c5921882630cf4916411786c60efc15c8916822b270c0958b32821f1d0464f410396b606cc75b41018bb202a207ec6511c261fc490b86b90cd503ee320819d13561a1c17982550eaa4c7c16340f593de08844bb40f186c214740cf82cd1e4103be1b381e481db17c490840df8412163a06dc48717a503663408590811f023c5de40d78cfe0dfa05ac67d0d7d02b632e814881570aac156926a815319dc7e140a78bb64b4202cc38500b102961af80a88117022c30340a38aca3fb4897844701a60fca050d3031fda0a246ba861e81370d7c180829081174c54907407b83be485a03ccb950bc501ce095860080d3483c302405d831a1ab202dd30f104501668fb85cc80af27644e4825b13ed014e28b8a3a80a324845ec404d92e608843694045963a08844e2403b833e146c7ec869b0c560c241868bb50726022c30440398caa14ac24884e10cfa18fc59680270562201434a8e9503de03a43cb846b05ca24f426c402587be31e2010c49300d1007611090cb0cde0da429287f6802b18f42f7802280274c3c73b86d4802319842e992c6801f198496340058a361bba001c3df049100060088d31000a3574000840b1ac6000c6b0844d196216341e98057001e317c0128ce90076039403a86c31cda06c42c28d1f020e04c42528014800b0094674800f18be00ec00286c300e500160128ce9000a3594254800f18be000c6b083cb000211246b184151ad2094c6a380111a6200e4736845119623cbc0d881c500ba3ce2002c0050001003e0008411001e105c000c0111a6200040ae8c5f003a004c0018d611abe00446988bf107620754658401d802600046af80111a62000c6b0802519d200746b1815d18be00ec0728050803b004c0088d310002000c6b08d5f004a33a401c815d18be05846b283b11962168435887751aba1e6c25484e91e5e005a009c0111a6200041008d5f004a004c0108d650992359c0228d631bd23df48038de1023200446988201004a33a401c81552052007468f81b71d0232c2022c0111a62004c0018d6108923574226858d196100860088d3102c20002009c0111a6200040b080131abe06c40088d310002080400190d102aa40a408180210a361452010cd650992359c62f802519d200ec0088d311bd2358c07280750d8639b42708130802b257c1fa4013802234c40ae8001804a33a467e8105000635846af846d002234c40008d63004235742288cb10026317c00a8d67040a01142668f7d1aca10ac1da404580923d5c3ba87791bea1b2c3c793088027009467481050006358423680111a620134793858502ee06c468f8d6503e6133479c80130dc1008667e80011ac6357c0108cb100f2000c6b0841f0bfa3592010ccfd0002358c0088d3117e207543584001804a33a408280031ac2357c1e78067002234c40448039089a11246588d5d00ae16347bf85850362075c68f81f3004203940758c5f1ab205dc15e82c51aca355c6a384cd000208e47a0402183e6357c0018d6100421bac30e8d6b05b20b7c6ac82bd1aad00860f9802519d204140018d611abe11b403380111a6202249849129099a359c6b2820502ee317c01d8075044a014c3604011808a00440f880031ac2009467480591aba012402d8021085a104c62f8d5f01c201d4362861c804300846b2405b802201ec02d8c5f082e10b46af84c91ac9016e03d80ad05a201646ae80031ac20044237805b0136357c6de84c91aca10ac2cf8d688137)) (q (ReplayFast.packedGroup 6 0x404c4564029815a248c00f8847010a3ed437d8e23005e00a44ae402f803e211c05689231f6a00bc4b386fb1d4e02bc48487010f061cb400f88470112020c04392b90aca227c2f882b5237203b2017c01f108e02b44918fb50df63a9c05789090e021e0c38186ff0112020c31e85ed100a117c33e86170c360f8c4b8893909361464462885b057e492a014cead1299007e44380ad253e00c4432802f10e6459c00f8085011200dc01480331142232c49f86410be2374a019c375010a02247f38e3f265900a604288f11126236429385f1005100be17e801f803e037c042808901060e6401780c9121a23441ba80328193037c00f802f0732190c042808901060324478836b1a5604b466940c981be007c0178399010a0224041836f006734ac0a78cd2805f021447a892711aa1f6c3aa88170e4a245200fc085003e1484017803311ea23543ed8ec90e3d00ce017801f0a42021404380331152032445240338062007c290802f006621840428087069246a4329865704aa096c43f856311d100ce042808701de2252017c0df1119007e043802f0066007c041814f197d00ce0178033128a21fa02dc8d506de2342019c597005e007c06f8083010e2324019805b12a6053c45584c909e232f202dc085010e14ac32988fd23022452019c02f003e037c2cb88c9029e020c04388ab0b4a32bc0198ec7196d00ce3498927121a0dac478402f803e00bc018818d08f24c4407f80330daa0664135402f8bc2007c018864326461814304829f005e00cc02d8e771c3a4b7c28681c9049e19c433981550301007e0ba8031010a020c2f08185194e06242f085df1de21b3400f418582ea00c40c2818d05ce483a0c6c5df0c0d06160ba85e1006202140418185194a062630493231dad06160ba85e100620214041854b0c124c8c76b8e1d193905d604280871a4e1ad43218085010e075468c854909e2349206fcd170cbe1a7c06f803102ea061404380851a52179404280870ad615cc43f88c91a4216949808d1c830b4a2432f86431c4a084422988f682eb037c0a28d1681bf190c06f812d1c4a00c40428089010e348c1778250829f190c096c1cb0399037e71280830112021c65d8b6f05de08241cb40318312345c0a7812d00622dbc0418089010e32ec06f817519a64bd42984175811200c4041812d19c20e4406f8189031a33720a7c39101be04b401881891a2e020c04480d316de473c6698089010633740c68ce08063062406f8391025a190c041803101a60344944847f073a06140a781af206214342f086390cc2064443f8287032605d20c2c12d0d6a062406f83671a2e061476682ca830b020c09680871986062468b8cbf01be0e440c68cb6829f062468b80df072204b40428083194e32ac0c68ca08063062468b80df072204b40418ddb088e00c40c781af261a06440c28193029e061c3d7854f090a177c3024193830a020c0c68cdb09a6326a0c8c08319aa334464b84d312a6149c4a1418f8312345c06f8391025a02140418ca7195606341cc8ca0831b1a4c0c2852312c106261c881890422389429d41898722037c09692971bda190c5b7839b2062142401786390a7a020c04480d3090615ac0c4887e81bf04b4041808901be021c14b8cba81bf0a5c1c8812d0d6a065c61280df031a4a2455a418d8c86141c518865f2595062666b82811965061648a895306de23f2096c391025a06145a68085010e06340c48901157e22ea0c4c085011219fc0c48fac831b021404388f9157e22ca0c4c7a70c7a49920c2c12d010a02240c6890312ae22fc8b58753169a1e9c7d68932825b04b401dc36700762132096c367169a04b40c4818f257206442f68185123906460c8863d0112020c0c9893107c6117c3c191688327021404480831fce149c3d287a70f06205422f83e3122245bc46c4191810a255c49985270051063e8b380850112258449f863f1f5a388c3a585ed257225aa0c4c367025a2d340428089031224344b0893f1f5a1ea43aa916b119506261b3812d22ce2d340c38189126218fc3a585ed12ae063698182c1201d062604280891fce1ea43aa818911ea45ac4564189810a02247f387a7102a1ea43aa8527010e3ffc8b788d0830f02140438ea7030e24644b08fff1201061e7538e23010a02240438fe709fa3f844864185810a23a4499838b12ad05d665a8ce50b4a3362078c787114903be44980c98cae0d22058cfad0f3e3f4a057d16b118902b69568886813f3fd48b5408f810a02247d68dc1125501fe28d8519107101be319849f0936127455e8fcb01de00d2004c1dd00de01fc004808f00064a043f780ad013e295a056c7a1005a07742f6809f015a2b84002806d161502b62ba8a8680ff00b428e808f00de077400180af06c201fc0568a591f6238bc22740ad805a0d84056406d9f6201b46e040af8bda00b4047806f03ba45d42028ae4811f07740378a1080ff0d84849808e80df01fc0378037005901fe037802d000601fc0578b4d14a102be03f806f005a000c0578a4b11be088a057c6810bda000c31d865107a21a1c91187450eaa0cea03fc5ed00fe1a048ba407f805a01bc001807f169a00b407b8a52815b424c111407f805a4aec862406f80de171443d85c30c7617b403f80ad013e0aa43f787d10d020c141d78af0815b287403f85ed07c6) (ReplayFast.packedGroup 6 0x1fbc328866b0b8601fc1d1801f04de2232019c01f00521fbc328866b0b8602042d7888c805f218401487ef003e01fc043802f0ca224a433582f30063170c303402f80521fbc00f802f011e19aa017c8a5010e02148d48255003e31ec00488e8805300c412a8029005e007c00b8005109a00ca017c74f00fe0214058803104aa01ec014806d0e9e1ce400f808122d623e446886511b8e425433584df024631ec017802d00de4b0a018c05b00521ce495c803080b71d3c39c807f010a016c041407b811202143d08fad00521e043a7807b019900a63948029015a027a014c02910d2095413c8089010a1e847d682550f021d3c00f863b002e01ec44e802f12ae17c41b0851b033e1f445a9868e813f1ce40644083815e22a2014c6fd003e027c041800301da00a437e809f003e020c00180ed04f2095439c872901de485c09640ed80fe3ed4420409f90fa01b400f809f0552251a04fc01f23e203dc43f4031803e0024018408380fe3ed4414406d80da03b4041809f0dfa03be448807f003e000c0bb919b117d01b607680830f421bf403f801f02ee001445b806d117503b604180ec815f485c46840838e9e45ac430809f0f421ce439480af01e2020c12a832f0652048c3108bc7015a021404484fd1135020e07880af003e027c3f887a10e721ca431d8083010e09e400b851d239a046c07785b117c6226a08dc36101022f1c0cf8ad3027e04e45ce8bad006903c6057809f0f02022404183df01e209e408d85ed08bd046e3c08089010622742f8845e81e31ca412a811b07de03c2096c0ad1125046e39c92170e52020c04385b1112503c6056889c815f027c1af895b00fe1fe43b380f104aa02bc19340f18e724ae43f887a10652485c31080ef003e18ec2f6894b11c503be042808909fa255a076c74f00fe0214058c0f11151027e3c087290112020c043809f016203b413c889d0be20acc22e82f3243d03b639c872904aa02b4064c891242e224a058c089010a1e840588fad0e9e033412a80c8819b007c13c801712ae001401740c98e9e1ce4064921722d623a495c88d081931d3c03f8087117e22946e192b9115102c639c893304f20954459921711b102b604180870da1027e004801e806701fc1d18297184a0014019407f80fe007c04288731f6221ba047c64f11b901fe432801f03ba21e43228ceb003e09e442b8827240a01fc2b4886880ff021404480830c8a118c2ed8ceb1e5e337c6678ca902361414066407b8112400a018c8e9242e22fa017c8bf22d6240a014c74f010a021c01488a5069622a2014c74f22d61ce403d88d0803f007c0568864803f007c427807f1f6a217437f8e130052095490b885680531bfc709885d00fe00a442b88ff243221a45c58878803f007c044802f011e00c441f882d107a37043d187a91c261d548b588331062485c12a81aa806300c4014802f015a027c48c8fb504421c0c3b283a906d2389204fc0ad10ca00c4014808501123ed411086fb0e06388c3b292a109f5023e017801f015a02140448083011e22ec456882d1166124c11082f0811f027c01780ad016224c4488808f0f3e3ed2058c08501063f4c05886ff11c6384c47f40b1810a022404180b0813f1904017801f010a022441f88390cfe3eb43d187a71c26027c402405ba2d603c2019cab519e500c6017801f015a00c441b884b107e00cc4184031815a00bc0428089010600c44b0892704420bc424a8952806300bc042808922ce02b40188fb50df6388c7f388bb030e1bfc709805b126204ac91788e280b700bc00f81ab04aa485c4714031805e02b40428089115a24643208fe70f521e9c3aa880522d623d414b85ed26062472017c02f0192232c06480310052007c056882d115222b41af8fb50442256c38188b30eca3f4402d40c9806202b4042808300fe032407688f506be256c4888fd302561dc2076c07f005203b406480310c8602b404280891f6a088437f87050e06384c3dc8765212a485c47f83ad0752048c12a82f306d2461c290880d09be401c47c835f1fb20b3c28084ff2066346a076c0c900fe00bc01480ad124e3ed437f8e13212a23fc0919261127d032601480310c86032428c8fd911a1032603f80ad11aa23647da812b0dfe1e2c81088dc80ff007c4134031803e1a04018882d0c8245ac3a887551c2601fc41c8687013f20c490b883d04aa1e2c24884e10b663d142ac857907be1654420407f803e00c4416809f024649840144031806202140418fb510361bec753916b1149016e7da87050f72461c29088b709c22032018c029003e02b40428083106e22b48b587530e063f4c0df9263122100be056801f006220dc06480850106256c488802f11ea22b4133916a805f00c405680c912b6244400f88370cfa021404192b9123a17b401740318cfa00a4042808700623ed437d87051d4e3ffc06f805b00fe240a02dc0312572016a06fc63d182901fe3218fd900fe02be31a8fca80ff0a5c7f985050bcd00c6057801f257221042f680290c8602240418fd900fe0f8c22f87810bbe00c441e40af803e02ba064c01f06be032402d80af906602bc41e87550c29016e0568085010e3ed437d8dc91d4e3ffc47e869924b6016a064c0ad115a23d448a916b0eaa205c34c872500b502be00f80ad010a021c4198fff106d00c62709220805f)))) (q (q (q (ReplayFast.packedGroup 6 0x1065b18b6d02ce057c5b5854916b900f60008608800f40a42dc817e8003033400080af0baa0a12000c0cd01aa014401e841900822d8c0008c09000e3062020c0cd009e03540288645007a0c2413483b302ce08a432282690c86248405d8bd517ba0cc45cf403d8612180c31280410d3e258c01e405181aa0334218830900a2191406a80cd061209a4218841d009e170c31286430766058c072869f1702014c4b18921064a2f3a028c6450c8e014460781dd147d039606a83b3009e03340b1842f086205bc4b18bb1179e30f45fe8c2118662e6419880e905c2119c0a740af8c4e4c52027c0d5077a0334057804f16c502be0ae841d08622e9c6048c0f099a02ba027c22f076e0ef434486450c561a2c323804f17b2338c1349159022e45545be82a10f66056c40181b71771013e1db83bd019a1a243458963181e109420c842b078205846038c09181a056c5d383c908ce039408281391b7a013c00040bb8c8a190c134892100a22d845e1817302ce02ea066c0d50c4a35bc41780cc82830f8c145412d8c8a190c096413f8c8a18ac3458643180a304c4b680f2825b1c6c004857a82371de407640518c8a190c134805081e72b0c004873281ab0c2461f8643067e1914323826917b22484369805700064b2c0298375180900f63228269187a303c5f38bfd16d6311c072846b0766015c029803d05c604fc1c08c20819b191418482690c86062c51e892117aa2fac2ce8bec81772e7c1fd8b8c813f170c04f409d8306037a040c7d10d0e2044096407b8c7a1a1c3a087d110221d14329855b1f22471c84a83751fee45bc7768593021217d42f984cf023500ee2908140803b03ac05840038152007450f80a9003a000c01d8b92803b00ec0164003801a00ec054823b000641d40be869d0b86148400e864d005a2a543bb925080b70c845d6403b801a00240549075000605f42e1869f007633b4177894515b219ac3fb87b50d3a084481d8609090a148451f854e8077000c34e869f042241d496283610076146c0cf830d01aa016c304887101e6078a02dc51b00b6116a01dc03b00064b1400680090152000c34e852120ea05f42e1869f06d218ec1e28ad900f619ac3fb87f10f6a139c2a784850c120bcc35d8a5b162a19fc990407b8c7619ac3f7869114c61f4433f808880f315842af870f019901be2e183b4800701bc03d800d0006192433687ef0e72283c03c800901522b2490b8255163e1e8431680170bca178c144843f1a763704577869b164d01e603d8003001202a454a400380f600240378079013a0204054800d092247a45668b11240a44044da869b0005027600686490c5a17940548289154e29e4545866d1a761fdc3fc8a810f6a1d9c34d80bb13250206037807b001201e4324809d240619b43f78739015202040c4869b000632120c4c01723f22672001c255002e18b42f282890c9219b43f7865f0c4a43c41b380031a7635242ba409d801a4acc00686250e721e24256812b01522c544d3851b0d36375c3698c8480f302a4249800d0c9219b43f787890f4212ac25681890c5a027403c8a9e813b124c095809c83132c4429188551b81027631685e3087e13f427b8dc10a422b341698edd0d460c44960407b80f6197c4f4407b80f6021403d885b05a901ee03d865f147101ee03d83110cbe198c51e855b00de19245158a230922027450586811049027632f8a2314560c44037865f0cc628f42ad86490d220f8c5e684b1130e19fc34d808880f7197c4fd406f8cbe3422025c67f253101061d98c8a801b003405382d5001b00340218017008241e45fd4041808201bc83e807b013a137c80a804b0842182204ec04100de41f403d80310082061c0ee8c8d0cd21fdc3da806f20fa01ec290921f0a9d01be0208521030e0b6c03781dd191a28fc482406f830e062a020c18700de06240c6818b046202f4856836505fe02746778040831b06248568bcb0d4506262218303061901be34e862d002e01bc68986a30bca0e3c687904680df0d741c6806f0d3d061e05382d481530b542ed885b0151040608082d4830b15145148177177d040695c8100830300bc302417d8c0e1a7c624869c80330d7c5fc8c730032154a096d1c722de11dc1ba83110ece1d0435e83a70752485c70280e703e204b20bbc4a702f9027e12d809e82eb36cc2a48d3e80d301a4303404384d2005a001ca0b140e000c4e5401f803e010a0aac01f1e81053e00f893c8073007c01c40db803e036a086c01f021904fe00f86ec8273007c789412d803e44d208dc01f226103de00f90da81e3007c74840ef803e1aba076c01f0dbd02de00f80b6819b007c35940c9803e1aaa058c01f1cc502be6288c0e815b2ad403b40a189de04c204fc5ef0585023e2f7825b2132485a044ca3501070204041408784b60a2a041d29f1465020604080830bb6012a041c1dd145d020604080090106021455340838012020c57f80858bb602a2041c0090106095413c8a2e81073ad43a087f90e6e3a9c00482a901422cda040c84d0102176c1374081801228ba03fc5390d4501ee29b853910c501be69991ac80db0ee44f4405b8a6e25ba019d087065d00be23e8d508053265c04c8a46803f217401488110fde1d8400f807f1b8e00bc8b78549217100be00f80290fde00cc43f91f110f200bc95c801f0052) (ReplayFast.packedGroup 6 0x63e0018a64831b000c52e418b800629d20c4c0031639061e0018b068307000c5a2417980062b7a0b9c003166905b60018a5482cf000c55d416180062bca0aec0031565056e0018a4e829f000c4d4414d8006268a0a2c003141504fe00189c48273000c5354133800628aa096c003148d04a600189d4823b000c4cb4085800627a203bc003143101c600189fa80a3000c4dc40438006288a01dc003136100961a891d0804334b46d984f51b51003685380168013126c00b40038006002495c802080130b54001c009001a28ec33e80030dc630aa001c00303460082001c00900060092006c00d00070024010803b00a228ec001804313ca46740918071002e19fc93889f680a300ec010836100123f7c3fb87b500a2005c28d819f18b2469c2a8807706d2085450a835703c63b6c114407780763f7c3f68dc9001245bc4fb405180763f7c3fb87b50fda37243f787a10f12008400488750682149c61d89552012469c243848903de0b9405b8e83192200dc50f403b801230c2010c085001200ec0018a3b0042281c50f84e7057609547ef83130452014450a403b801202145038681007630ac021cb4d0dc500ee042866700760aa406a403b801202144c18021140e00ec51d87ef0c221ce41208a1480770214006c009001a009602189f68043009443e8020804b00244f240218012279400189eb15223f7c3f8802512ea277c4ed83890c761f9c13c8fdf0fda37242f889c700ee098c13285650042277400b803b220500964ed800913ca000c4f580030712277c27380251fbe1fe43b3877d13ba029c6a540259b5a00943504117978e005a078c0f1002d043e2878016820b06ec00b40ab855e46d437f87031c261d9419780ab075903f6320874a81ef124c1264001800205b2079c0011bad03c60008cea81cb0e640c280e3843624dc2918d7e81ab28ac0048a26819b3b2c15192ec817700047f740af81ce02c203bc00106ca0c1c49790f1002f005c95680771425020e34c901b054d01de4f18077010628d44fa806f0bda01da037c67d0c8201ba03bc077002d028e18883750e7502261b780fa802f022400b80a3146602bc15082d5017502be0518a33002e02bc05dcb1515aa0dd406a40af815e02ec95c8a04815f033405789e281ab210c59b40cd802e284a05dc0a305aa29b2057c9f51466028c5178313260603f4144875125d9028e0048a32802f28cc0ee81871466062c00b81a315fd005e5538a33031628cc0068a35002e2d34593822909ce2f5a04ac5ed0cfa01ee680810f01bd01463fc87670fde1d3c91e8ecb17064bb2016c0011fb1005e00b808314ee28d40168991091e2a7200bc01700a201de0808a2e80a317b44c0802d010628d433e86410d0e1d9c028406f80f60202028c083146a491c4fa402d80a2284a00bc051002e2c5c016805115122694902887d141d005e519802d00ee01bc00b899f240a21f4576401790fa01dc00b8255012a26b42739101133502560548a350cfa161c90292b9158e454c9004077932200b453b80a9146a45ec200406f80de0254554406f862601bc12a8077012b0d04042802c80ef26f4110873b06d62b5a037c0171465017e92185aa80a3014402f802d805a28ba028c05100bf4ab4519405180a2005c12a805f00de15a4673406f91ca0472028d2ad155200b4553805100bf000405380170a3e43040514051917a0472027c0010d1d010e016801704aa010c54592170e821fe41548b108087013c00b804320ea216c02885c302fa181c316931280a3013c021801710b609540168ce7153e1ddc0948a80809f0144027802d002e09542cb8ab1120e339a028c04f00a2017c2e1801700de251415c860680df005c12a802d009e01bc4e0805100be29c466380770e56384c90b8ab080ef02643ee406f80a2170c027817900bf21ec2e1802d137e2d3c037817d0c0e181421f862d05e603fc23c85e5167a1b54144892916020e543518539168e0884831405180be013c0168ab1155a23043f2404f86ea01dc200837500a201dc923837500ee00b402787630fe2371c348802d0cce25142bd8bd1186a090c00b4077805a309a030c0e70bf61d743d680ed01ee019419940518ca200b403080511305018601686510cd61fbc3fc87390ece491c0c4899280a30dd400b825500a2088449290b90ec21d8c3af86fd0e721d1c6e492170d2e16742fa85f305da0ccc96e831d099607ec273852701e2053437486f5032a3ecc8c580950265014611091d4809f123c59e404181ce00f60f880b080630f8c68040018062000439340318c4a018434f862b00a21a2c0308355007a00c423e80010e460f0c020804f16c90186018803d091a11f4313821112a21792028c031028a00f484580310416189423e848d0a621a7c7be404f806211f40288521000218ac3458f7d0a7625a43918077041e082c27983c3008230745d48bc917762e9433c8c21172205cc09f40418c8a190c0794031807a0004027862500a20104030800100621a744b18c43180630cc623847701c60b640578bb109a607ec08d8f56815f1a2431490290a2204b2018c03d0062258c6148421188900c6000803080a300f400084150c0d013e215860680832db40208b59009e233c5b5404f96da01045ac81fb007a104c20f8b6916ce134c2398f570eea37d49848d9d16ad)) (q (ReplayFast.packedGroup 6 0xbb2026c6d300a6015c0268c108047008c2f680030aca06142ed8ff9164a1c2c7f64023830a14745a880b9002602440ea81931d2a1b7474a8613004502e600981dd0309008e5af80228123001416a8016806f19fc32086872392012a00bc003002e021412d85ef002600dc0a8800d0086073c0ee809111720502048c67f0bde18f41888023087e3e4c85781f280b702440e64017800a04a2006c19f0026061400680910172030c06280c71626005a006c1850026016c00681bb11ce073202dc36105360d6431a85e4801b06140b2836100b608b40f0819b173a00d41ac800d18aa091a0b2c19903560732087cdc11421005e0cf8185002d03d624884ae817f0574095813e80db01b40d940a18b6e07ca04bc5c30142025a058c181021d025e1ef8097000618f40098485032619f42f680b100aa04a485d81b3006e07fa058c5ed002602fc04240978ba203d401780938026064a017c67d01ea07cc1ef83ef0006156c04981d9005d024e04980f500aa01da049c0f50cfa121443d83df083e0fc41f78003155e02142f68095012e118412a81eb043a024c1b3914c812f17b40c8863d07461a4433e81b302ca05a485d837906ee11841e88e33012e1d8429780b1075903d62e180a187be028420f80f503c6079c0dc848f093207a44ba41b98c7a12140fe82010bda04c4295867d12f6118471981b92521080609889dc83fb170c24c41e98bda01ba0f3c41f0262004c50d81e301ea170c20f84b3014212141ef80130bda170c080849903ce27ac31e801303d242544c48123044212f424b818083d318f400987411c261a1c4a58181005a0e220f3c05313d6331c90b83110e7a420c3e087d483c703d420f8013014228b40988a110bda01bc4f040f58b86107c0988101014212640f180f5144d078e0098a3a81eb28542478982814302842e18101090a12644f9801313ee18f44fe80f50cfa14ac1fc41df8012060425e41dd8a4e148c0c140178a26005a0e6c515002d06ee2218016834b069400b41ab888a005a0d3c1a7002d067e0cf80168333128400b41858a36005a0c0c519002d05f631e8be282f3138414a40db87ca036a0aac06302a9051e009812f825e00160028c24825f05740a38aaf00aa06a40d1817906de058c0978e9482f3467c0ae4147a572051c5a8816300aa06a40fb81be828f01540d1815d039a06a4260811d0442051a0b1c17902c606a4009815d0bda000c95c817d0442068c0a3c147037d05f60bc80a7002605740d4811d039a13042b28ff903320f7c2f8812d257201640d181f306de05f465c801682fb1fec408878922f244e20bcc05502c717c4096412f8a5606fa07fc12b23d503e60d78221031903be217808a817b19f409740ad9b62133468640a593e200e44fe408b885a02b405286750c5a022a056c42d0261029621792d100fb10b4217867500fa02b431686310026168c05240ad8c623efa03ec42f085a19ec7238bc5082e004c1cc816300fa15bc0c2407d882e108c217842d0cea01f41ee8013088a14ea03ec42f0c0e10bc216867b02c601f407c816f082e0c0433a86311c8e2f1400983990ade061429d8d05030225e455e8034813737d40774013815a026c00985c30476176c2ef81d904d207cc00181eb067e156c5ed894e8137360404d40ad90b6026a009c013013500be0f58d008027181442d80ad072a02f406780c30c0e05f43518631005e0d6c7008012815b02b4962862d0d9902b630383b501fe2f9204dd29f013502a6189831102cd026e0548003155e17b404d81eb00aa02140a2807100ee1f3c1b5868302d1026e00185ed155e026c7098c950289026e0428eb5028901164a281f2800b001442d8055259a02b402280371e5e06aa022c00510b6015455a829706be026c0fe83530c6a0d3c2f481bb25720832002d2b90006216c2f68005006319f40c9400580aa0da40228005006101165a8816480630a5c4a281f300624ae4001855b06be0b1c180836900aa0d4c0f18b51061e07740bc81511f220572018c85b052e0da495c805504aa011400185ed0061011633e861b03be05740c4873b000a0112018c94503e6000c2ad8255006207a46804031928a07cc001855b04aa2d4402a81e7040200c450741e78ab6079c6804201928a07cc2ad825501fa253c3438dc90ff63f2c00b8635000a0eac48941dd802e07740e78151107505c65079201007502fe038807700de064a053c5ed000501fe2f68bfe80ab015405f829302e201fc14b80a7000618f42f681ff80e2064c0a28345026501fe0688ed517f62f2c03f41719daa342a02ac363060e029c16582c700aa05c20fcc28f07a220420fbc15d03461954295932881b3194c3fd80d91021000e0018a388053000c014406d800601b20a8c00302a105a6001816882cb000c0b24045800601120f9c003147907ae001892083d3000c11b41e7800633e20f2c0030b81078e0018b2a83bf000c5a541dd80061c6a0edc0031581076600188a283af000c44041d580062b0a0e9c003161d074600192f6839f000c91f41cd8006231a0e5c003123d072600184e8838f000c59141c580062b420e1c00315f506fe0018aa2836b000c57541b38006261a0d7c003131906a60018a8e8347000c541419d800629ea0ccc0031531065e00185c8832b000c5654193800629020c8c0031105) (ReplayFast.packedGroup 6 0xdd404280630c7a1a1c3a0825b242601ec194804907960c5404d814a803f017c002c013025e001402a80a7004e024c001863d0052477c00f81c2805300e4009800503a9009e0538029004e00140118009030213b438981df097604dc0218abd176d00a60118b4d004f008c0048c610126005402c837502b6024c001863d0cfa1a1c3828023001206049558023002a047401480512369007e00981db002a000c31e8027027e17b400f40278026076c00a8003013a01640eb85ed01f5005601c8a11002606242958015000a000c2f686550c7a075474a4015800600e400981890cfa063400a8017036a037c3a090a10351005601c80030026062401c814f031a19f431e8015090a06a412d82b705e6027c30540158072053c0c681a9007217b4508852b0c7a19f471982190396087c05a86551d2a0b9404c88050f0a117423880b70eb203b43bf90bb07c245c424a80d7002a0c441c1401d803a009c02acb4d0045009e0018013003a005c0ed802700aa01b40c380230386096c2f7851d07ee18f495580b5058618bc319859b0b860282036c055004e000c12d8eb51c260074011817d0012318202ac039003a005c00981db000606340b6813903f2062a013c013004e04bc09640278026007400b8039035206fc00185ef0c7a07da00ac25b0bde19f431e87e90fce00540258dd10e5a384c21f8559065a17ac0db83a0803b007401c8013000a076c001863d025e009c0a78189036a17b418980390046284471380d700a3048c022c18100124922013c01d002604bc00281db0006009c09f81d7029a17b40444027803a004c0978027002600140ed8003013a064a013c01d002604bc0028003030e17b40378166803f1a1c3aa87e71c26040c776401d80be076401c80030126007c0c6837706f200e431e867d0d0e1d9c3f38e13035e0634033812d19f600dc12c8027003a03e41d6401d80ce18f400e84611d4211b406e401d80ce119c00e40278cfa00e431e802701f2036c71940378cfa18f401c874b1c461f9c011813900f601548f0844901f2125a00fc0930cfa017c0ec80030c7a008c00f80510fd21f9c3a5872d1c26388c08e825b00aa0ca402291e10a660c5c18a8451006e1be42d8404584b6025200fc0930cfa017c0ec803900ce000c31e80230132007c1ef87e90d0e1d2c3c187670e0a388c036845d08ce01140de81c103ea048c08b91e1021e1c441bb83ad05ea046a036c0030c7a024c33e81d90046007c3e887b10d0e1c141ef8099089201140e081231bca045a022c03902d1007e049867d00be076403380030c7a01b40f787e92176050c3e0846701d20f3c00f839f051230b474f87cb00e24424022407188ce0ff40cb859b016901b6049867d00be0764001809900ce18f401c86872176050c3b3870508ce0f3c0de81c103ea041c036825d04ae032403883ad00ed01c616b80eb0c3901b631e90bb023e0adc68080eb0aba1b6a02fc09300b301640ec81330cfa000c31e802323be060400492ab0109016633e81d90072000c31e818d240206ba02bc4ed093a217c09e85a680ab060400487be8087060406240398072176c01c8f6907de008a01dc009016100e655780030026015401c8193010a04a402f8070807301540ec4031819e3922013c52b0271008e013802301e200c40138091004602a400981db16a2015402c87e71c260ca412a81eb240e156405c4031833a009c04881a30046004c0ae8b5100b20df4078402780da004c02c8031004e010a018c0cb018606fa013c4e10062009a011c08501ea008c02b80d916a20164340874b1d4e15d43b08313002626ac01c8173019a063a01cc05913562d4434088050f1a1d2c75385750ec20c4c009803909c23d1201cc183019a04e2011c0f516a2004c02c803b0046031c0ed803902c100ee07a80d90026016401d8073027e014408c852c807705cc01d8141038d015e07a8b5100b203cc02b8013000a076c01cc7d1102200e40c3405780b203d4009800503b6015c1b381d501f5015e079805701e903ce009800503b603d45a8805902e605840e880f302e103d600981890cfa283c06c80591422124441040d981b2010a079c01302e60dbc02c868281b30f7c1f18ffb0005031e1b080c68073070c92d8038819719f40c1405780b2051c8388013000a076c0a3805900ae04ac1b781d701f5031e7fe801680b3016416a81d880b3004c02a800500b2032c02e80c6819703cc0538255019603640d8801300aa00142ed8f6902c60f7c18983290e7e1ce43c6876101fe03d43be817281eb04ac07a40cb81b206c402a8a0f02c6074c0658a1081b3015402c80d900ba053a06cc0d901e709e405340d98026095406c813f0bda000c0b18565263a38a206cc05900bb0614079405980aa001402c85ed0006176c7b483df0026061c293816103ca070c17c8e3680b3004c02c81730bda000c0b185db00ba3da47e181d7027e0f7c12a80232606307c14482c10246470c8d4405981b200140e885ed0006058c2ed80591f8607cc12a8e2b0ff503660b180a70bb603641b481131fd9036624986850bb6036402c81f2818f053400281c3030e06d40b08221018d0506247819481ff070c02881c703061d5c50840c781fe058a062c1ad0399030e94881c4817f148c51440b982a2073c6e84057817e05ca029c3110cae))) (q (q (ReplayFast.packedGroup 6 0x2f140018021003235da01ec0150002165c33e89f70ab600bc3028003002a27dc024843907be01fa017c8c9180201ea010c03700d20272000c00100420162000c00105420dd400b8597178a007c30382e705d6179c464817680030dd401080170c0e0bcc87d83a70ec21d8c3a3801506ea194c348802f0c7a156c00089e10632207c164402f802a2792000c85913b600044e34021802e00f401785a50b3a00842ad83110c82194c33e80410d260cc402187e10f2613740284041807a0c4432980410e8a204419b8051008a133c7164045807a008402088110ca60c443a280510ab6190433e81250bf21cdc84a8329024601142c187e6808b19f43ec80b30a661a9c022805e8083008401e8653062219f4320855b0fc21ce484a81230146014424a8044807b00bc03280950042156c18886410be617d4329867d06ea01047fb808f01421d843f084cf00cd00be01083110bea00bc1ba8e0500a61d143a387390ec6485c01e83a6805f00842ad83110c82194c2cb867d005e014402181250fc21eec3a287c7067216a4266817b00be00dc5e28d7c8087014424a849100be00dc0ef8043007201dc6dc84c71a2101de26884c51a2900be1888653005e0cd435e881700ed028e02f849100a101de34c8050805f166c010855b0622190432985970cfa1a4c051805f006e001c03b862f097600bc30240a380a212443f0879309c2135a04ac0210c8219f490c85ef1be1008601082a1002e181c00f93150c5a01ea000cc251f960d7c14b80a3012a18cc31a862d15720002051d111184a3f2c14b809b0c6a2e22010c021002a018a010c0a3004102861d480a1074d028e1ba85f30bea194c00a887500823fdc295808f924a028487d4067862201441ba85f30bea194c04780670b3a0cd4435804080cf01443298375011e156c18886410be617d433e806700ca09cc0208ff7014636fc87d83a704be07ec3b087bd0e721f8419581090155028e2f980510ca60dd404785f500ce01940208ff7014224940fd831107521d8439c832b0cfa19042ad87e10212028c3de825f04e602ae0aa83cd227d02860f680ae80831af43a388170ec638b41d48041074d019e2ad831106ea194c0298335048a07c43a487470f921d8c2d483a700ce02ba047c55b0622486404787370b3a47ea039c0a1000e12f431780728073056401c40a982de00e2050c16b007100f62ad80a10a5e096c1888657007a0194033888b0e921f242d480a78afe01ba01ec0e7007a02862ad83750622195c32092a922de09143f5883b124a096412d825f0141027e2ad83750622195c12f825b04b2190404f90fb22de09143f5883b124a0286408827503da039c39c9095021a250204fc55b06ea028404f83a681430c4432b86410cfa1d843b187e10e8e3fdc267897e813f0bcc00b8606813b025c21c4039809200e2043c5ef010d022e00384bc80d3001c2048f35093a12ea001c08b0005007e00f806880230044001409b803e4b2a04cc01f0add025600f8ab48127007c10d4091803e1cca044c01f126d021600f930e80fb4b1c001407b9c72000a03bc4eb000501d688a800280e7386c00140718cea000a036c6610005018e00f8a1480bf007c507405b803e0e6202cc01f13b9015e00f8a16801f003c00140559c3e000a028c01f1421013603a879d0391012e00980328037034406080d308fa006a021c0030302002425d83e91c8e04ec464803a807348b4001403789de000a019c003006e26240198a25227618bc001803309d6289201bc003006628942778007006e048c25e862f1c7100de00f8a1b13d600dc4eb82210156497c04c91b4806f000c0198a25111e13bc0038abd006d00ce00189eb0066040401c8a3a806728b44c480330922138400a804301760e22021d235147500ce00180331312061433f8493145a138491a80428067007c01989eb1436088451684e11c6a468a019ca2d000601244f58523030a26240958039006628ec12a8148809313c40014043820228ea01cc5ed07c601ca01bc057070d00a650e8027003e283c24789f0804f004c51240238006040450f4021802a289a00fd2ad0005007632986551451006e5f2803a803327cc27089f0800f000c00b80270006005c33a862f003e007425c868d0202006c1e3867b0cc22f140c0911507d618c428e8131006e1ac4245848d012e055c20582830602001c00c802302fe456455c8d7b01c6008200cc003222a0fac098815f0032039200fc003002e040413481810a3a04c488a804d16e20fac0148037003e10e404b81571aa635546568d4d18ba353c26483b0803f000c00b86750c5a007c0c04037802e1812014c003004f03bc30240259c8e000a011c003003a0f1c01186b119fe177c30640238006177c00e83e9164a000c33a86310d1a0b3c1e38cc520fe060400983eb003a12e40988885229e00d40a98121034205fc01280ef0ade173a00ec4bb097e438c1e3801d0006005411a81810d1a04c403e82830c0619d43168439003f09ec2f1401d800612fc00b867b02de10f200bc5df000500560808003800621f40114005811a016a001c093004e03540028017014e0054001863d18ce0512002c093000a000c053801d025a07ac01b401d804e000c31e80a7012604cc2998015092a012c33e874b0f22195400e84dd0216388c92e801f06f2) (ReplayFast.packedGroup 5 0xe00e80150002000c008801a800700142f68002800b004c33e867f000a003400540038002004c0018011000d000e00f80fd1b92190400080810042005400187148047004c003802314e60f8c0434023800e017433f80bf0bda03da002c005060900860028ac4803f001402f401b800a2cba003c0051665000600d8007003a0084025801513ee005443a806300020a848e392a710221ce447f90951306011c093805d00f2124c00f401b8096001c00e86410ca6000400a806313a227dc00d90f9254e0ab43ff4021800a008c003c005000e017c010801d0bda01bc4f84021800e00140134007800e004c0198001004227cc0098005006602942be81788043004c05e8032800f012c000855b003a001c010849100a2029c9534021800219f432d83110c821f8400f88110e2a0142003c3e30cfa196c188855b026a001c2f6844a800f005c00084930922010c4e792a7000e0174095809e803f00042fc92c8803b004c019801113ce000400280130066278432a801713be1384115852b0e2a05e4242881307be1e54024934307ee10ca00dc06306ea27da00cc9f906ea015a005c005005226ca004c005145204548d0400786ea425439b87391b921d0c3b091c722de3fdc1d383a9000211dc16c81fb00c1001600b8465005e001401b80a90115001600b86050916005c0108037000e00bc25e8071007212ec002815700ea0fac31680090036123400582130bd20d34027400b801200dc003802d005e12ec1f4801700e218b431884bd129201d443e8019026e09a45e2800b005600d200dc037000e00bc4a484bb07d212f4088808d006a005c038800502ae18b4004829d0bd10016017801700120604002801b020a00ec0d381a5119200dc21c83f1087601ac325401b803a006c00b80370881007600b8009003a0d7c0098031003d00760048017002625a4318801c805f005c317801d806e01c200cc09b010a1b541ad400980260084004801910fa024402a80890c7a17b401980010169006601e803700b60fac0ef8039001200bc01e803707d60062004c03d07d6002402a852100a2024c019801d1c5a205c3b38c61075208844bf403d806e016c01f8017007900fe01f80930a5600ca01fc05b013200dc00384a50b9e36bc69e804118d6038401e84210986367c01c803f005e013201ec5cf000e01c401e862f012e12ea020c037000e10bc21192cf00e100f60ba8db0805f005c01b800700e218bc25d840b012e02b46d24021806e01ca00cc1df004a005c0548440800700440008a370006000402b81e913cd000e000801113f1000600b80010b2e00f42ce859b009200bc2cb8b250c0a)) (q (ReplayFast.packedGroup 1 0x5c00780130002002c001863f003a008c004400b8002005c002800300fa01b451480190105001e00184df09c200940008a28800b00440008015146d) (ReplayFast.packedGroup 0 0x7000a004c000800b000601240128adc8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28243 : (runProg 6 (evenMask 217) (s28243,get4 s28243 0) p28243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h48 h64 h76 h84 h90 h91 h100 h102 h107 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R (R Z5105 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1789 u36 36),(R Z6446 u119 119),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2851 u53 53)⟩,⟨⟨Z194,(R (R Z4172 u20 20) u84 84),Z194,Z194⟩,⟨(R Z966 u84 84),(R Z5334 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6891 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z386,Z4391,Z386,Z386⟩,⟨(R u120 Z1212 120),Z5572,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2325,Z7225,Z2325,Z2325⟩,Z3455⟩,⟨⟨(R u76 Z595 76),(R (R Z4913 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1572,Z6070,Z1572,Z1572⟩,⟨Z2576,(R Z7631 u119 119),Z2576,Z2576⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3939 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z774 48),(R (R Z5152 u20 20) u84 84),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u100 Z1856 100),Z6586,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u57 Z2947 57)⟩,⟨⟨Z294,Z4251,Z294,Z294⟩,⟨Z1076,(R (R Z5385 u90 90) u107 107),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6923,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z436,Z4462,Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5756 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z7336,Z2401,Z2401⟩,Z3521⟩,⟨⟨Z637,Z4973,Z637,Z637⟩,⟨(R Z1605 u91 91),Z6182,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2625,Z7778,Z2625,Z2625⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4099,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R (R Z5192 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u53 53),(R Z6686 u119 119),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z322 71),(R Z4292 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5438 u91 91),Z1108,Z1108⟩,⟨Z2187,Z6980,Z2187,Z2187⟩,Z3351⟩,⟨⟨(R Z491 u90 90),(R Z4590 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1447,(R Z5809 u107 107),Z1447,Z1447⟩,⟨(R Z2451 u112 112),Z7470,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3570⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5046,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1655 u128 128),Z6286,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2665 u119 119),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4135 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z5269,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u38 Z1950 38) u46 46),Z6811,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z339 7),(R Z4338 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5511,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2243 48),(R Z7026 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3412⟩,⟨⟨(R u76 Z579 76),Z4647,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1536 126),Z5974,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2522 57),(R Z7591 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3615⟩,⟨⟨Z701,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z701,Z701⟩,⟨(R u38 Z1718 38),Z6374,(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R u117 Z2764 117),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R (R Z5110 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u107 107),(R Z6542 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4184 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5344 u90 90),Z1023,Z1023⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6895,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z396 1),Z4415,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),(R Z5608 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2334,Z7261,Z2334,Z2334⟩,Z3471⟩,⟨⟨Z599,(R (R Z4920 u20 20) u84 84),Z599,Z599⟩,⟨Z1581,Z6106,Z1581,Z1581⟩,⟨Z2585,(R Z7734 u28 28),Z2585,Z2585⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z787,(R (R (R Z5160 u20 20) u84 84) u107 107),Z787,Z787⟩,⟨(R u100 Z1860 100),Z6614,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z298 u102 102),(R Z4259 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1083,(R Z5395 u90 90),Z1083,Z1083⟩,⟨Z2151,Z6930,Z2151,Z2151⟩,Z3319⟩,⟨⟨Z457,(R Z4554 u107 107),Z457,Z457⟩,⟨(R (R Z1310 u28 28) u30 30),Z5763,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u48 Z2406 48),(R Z7342 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3528⟩,⟨⟨Z646,Z4989,Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6198,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z7785,Z2637,Z2637⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R Z5212 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1925 38),Z6702,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3018⟩,⟨⟨(R u71 Z327 71),(R Z4310 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),(R Z5467 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2194,(R Z6995 u28 28),Z2194,Z2194⟩,Z3357⟩,⟨⟨Z512,(R Z4602 u107 107),Z512,Z512⟩,⟨(R Z1471 u30 30),Z5827,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2461 48),Z7510,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3577⟩,⟨⟨Z684,(R (R (R Z5058 u20 20) u84 84) u91 91),Z684,Z684⟩,⟨(R u1 Z1663 1),Z6314,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4151 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5279 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6844 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z4347 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5516,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z7097 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3424⟩,⟨⟨(R u76 Z583 76),Z4690,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1553,Z6002,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z7595 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨Z705,(R (R (R Z5086 u20 20) u84 84) u90 90),Z705,Z705⟩,⟨(R u100 Z1740 100),Z6390,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1848 100),(R Z6555 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R (R Z5373 u90 90) u107 107),Z1051,Z1051⟩,⟨(R u57 Z2086 57),Z6899,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211⟩,⟨⟨(R u65 Z418 65),Z4431,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5619 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u125 125),Z7276,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3498⟩,⟨⟨Z621,(R Z4944 u90 90),Z621,Z621⟩,⟨Z1589,Z6134,Z1589,Z1589⟩,⟨(R Z2608 u118 118),(R Z7742 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4063 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z798,(R (R Z5167 u20 20) u84 84),Z798,Z798⟩,⟨(R u100 Z1864 100),Z6634,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z309 7),(R Z4274 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1095,(R Z5407 u90 90),Z1095,Z1095⟩,⟨(R Z2162 u46 46),(R Z6961 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3324⟩,⟨⟨(R Z462 u12 12),Z4559,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,Z5778,Z1358,Z1358⟩,⟨(R u48 Z2411 48),(R Z7413 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3546⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨Z1635,Z6218,Z1635,Z1635⟩,⟨Z2649,Z7792,Z2649,Z2649⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4124 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z5226 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1931 38),Z6745,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z331 71),(R Z4315 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5479 u91 91) u107 107),Z1129,Z1129⟩,⟨Z2204,Z7002,Z2204,Z2204⟩,Z3375⟩,⟨⟨Z519,(R Z4618 u107 107),Z519,Z519⟩,⟨Z1487,Z5868,Z1487,Z1487⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7561,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3593⟩,⟨⟨Z690,(R (R Z5067 u20 20) u84 84),Z690,Z690⟩,⟨(R u1 Z1675 1),Z6335,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u100 Z2695 100),Z3818⟩⟩,⟨⟨⟨Z141,(R (R Z4158 u20 20) u84 84),Z141,Z141⟩,⟨(R (R Z916 u84 84) u90 90),Z5302,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6882 u119 119),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3105⟩,⟨⟨(R u71 Z363 71),(R Z4367 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5546,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7155,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3430⟩,⟨⟨(R u76 Z587 76),Z4731,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1558,Z6030,Z1558,Z1558⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1753 100),(R Z6410 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u62 (R u38 Z2792 38) 62),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z762 48),(R (R Z5125 u20 20) u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u100 Z1852 100),(R (R Z6566 u28 28) u119 119),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u38 Z267 38),Z4215,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1060,(R Z5380 u90 90),Z1060,Z1060⟩,⟨(R u57 Z2099 57),Z6914,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5642,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),Z7295,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩,⟨⟨Z629,(R Z4956 u91 91),Z629,Z629⟩,⟨(R Z1601 u91 91),Z6154,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2616,(R (R Z7753 u28 28) u119 119),Z2616,Z2616⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4083,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R Z5181 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1868 100),Z6666,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4282 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5426 u91 91),Z1103,Z1103⟩,⟨Z2180,Z6975,Z2180,Z2180⟩,Z3328⟩,⟨⟨Z473,Z4583,Z473,Z473⟩,⟨(R Z1365 u28 28),(R Z5791 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2443,Z7456,Z2443,Z2443⟩,Z3564⟩,⟨⟨Z663,(R Z5027 u107 107),Z663,Z663⟩,⟨Z1643,(R Z6254 u28 28),Z1643,Z1643⟩,⟨(R Z2661 u119 119),Z7828,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,Z5239,Z873,Z873⟩,⟨(R u38 Z1943 38),Z6761,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z335 7),(R Z4331 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5494 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7019,Z2212,Z2212⟩,Z3385⟩,⟨⟨(R u76 Z575 76),Z4630,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1498 u125 125),Z5962,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2507,(R Z7578 u28 28),Z2507,Z2507⟩,Z3610⟩,⟨⟨Z695,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z695,Z695⟩,⟨(R u65 Z1703 65),(R Z6362 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2703 120),Z3824⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4167 u20 20) u84 84),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R (R Z5321 u90 90) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2007 71),Z6887,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z367 71),Z4383,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5554 u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2318 u46 46),Z7195,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3446⟩,⟨⟨(R u76 Z591 76),(R (R Z4907 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1563,Z6046,Z1563,Z1563⟩,⟨Z2567,Z7615,Z2567,Z2567⟩,Z3651⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,Z6426,Z1779,Z1779⟩,(R (R Z2847 u53 53) u56 56),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1790 u36 36),Z6518,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u120 Z2923 120)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4181 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5338 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),Z6892,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3181 62)⟩,⟨⟨Z387,Z4399,Z387,Z387⟩,⟨(R u120 Z1217 120),Z5576,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2326,(R Z7253 u28 28),Z2326,Z2326⟩,Z3456⟩,⟨⟨(R u76 Z596 76),(R (R Z4915 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1574,Z6082,Z1574,Z1574⟩,⟨Z2579,Z7641,Z2579,Z2579⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z778 48),(R (R Z5155 u20 20) u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u100 Z1857 100),Z6594,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z295 u102 102),(R (R Z4254 u90 90) u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1077,(R (R Z5388 u90 90) u107 107),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6926,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨Z440,Z4463,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5759 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2402 48),Z7337,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3522⟩,⟨⟨Z638,Z4977,Z638,Z638⟩,⟨Z1606,Z6183,Z1606,Z1606⟩,⟨Z2629,Z7779,Z2629,Z2629⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R Z5198 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1911 117),Z6690,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z324 71),(R Z4306 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1113,(R Z5441 u91 91),Z1113,Z1113⟩,⟨Z2188,(R Z6981 u119 119),Z2188,Z2188⟩,Z3352⟩,⟨⟨Z493,(R Z4591 u107 107),Z493,Z493⟩,⟨Z1461,(R Z5810 u107 107),Z1461,Z1461⟩,⟨(R (R Z2452 u107 107) u112 112),Z7471,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3572⟩,⟨⟨Z679,Z5050,Z679,Z679⟩,⟨(R Z1656 u128 128),Z6294,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2666,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4138 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z5271,Z897,Z897⟩,⟨Z1977,Z6815,Z1977,Z1977⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z340 7),(R Z4339 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5512 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z7031,Z2245,Z2245⟩,Z3413⟩,⟨⟨(R u76 Z580 76),Z4674,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1541 126),(R Z5990 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R Z7592 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨Z702,(R (R (R Z5080 u20 20) u84 84) u90 90),Z702,Z702⟩,⟨(R u38 Z1729 38),Z6378,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R (R Z5113 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1845 100),(R Z6546 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R u120 (R Z2929 u119 119) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4186 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5346 u90 90),Z1044,Z1044⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6896,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z398 1),Z4418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),Z5609,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2336,Z7262,Z2336,Z2336⟩,Z3472⟩,⟨⟨Z602,Z4931,Z602,Z602⟩,⟨Z1582,Z6110,Z1582,Z1582⟩,⟨Z2586,(R Z7737 u28 28),Z2586,Z2586⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4058 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z790 76),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1861 100),Z6618,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z304 7),(R Z4262 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5396 u90 90),Z1088,Z1088⟩,⟨(R Z2157 u46 46),(R Z6931 u119 119),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3321⟩,⟨⟨Z459,(R Z4555 u107 107),Z459,Z459⟩,⟨(R (R Z1311 u28 28) u30 30),Z5766,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u48 Z2407 48),Z7364,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3530⟩,⟨⟨Z647,(R Z5012 u107 107),Z647,Z647⟩,⟨(R (R Z1630 u30 30) u64 64),Z6202,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2642,Z7787,Z2642,Z2642⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4119,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R (R Z5213 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1927 38),(R Z6706 u119 119),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z328 71),(R Z4311 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),(R Z5471 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2196,(R Z6996 u28 28),Z2196,Z2196⟩,Z3359⟩,⟨⟨(R Z514 u12 12),(R Z4614 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1472 u30 30),Z5837,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2463 48),Z7520,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3579⟩,⟨⟨Z686,(R (R Z5059 u20 20) u84 84),Z686,Z686⟩,⟨(R u1 Z1666 1),Z6318,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2692 u20 20) u36 36) u56 56),Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4153 u20 20) u84 84) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),(R Z5283 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),Z6853,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4350 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5519,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2282 100),Z7100,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3425⟩,⟨⟨(R u76 Z584 76),Z4691,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1554,Z6014,Z1554,Z1554⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7596 u28 28) u119 119),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3632⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1741 100),Z6394,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R (R u117 Z2771 117) u119 119) u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z754,(R (R Z5119 u20 20) u84 84),Z754,Z754⟩,⟨(R u100 Z1849 100),(R Z6558 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2940 57)⟩,⟨⟨Z247,(R Z4195 u91 91),Z247,Z247⟩,⟨(R u117 Z1053 117),(R Z5374 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2089 57),(R Z6900 u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3231⟩,⟨⟨(R u65 Z421 65),(R Z4434 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5624 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u125 125),Z7287,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩,⟨⟨Z623,(R Z4946 u90 90),Z623,Z623⟩,⟨Z1594,Z6138,Z1594,Z1594⟩,⟨Z2610,(R Z7743 u28 28),Z2610,Z2610⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4067,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z808 u112 112),(R (R Z5170 u20 20) u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u100 Z1865 100),Z6638,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z315 7),(R Z4275 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1100 u30 30),(R Z5417 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2164,Z6965,Z2164,Z2164⟩,Z3325⟩,⟨⟨(R Z464 u12 12),Z4567,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1362 u28 28),Z5782,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2413,Z7416,Z2413,Z2413⟩,Z3547⟩,⟨⟨Z653,Z5020,Z653,Z653⟩,⟨Z1637,(R Z6230 u119 119),Z1637,Z1637⟩,⟨Z2655,Z7794,Z2655,Z2655⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4125 u20 20) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z5230,Z859,Z859⟩,⟨(R u38 Z1936 38),Z6751,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z332 71),(R Z4318 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5480 u91 91) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z7003,Z2207,Z2207⟩,Z3376⟩,⟨⟨(R u76 Z520 76),(R Z4619 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1495 u125 125),Z5891,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7562,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3595⟩,⟨⟨Z691,(R (R Z5068 u20 20) u84 84),Z691,Z691⟩,⟨(R u65 Z1689 65),Z6342,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2697 120),Z3821⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4159 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z932,Z5306,Z932,Z932⟩,⟨(R u7 Z1995 7),Z6884,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3106⟩,⟨⟨(R u71 Z364 71),Z4370,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5549,Z1182,Z1182⟩,⟨Z2295,Z7158,Z2295,Z2295⟩,Z3441⟩,⟨⟨(R u76 Z588 76),(R (R Z4904 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1559,Z6031,Z1559,Z1559⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7603,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3645⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1754 100),(R Z6411 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2842,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3911 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 Z768 48),(R (R Z5126 u20 20) u84 84),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u100 Z1853 100),Z6570,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2944 57)⟩,⟨⟨Z268,Z4223,Z268,Z268⟩,⟨(R u117 Z1064 117),(R Z5381 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2115 121),(R Z6916 u119 119),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3256⟩,⟨⟨(R u65 Z428 65),Z4446,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),Z5646,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2384 126),Z7301,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3506⟩,⟨⟨Z631,(R Z4958 u91 91),Z631,Z631⟩,⟨(R Z1602 u91 91),Z6158,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2619,(R Z7754 u28 28),Z2619,Z2619⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R (R Z5182 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1869 100),(R Z6670 u119 119),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z319 71),(R Z4283 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1104,(R Z5429 u91 91),Z1104,Z1104⟩,⟨Z2183,Z6976,Z2183,Z2183⟩,Z3333⟩,⟨⟨(R u76 Z479 76),Z4584,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1366 u28 28),(R Z5794 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2448 u107 107) u112 112),Z7457,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3566⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5030,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1646,Z6258,Z1646,Z1646⟩,⟨(R Z2662 u119 119),Z7830,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,Z5241,Z882,Z882⟩,⟨(R (R u38 Z1945 38) u46 46),Z6780,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4334 u91 91) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5498 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,(R Z7021 u119 119),Z2213,Z2213⟩,Z3386⟩,⟨⟨(R u76 Z576 76),Z4642,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1499 u125 125),Z5963,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7588 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩,⟨⟨Z696,(R (R (R Z5074 u20 20) u84 84) u90 90),Z696,Z696⟩,⟨(R u65 Z1704 65),(R Z6363 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u100 Z2704 100) 120),Z3825⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4168 u20 20) u84 84),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R (R Z5325 u90 90) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2010 71),Z6888,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3123 u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z4386 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),(R Z5557 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2319 u46 46),Z7198,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3451⟩,⟨⟨(R u76 Z592 76),(R (R Z4908 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1564,Z6047,Z1564,Z1564⟩,⟨Z2570,Z7627,Z2570,Z2570⟩,Z3661⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,Z6430,Z1782,Z1782⟩,(R (R Z2848 u53 53) u56 56),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R (R Z5107 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z6534 u28 28),Z1791,Z1791⟩,(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5339 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,(R u62 Z3188 62)⟩,⟨⟨(R u1 Z389 1),Z4402,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5580,Z1222,Z1222⟩,⟨Z2330,(R Z7254 u28 28),Z2330,Z2330⟩,Z3458⟩,⟨⟨(R u76 Z597 76),(R (R Z4916 u20 20) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1577,Z6086,Z1577,Z1577⟩,⟨Z2581,(R Z7688 u28 28),Z2581,Z2581⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4050 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z779 u12 12),(R (R Z5156 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1858 100),Z6602,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z296 u102 102),(R (R Z4255 u90 90) u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1079,(R (R Z5389 u90 90) u107 107),Z1079,Z1079⟩,⟨Z2136,Z6927,Z2136,Z2136⟩,Z3317⟩,⟨⟨Z446,Z4466,Z446,Z446⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5760 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u48 Z2403 48),Z7339,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3524⟩,⟨⟨Z641,Z4983,Z641,Z641⟩,⟨Z1614,Z6190,Z1614,Z1614⟩,⟨Z2632,Z7780,Z2632,Z2632⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z5202 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),Z6694,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z325 71),(R Z4307 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R (R Z5464 u91 91) u107 107),Z1114,Z1114⟩,⟨Z2191,Z6990,Z2191,Z2191⟩,Z3353⟩,⟨⟨Z506,(R Z4598 u107 107),Z506,Z506⟩,⟨(R Z1469 u30 30),(R Z5816 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2453 u107 107),Z7483,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3574⟩,⟨⟨Z680,Z5056,Z680,Z680⟩,⟨(R Z1658 u128 128),Z6299,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2668,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4139 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5275,Z909,Z909⟩,⟨(R u7 Z1981 7),(R Z6839 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨(R u7 Z341 7),(R Z4340 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5513,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2248 48),(R Z7035 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3415⟩,⟨⟨(R u76 Z581 76),Z4686,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1542 126),Z5994,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7593 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3618⟩,⟨⟨Z703,(R (R (R Z5082 u20 20) u84 84) u90 90),Z703,Z703⟩,⟨(R u38 Z1731 38),Z6382,(R u38 Z1731 38),(R u38 Z1731 38)⟩,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R (R Z5114 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1846 100),(R Z6550 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4187 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5347 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6897,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z402 1),Z4419,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),Z5611,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2339,Z7263,Z2339,Z2339⟩,Z3489⟩,⟨⟨Z609,Z4935,Z609,Z609⟩,⟨Z1583,Z6114,Z1583,Z1583⟩,⟨Z2602,(R Z7738 u28 28),Z2602,Z2602⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4059 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1862 100),Z6622,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z305 7),(R Z4263 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1089,(R Z5403 u90 90),Z1089,Z1089⟩,⟨(R Z2159 u46 46),Z6957,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3322⟩,⟨⟨Z460,(R Z4556 u107 107),Z460,Z460⟩,⟨(R Z1312 u28 28),Z5767,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u48 Z2408 48),Z7368,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3531⟩,⟨⟨Z650,Z5013,Z650,Z650⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6206,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z7788,Z2643,Z2643⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4122 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R Z5216 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1928 38),(R Z6710 u119 119),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z329 71),(R Z4312 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),(R (R Z5475 u91 91) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2198,(R Z6997 u28 28),Z2198,Z2198⟩,Z3372⟩,⟨⟨(R Z515 u12 12),(R Z4615 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1475,Z5855,Z1475,Z1475⟩,⟨(R u48 Z2472 48),Z7550,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3589⟩,⟨⟨Z687,(R (R Z5060 u20 20) u84 84),Z687,Z687⟩,⟨(R u1 Z1668 1),Z6330,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u120 Z2693 120),Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z5286,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4362 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5543,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7104,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3427⟩,⟨⟨(R u76 Z585 76),Z4702,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1555,Z6018,Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z7598,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z6398 u119 119),Z1746,Z1746⟩,(R u62 (R u38 Z2789 38) 62),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,(R (R Z5121 u20 20) u84 84),Z758,Z758⟩,⟨(R u100 Z1850 100),(R Z6559 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u57 Z2941 57)⟩,⟨⟨Z258,Z4199,Z258,Z258⟩,⟨(R u117 Z1056 117),(R Z5376 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2095 57),(R Z6907 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4435 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5626,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2346 u125 125),Z7288,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩,⟨⟨Z625,(R Z4947 u90 90),Z625,Z625⟩,⟨Z1595,Z6146,Z1595,Z1595⟩,⟨(R Z2611 u118 118),(R Z7750 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4070,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z5171 u20 20) u84 84),Z811,Z811⟩,⟨(R u100 Z1866 100),(R Z6650 u119 119),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4278 u90 90) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1101 u30 30),(R (R Z5422 u91 91) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2171,Z6968,Z2171,Z2171⟩,Z3326⟩,⟨⟨(R u76 Z467 76),Z4570,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1363 u28 28),Z5788,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2427,Z7419,Z2427,Z2427⟩,Z3550⟩,⟨⟨Z654,(R Z5023 u107 107),Z654,Z654⟩,⟨Z1638,(R Z6231 u119 119),Z1638,Z1638⟩,⟨Z2659,(R Z7796 u119 119),Z2659,Z2659⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z5233,Z864,Z864⟩,⟨(R u38 Z1937 38),(R Z6754 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z333 71),(R Z4319 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z5482 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,Z7006,Z2209,Z2209⟩,Z3382⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4626,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1496 u125 125),(R Z5915 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u48 Z2479 48) u64 64),Z7564,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3596⟩,⟨⟨Z692,(R (R Z5071 u20 20) u84 84),Z692,Z692⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u100 Z2698 100) 120),Z3822⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4165 u20 20) u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z935,Z5312,Z935,Z935⟩,⟨(R u7 Z1996 7),Z6885,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z365 71),Z4371,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5550,Z1196,Z1196⟩,⟨Z2310,Z7167,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u76 Z589 76),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1560,Z6042,Z1560,Z1560⟩,⟨Z2560,(R Z7604 u119 119),Z2560,Z2560⟩,Z3647⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u102 102),Z6418,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2843,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3915 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,(R (R (R Z5148 u20 20) u84 84) u107 107),Z772,Z772⟩,⟨(R u100 Z1854 100),Z6574,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u57 Z2945 57)⟩,⟨⟨Z287,Z4231,Z287,Z287⟩,⟨(R u117 Z1067 117),(R (R Z5382 u90 90) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2117 121),Z6917,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4447,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),Z5652,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2393 126),Z7320,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3517⟩,⟨⟨Z632,(R Z4960 u91 91),Z632,Z632⟩,⟨Z1603,(R Z6166 u119 119),Z1603,Z1603⟩,⟨Z2620,(R Z7763 u28 28),Z2620,Z2620⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4087 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),(R (R Z5185 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1870 100),Z6674,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z320 71),(R Z4284 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R (R Z5434 u91 91) u107 107),Z1105,Z1105⟩,⟨Z2185,Z6978,Z2185,Z2185⟩,Z3339⟩,⟨⟨(R u76 Z481 76),Z4586,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R Z5802 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7458,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3568⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5034,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1649,Z6262,Z1649,Z1649⟩,⟨Z2663,(R Z7831 u119 119),Z2663,Z2663⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z5245,Z883,Z883⟩,⟨(R (R u38 Z1948 38) u46 46),Z6804,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4335 u91 91) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5502 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2215,Z7024,Z2215,Z2215⟩,Z3388⟩,⟨⟨(R u76 Z577 76),Z4643,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1530 126),Z5970,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2516 57),(R Z7589 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3613⟩,⟨⟨Z699,(R (R (R Z5075 u20 20) u84 84) u90 90),Z699,Z699⟩,⟨Z1706,Z6366,Z1706,Z1706⟩,(R u100 Z2706 100),Z3830⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4170 u20 20) u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z943,(R Z5327 u90 90),Z943,Z943⟩,⟨(R u71 Z2012 71),Z6889,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z369 71),(R Z4387 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5558 u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2320 u46 46),(R Z7217 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3452⟩,⟨⟨(R u76 Z593 76),(R (R Z4911 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1566,(R Z6062 u28 28),Z1566,Z1566⟩,⟨Z2572,Z7628,Z2572,Z2572⟩,Z3663⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u36 36),Z6434,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2849 u53 53) u56 56),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R Z5109 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1797 100),(R Z6538 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4183 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z969 u91 91),(R Z5342 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6894,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1223 120),Z5586,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2332,Z7258,Z2332,Z2332⟩,Z3469⟩,⟨⟨(R u76 Z598 76),(R (R Z4919 u20 20) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1579,Z6094,Z1579,Z1579⟩,⟨Z2582,Z7727,Z2582,Z2582⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4051 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z785 76),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1859 100),Z6610,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z297 u102 102),(R Z4258 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1082,(R Z5391 u90 90),Z1082,Z1082⟩,⟨Z2145,Z6929,Z2145,Z2145⟩,Z3318⟩,⟨⟨Z450,Z4467,Z450,Z450⟩,⟨Z1296,Z5762,Z1296,Z1296⟩,⟨(R u48 Z2404 48),Z7340,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3525⟩,⟨⟨Z644,Z4985,Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6194 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7781 u119 119),Z2635,Z2635⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R Z5206 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u102 102),(R Z6698 u119 119),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z326 71),(R Z4308 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),(R Z5465 u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2193,(R Z6993 u28 28),Z2193,Z2193⟩,Z3355⟩,⟨⟨Z509,(R Z4599 u107 107),Z509,Z509⟩,⟨(R Z1470 u30 30),Z5823,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2459 48),(R Z7491 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3575⟩,⟨⟨Z683,(R (R (R Z5057 u20 20) u84 84) u90 90),Z683,Z683⟩,⟨Z1659,(R Z6310 u28 28),Z1659,Z1659⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4150 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z5276,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z6841 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071⟩,⟨⟨(R u7 Z342 7),(R Z4346 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5515,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2254 48),Z7050,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3422⟩,⟨⟨(R u76 Z582 76),Z4687,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1546 126),Z5998,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R Z7594 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨Z704,(R (R (R Z5083 u20 20) u84 84) u90 90),Z704,Z704⟩,⟨(R Z1736 u36 36),Z6386,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R Z5117 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1847 100),(R Z6554 u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4188 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5350 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4430,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5615,Z1235,Z1235⟩,⟨(R Z2342 u125 125),Z7275,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3495⟩,⟨⟨Z620,(R (R Z4943 u90 90) u107 107),Z620,Z620⟩,⟨Z1588,(R Z6130 u28 28),Z1588,Z1588⟩,⟨(R Z2607 u118 118),(R Z7739 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4062 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z796 76),(R (R Z5166 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1863 100),(R Z6626 u119 119),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z306 7),(R Z4264 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1092,(R Z5406 u90 90),Z1092,Z1092⟩,⟨(R Z2161 u46 46),Z6959,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3323⟩,⟨⟨(R Z461 u12 12),Z4558,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5774,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u48 Z2409 48),Z7392,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3545⟩,⟨⟨Z651,Z5015,Z651,Z651⟩,⟨Z1633,Z6214,Z1633,Z1633⟩,⟨Z2647,Z7791,Z2647,Z2647⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4123 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z5220 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1930 38),Z6713,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z330 71),(R Z4314 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),(R (R Z5476 u91 91) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2202,(R Z6999 u28 28),Z2202,Z2202⟩,Z3373⟩,⟨⟨(R Z518 u12 12),(R Z4616 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1485,Z5856,Z1485,Z1485⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7555,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3591⟩,⟨⟨Z689,(R (R (R Z5064 u20 20) u84 84) u107 107),Z689,Z689⟩,⟨(R u1 Z1672 1),Z6334,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2694,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),Z5301,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z6878,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4366 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5545,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2284 76),Z7149,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3428⟩,⟨⟨(R u76 Z586 76),Z4730,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1557,Z6029,Z1557,Z1557⟩,⟨(R u121 Z2548 121),Z7601,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1752 100),(R Z6409 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u62 Z2790 62),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z761,(R (R Z5122 u20 20) u84 84),Z761,Z761⟩,⟨(R u100 Z1851 100),(R Z6562 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u38 Z262 38),Z4213,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u117 Z1058 117),(R Z5377 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2097 57),Z6908,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4438,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z5630,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2347 u125 125),Z7290,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩,⟨⟨Z628,(R Z4950 u90 90),Z628,Z628⟩,⟨(R Z1600 u91 91),Z6150,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2613,(R Z7751 u28 28),Z2613,Z2613⟩,Z3722⟩⟩,⟨⟨⟨Z35,Z4071,Z35,Z35⟩,⟨(R u1 Z814 1),(R (R Z5178 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1867 100),Z6654,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4279 u90 90) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1102 u30 30),(R Z5425 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2177,Z6973,Z2177,Z2177⟩,Z3327⟩,⟨⟨(R u76 Z470 76),Z4582,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1364 u28 28),(R Z5790 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2441,Z7420,Z2441,Z2441⟩,Z3563⟩,⟨⟨Z657,(R Z5024 u107 107),Z657,Z657⟩,⟨Z1640,Z6238,Z1640,Z1640⟩,⟨(R Z2660 u119 119),Z7827,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z871,Z5237,Z871,Z871⟩,⟨(R u38 Z1940 38),Z6757,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u57 Z3031 57)⟩,⟨⟨Z334,(R Z4330 u91 91),Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5486 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z7016,Z2210,Z2210⟩,Z3384⟩,⟨⟨(R u76 Z573 76),Z4627,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1497 u125 125),Z5958,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z7568 u28 28),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3609⟩,⟨⟨Z693,(R (R Z5072 u20 20) u84 84),Z693,Z693⟩,⟨(R u65 Z1698 65),Z6354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u100 Z2700 100),Z3823⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4166 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z938 u20 20),(R (R Z5319 u90 90) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1997 7),Z6886,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u71 Z366 71),Z4382,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R Z5553 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2316 u46 46),(R Z7178 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3445⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1562,Z6043,Z1562,Z1562⟩,⟨Z2563,Z7614,Z2563,Z2563⟩,Z3649⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,(R (R Z2846 u53 53) u56 56),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3919,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z773 48),(R (R Z5151 u20 20) u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u100 Z1855 100),Z6582,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u57 Z2946 57)⟩,⟨⟨Z290,Z4247,Z290,Z290⟩,⟨Z1070,(R (R Z5384 u90 90) u107 107),Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4461,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),(R Z5755 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7322 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3519⟩,⟨⟨Z635,Z4971,Z635,Z635⟩,⟨(R Z1604 u91 91),Z6178,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2623,Z7773,Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),(R (R Z5186 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,Z6678,Z1871,Z1871⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z321 71),(R Z4291 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,(R Z5437 u91 91),Z1107,Z1107⟩,⟨Z2186,Z6979,Z2186,Z2186⟩,Z3341⟩,⟨⟨Z484,Z4587,Z484,Z484⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5806 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2450 u107 107) u112 112),Z7459,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3569⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5042,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1654 u128 128),Z6274,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2664 u119 119),(R Z7852 u119 119),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4134 u20 20) u84 84),Z88,Z88⟩,⟨Z884,(R Z5268 u107 107),Z884,Z884⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6808 u28 28),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4336 u91 91) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5508 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z7025,Z2242,Z2242⟩,Z3390⟩,⟨⟨(R u76 Z578 76),Z4646,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1535 126),Z5971,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2521 57),(R Z7590 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3614⟩,⟨⟨Z700,(R (R (R Z5078 u20 20) u84 84) u90 90),Z700,Z700⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,(R u120 (R u100 Z2709 100) 120),Z3833⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4171 u20 20) u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5332 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),Z6890,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z370 71),Z4390,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,Z5560,Z1210,Z1210⟩,⟨Z2323,Z7224,Z2323,Z2323⟩,Z3454⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1569,(R Z6063 u28 28),Z1569,Z1569⟩,⟨Z2573,Z7630,Z2573,Z2573⟩,Z3670⟩,⟨⟨(R u71 Z733 71),(R (R Z5102 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1788 u36 36),Z6438,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2850 u56 56),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28243 ok28243)
