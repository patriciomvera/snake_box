import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s34770 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102258474123275) (lf 7453277327278972731424) (lf 90117)) (node (lf 1333122667527847972) (lf 1053947873035026484) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15772377291) (lf 1130514567211335702) (lf 15772377291) (lf 15772377291)) (node (lf 2040053) (lf 8560172030501967134728) (lf 2040053) (lf 2040053))) (node (node (lf 1122438) (lf 9060401224) (lf 882806693175001126) (lf 1122438)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 5973401625) (lf 134702523793446) (lf 5973401625) (lf 5973401625)) (node (lf 3162383) (lf 7305703363693911605260) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 125351036878872) (lf 7969885260326791331908) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1117019159478976584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 1130534361507938372) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 8560054943508725055508) (lf 3408193) (lf 3408193))) (node (node (lf 270361) (lf 7084387488397454164012) (lf 270361) (lf 270361)) (node (lf 106115557105825) (lf 1130514566271811592) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030211084331) (lf 828747002958528520) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408249) (lf 999900282413105174) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597575) (lf 126453166161972) (lf 8560181050895361425440) (lf 1597575)) (node (lf 102815948431523) (lf 14227767348) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1130514567479771162) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 6124985642184786214924) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 253969) (lf 119852807929867) (lf 8781559997477323096102) (lf 253969)) (node (lf 3288702993) (lf 1053944574500208698) (lf 3288702993) (lf 3288702993)) (node (lf 2031833) (lf 1130534359494672422) (lf 2031833) (lf 2031833)) (node (lf 3195163) (lf 6493929535256949604372) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421438472) (lf 1053944574500093976) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 103916399648939) (lf 14630469718) (lf 103916399648939) (lf 103916399648939)) (node (lf 128108474425541) (lf 1130531064315183192) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 7969885233938512265236) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 1026915279751938092) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 134702523580428) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999)) (node (lf 9059893259) (lf 6125039693076896153626) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 2483200005) (lf 981884780365135883) (lf 828759099465662500) (lf 2483200005)) (node (lf 59926403964941) (lf 1117021358502264884) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486623764) (lf 1103492970118201376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056411) (lf 8559964867118130970636) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 14630469639) (lf 7453340386469849055280) (lf 1204243)) (node (lf 12550824083) (lf 128655343566906) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 1103490772168654896) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 8559982885914686996500) (lf 3195179) (lf 3195179))) (node (node (lf 2214813709) (lf 1053958868151468056) (lf 2214813709) (lf 2214813709)) (node (lf 34638576148527) (lf 126459138850916) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608643271) (lf 8190984947447971807240) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473755) (lf 6272613643467817746454) (lf 3473755) (lf 3473755))) (node (node (lf 94569074278532) (lf 119858310889516) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834058006599) (lf 1130491477332590612) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007735) (lf 7453232278088559411208) (lf 1007735) (lf 1007735)) (node (lf 9328836632) (lf 828755800259641370) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 319495) (lf 1035930177937129530) (lf 8191246171619522560036) (lf 319495)) (node (lf 103915728511117) (lf 105565330604086) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 1130507971080994852) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 7305631306099873546252) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 16644137080) (lf 909834889216999492) (lf 46732801155093)) (node (lf 105015777091751) (lf 136352327729216) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967062686) (lf 138004280049768) (lf 14967062686) (lf 14967062686)) (node (lf 3522869) (lf 7453223277486374420500) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 819749693805723692) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299262110) (lf 1103472077786349576) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273498697) (lf 6051207670890045292552) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 6494001593950499291158) (lf 3457383) (lf 3457383))) (node (node (lf 127005875364007) (lf 1053942375476805684) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1103503964429336596) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056439) (lf 7969786148149640167432) (lf 2056439) (lf 2056439)) (node (lf 837764098019508268) (lf 7231862355198526914592) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 286739) (lf 4832264203) (lf 909828290536620064) (lf 286739)) (node (lf 32438747504683) (lf 5771952180) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663117) (lf 1130534358420930582) (lf 1663117) (lf 1663117)) (node (lf 8121147495) (lf 8560181037701221892104) (lf 8121147495) (lf 8121147495))) (node (node (lf 352267) (lf 589835) (lf 999900283486847014) (lf 352267)) (node (lf 12819243183) (lf 9150639002936354357302) (lf 12819243183) (lf 12819243183)) (node (lf 8120901717) (lf 1130511269750145062) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 7453340366678639755276) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 426008) (lf 8560289157077627813956) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1035944469373567060) (lf 136352328261814) (lf 136352328261814)) (node (lf 8634112179769926238370) (lf 1103509465343000646) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 7453277320681902964756) (lf 3547567) (lf 3547567))) (node (node (lf 1319070) (lf 8412553061706957799468) (lf 1319070) (lf 1319070)) (node (lf 869299194036617376) (lf 1103509461182251016) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076604459) (lf 8191047997842755108872) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 7305793441184017317910) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 136348770959412) (lf 8191327234213792120864) (lf 1335443)) (node (lf 129205167055019) (lf 136347495612468) (lf 129205167055019) (lf 129205167055019)) (node (lf 5839167571) (lf 1130531060154433562) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456441) (lf 7010429357724455305228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302667) (lf 126452897726550) (lf 7453277332776530870314) (lf 1302667)) (node (lf 11879702701) (lf 116560715481146) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 1103489672254357546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 7453160227091591118868) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 1035933474257109016) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 15301640278) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099005867797004484) (lf 1103512766159634536) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293515) (lf 8560262109091584475156) (lf 3293515) (lf 3293515))) (node (node (lf 15235080355) (lf 11543314476) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 1103490769752735756) (lf 55531042054213) (lf 55531042054213)) (node (lf 1648378493627121710) (lf 7231862342004387381256) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 9328558104) (lf 7231844337501482516506) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 11074084997) (lf 1053942377691824182) (lf 7969786163542802956324) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 837769591081353270) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510599237843) (lf 1130525562998865952) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056413) (lf 828747003226963980) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 15301959780) (lf 7453376415266868084784) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1035933474257174592) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810645) (lf 1103500667773452336) (lf 1810645) (lf 1810645)) (node (lf 3326251) (lf 6272613642368306118676) (lf 3326251) (lf 3326251))) (node (node (lf 156132798840844) (lf 126450683002904) (lf 156132798840844) (lf 156132798840844)) (node (lf 11732417495893667069982) (lf 136354877866086) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805324288199) (lf 6124985639985762959368) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 126455380754476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1103473178103300116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007715) (lf 8781397851398063046664) (lf 1007715) (lf 1007715)) (node (lf 125353654517784) (lf 891813891624452122) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 1368199) (lf 1116994970222805003) (lf 8560262117887677497380) (lf 1368199)) (node (lf 846773498580123788) (lf 12214403126) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 65427317907527) (lf 1130512369127571492) (lf 65427317907527) (lf 65427317907527)) (node (lf 3514795) (lf 6493992581253686394892) (lf 3514795) (lf 3514795))) (node (node (lf 14228299922) (lf 864785690750451736) (lf 1071964475802632260) (lf 14228299922)) (node (lf 135802102669479) (lf 125351037157448) (lf 135802102669479) (lf 135802102669479)) (node (lf 23623090208) (lf 1130514569895690302) (lf 23623090208) (lf 23623090208)) (node (lf 3359035) (lf 8781388850795878055956) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 94563771777068) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 1103475376321282056) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274569) (lf 828744803935240200) (lf 7047274569) (lf 7047274569)) (node (lf 3342701) (lf 7969741119849947774998) (lf 3342701) (lf 3342701))) (node (node (lf 1035927981531652230) (lf 102259413696564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745161) (lf 1130488178931875862) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056419) (lf 882806691161735176) (lf 2056419) (lf 2056419)) (node (lf 954857688062918700) (lf 8560027928508030550048) (lf 954857688062918700) (lf 954857688062918700))))) (node (node (node (node (lf 1106053) (lf 5771788299) (lf 1071957877122252832) (lf 1106053)) (node (lf 58827831894059) (lf 128649974579252) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810629) (lf 1130496975293464602) (lf 1810629) (lf 1810629)) (node (lf 7986798647) (lf 8781559980984648679432) (lf 7986798647) (lf 7986798647))) (node (node (lf 1400971) (lf 1026937272601968724) (lf 7969876236634862157862) (lf 1400971)) (node (lf 16040452267) (lf 8043645209526441345082) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 1103492970520854566) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 8781559983183671934988) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 1026920777309929496) (lf 8560289158177139441734) (lf 18143619768329)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 1103500669518282826) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162439) (lf 855785094202769428) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 7822284272944942678060) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 1130484879725854732) (lf 5033730115) (lf 5033730115)) (node (lf 1126030764498763978) (lf 828750301493461000) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3375485) (lf 7969903249436533407766) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1089541) (lf 1138740) (lf 828753601907441700) (lf 1089541)) (node (lf 8633913991695816810634) (lf 1117012562409111604) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916739) (lf 1130496975696117792) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933496) (lf 7969660049559096819724) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433759) (lf 704523) (lf 855785096081817648) (lf 1433759)) (node (lf 1466419) (lf 8486484160886587736122) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 1130514568553513002) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522845) (lf 6125012668180596998164) (lf 3522845) (lf 3522845))) (node (node (lf 120409073901723) (lf 116553870278680) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227823600260169882) (lf 9150612001129799385178) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 6125012669280108625942) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 1130525561656688652) (lf 15369543875) (lf 15369543875)) (node (lf 16040943791) (lf 8191093033839028895752) (lf 16040943791) (lf 16040943791)) (node (lf 105557411430411) (lf 8560009910810986151962) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 13221601413) (lf 102263910105146) (lf 891813892295540772) (lf 13221601413)) (node (lf 97318390292645) (lf 8633913996089433210934) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237781) (lf 1130494776941264932) (lf 121510599237781) (lf 121510599237781)) (node (lf 1810621) (lf 7969687071156861091852) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 15436144742) (lf 8560199074089963962416) (lf 12013723795)) (node (lf 34638307680279) (lf 116561118134336) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087583) (lf 1130534360165761072) (lf 6376087583) (lf 6376087583)) (node (lf 3522861) (lf 7231844334202947633172) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 1053962166686400536) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 138002266234954) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076870068535266394310) (lf 7305577260705321746440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 8560009908611962896406) (lf 3514795) (lf 3514795))) (node (node (lf 3691307043) (lf 837769590141796404) (lf 3691307043) (lf 3691307043)) (node (lf 126457193447558) (lf 138001058529300) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 7305676339897124077576) (lf 811059) (lf 811059)) (node (lf 136348502523928) (lf 8191210137324945391642) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1677860873) (lf 105562176553024) (lf 7453250308979743342630) (lf 1677860873)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 1130525563267301412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 8560027917512914272268) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 1035922479140667416) (lf 1044943977549987910) (lf 1237015)) (node (lf 100617327796375) (lf 1053962166686400584) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7231871355800711905300) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 11543150636) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 134702523547656) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032777) (lf 7453160220494521352200) (lf 8121032777) (lf 8121032777)) (node (lf 3342703) (lf 7231916392896497319958) (lf 3342703) (lf 3342703))) (node (node (lf 7046750245) (lf 1053944574500094004) (lf 7046750245) (lf 7046750245)) (node (lf 58829979639883) (lf 1130496975025029142) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763)) (node (lf 1053936879865249836) (lf 7453232291282698944544) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 1597573) (lf 125353386082356) (lf 8560172043696106668064) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1026937269984591924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120959836651660) (lf 1130507970409906202) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577781943) (lf 5534689831825006821388) (lf 16577781943) (lf 16577781943))) (node (node (lf 3020005381) (lf 1053958870366240852) (lf 8191246172719034187814) (lf 3020005381)) (node (lf 8781505959783715651750) (lf 105565599039546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16644776148) (lf 1130525563401519142) (lf 16644776148) (lf 16644776148)) (node (lf 3408153) (lf 5682272796012252938260) (lf 3408153) (lf 3408153))) (node (node (lf 48930482233365) (lf 102259413696536) (lf 48930482233365) (lf 48930482233365)) (node (lf 11585104751532957909018) (lf 9150639019429028773972) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 1130534361910591562) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 972878684514615316) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 8633941012189639344172) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1130493675819008012) (lf 14161584323) (lf 14161584323)) (node (lf 7315742821) (lf 7453205256490795139080) (lf 7315742821) (lf 7315742821)) (node (lf 3473789) (lf 8191327228716233981974) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630585349) (lf 954863182198259723) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 26941055131685) (lf 1117018059967332404) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 1130507970812559392) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007723) (lf 5903633720499123699724) (lf 1007723) (lf 1007723))) (node (node (lf 3288473613) (lf 1035947770391609434) (lf 972878686393663536) (lf 3288473613)) (node (lf 12550856883) (lf 8634103149472806371386) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 1130534359763107882) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 7231817312605183361044) (lf 3309863) (lf 3309863))) (node (node (lf 981886983952621706) (lf 589848) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105565801365676) (lf 126458467762266) (lf 105565801365676) (lf 105565801365676)) (node (lf 65428391780423) (lf 7010393326728413020168) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424599) (lf 7453178242589612261398) (lf 3424599) (lf 3424599))) (node (node (lf 6778429477) (lf 1116987273641639980) (lf 6778429477) (lf 6778429477)) (node (lf 15369543813) (lf 1103464382010146836) (lf 15369543813) (lf 15369543813)) (node (lf 16040927409) (lf 828753600028393480) (lf 16040927409) (lf 16040927409)) (node (lf 116553869885451) (lf 7453223280784909303834) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 7231862348606289805445) (lf 981886982408585274) (lf 1044936279626416164) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 1130500274499485732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 6272613637970259607564) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 15704580202) (lf 972881985465417790) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 8634103152771341254720) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827034) (lf 138002266783818) (lf 1827034) (lf 1827034)) (node (lf 3391797) (lf 8560009907512451268628) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 15301640216) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 1103464381204840456) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266164902) (lf 8559955857719852957704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 7231862349700968775702) (lf 3424613) (lf 3424613))) (node (node (lf 88859811120685952352403462) (lf 100061329932340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1103490770289606676) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056437) (lf 7010555456314998652936) (lf 2056437) (lf 2056437)) (node (lf 94567328546860) (lf 8781559990880253329434) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 9195012228) (lf 1035933476740448320) (lf 7453277330577507614758) (lf 9195012228)) (node (lf 3154468903) (lf 8486484158687564480566) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 1130534359360454692) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 7453232280287582666764) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546404981246148614) (lf 102258474123288) (lf 1044953873154637912) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 1053967664244621384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772459235) (lf 1103500669115629636) (lf 15772459235) (lf 15772459235)) (node (lf 3309887) (lf 8560036929110215540756) (lf 3309887) (lf 3309887))) (node (node (lf 8191210140627843104918) (lf 8043600165833586163756) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 1130511267736879112) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016101) (lf 5903651732698609958920) (lf 16712016101) (lf 16712016101)) (node (lf 3473779) (lf 8191147084731138834454) (lf 3473779) (lf 3473779))) (node (node (lf 3288637449) (lf 105558888153140) (lf 3288637449) (lf 3288637449)) (node (lf 12175328519692063694858) (lf 1130507970141470742) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 991349) (lf 7453340364479616499720) (lf 991349) (lf 991349)) (node (lf 11543830572) (lf 7305676353091263610912) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 548869) (lf 102263909990452) (lf 855785095008075808) (lf 548869)) (node (lf 1333122666856742920) (lf 1116998268757737524) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1053962173196812426) (lf 1130522263792844822) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007269) (lf 7453376393276635529224) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 119856096297032) (lf 891813892429758502) (lf 1138699)) (node (lf 7449600047) (lf 8634103147273783115830) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 101166210834470) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 7453277316283856453644) (lf 3211535) (lf 3211535))) (node (node (lf 86871553228934) (lf 126450682724376) (lf 8560181070686570725444) (lf 86871553228934)) (node (lf 9076653868811560468630) (lf 15435874376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 1130514570432561222) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 828759098391920660) (lf 3440961) (lf 3440961))) (node (node (lf 532513) (lf 837764093523214380) (lf 532513) (lf 532513)) (node (lf 106115288670369) (lf 1103500665089097736) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930564976683) (lf 7010456377123196321800) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424633) (lf 1044936278686892054) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 128652189450292) (lf 8191264183819008819232) (lf 1204363)) (node (lf 129204227498147) (lf 125351037157428) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 1130522264061280282) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 6272559594774731063308) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 385041) (lf 119856096297046) (lf 8191327237512327004198) (lf 385041)) (node (lf 4362477585) (lf 1116994970222919738) (lf 4362477585) (lf 4362477585)) (node (lf 16644776148) (lf 1130500274902138922) (lf 16644776148) (lf 16644776148)) (node (lf 3244315) (lf 828744804740546580) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 12482723864) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 1035953265466703958) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108474425509) (lf 1130534362850115672) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195211) (lf 8560181044298291658772) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 1035922479140896812) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 138001058463756) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833871) (lf 6272631650169745866760) (lf 61030076833871) (lf 61030076833871)) (node (lf 119856096296967) (lf 6272613645666841002010) (lf 119856096296967) (lf 119856096296967)))) (node (node (node (lf 4630683653) (lf 981884783653765174) (lf 7010555471708161441828) (lf 4630683653)) (node (lf 26941055082509) (lf 15704342580) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 1130514567882424352) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056379) (lf 6051225687487578062860) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 14630838362) (lf 7305793455477668479024) (lf 1543675923)) (node (lf 837769598262853778) (lf 136351925076026) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 1130512369932877872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 8781343814799604269076) (lf 3244331) (lf 3244331))) (node (node (lf 1812111373) (lf 1117009263874179096) (lf 1812111373) (lf 1812111373)) (node (lf 34638576148511) (lf 9150639028225121796196) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608643239) (lf 5534689829625983565832) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490139) (lf 6493974572352735019030) (lf 3490139) (lf 3490139))) (node (node (lf 125355869642914) (lf 8634103141776224976940) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687899719) (lf 1103472078591655956) (lf 56630687899719) (lf 56630687899719)) (node (lf 974947) (lf 7969741112153366380552) (lf 974947) (lf 974947)) (node (lf 119855827861528) (lf 7453250302382673575962) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 581639) (lf 1035930178205564986) (lf 8560181053094384680996) (lf 581639)) (node (lf 103915460010125) (lf 954863182198407222) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 1103489671851704356) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 7453205258689818394636) (lf 3416479) (lf 3416479))) (node (node (lf 5704687637) (lf 94561490010136) (lf 972885284000301124) (lf 5704687637)) (node (lf 105015777091735) (lf 116554004594760) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376071201) (lf 138004682702958) (lf 6376071201) (lf 6376071201)) (node (lf 3359031) (lf 7969732111551181389844) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 864785690750517292) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 1130493675550572552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274597) (lf 6124994647185017716744) (lf 7047274597) (lf 7047274597)) (node (lf 3359083) (lf 828753600967917590) (lf 3359083) (lf 3359083))) (node (node (lf 819750800901554310) (lf 1116992771199516724) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 1130525562193559572) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023651) (lf 8191147077034557440008) (lf 2023651) (lf 2023651)) (node (lf 864785690750451719) (lf 7305649331493499338784) (lf 864785690750451719) (lf 864785690750451719))))) (node (node (node (node (lf 548883) (lf 9328721972) (lf 972878685319921696) (lf 548883)) (node (lf 32438613270563) (lf 119852807815220) (lf 32438613270563) (lf 32438613270563)) (node (lf 14832722117) (lf 1130491477735243802) (lf 14832722117) (lf 14832722117)) (node (lf 8121147479) (lf 8781541966586139164680) (lf 8121147479) (lf 8121147479))) (node (node (lf 614411) (lf 1138760) (lf 1044936279760633894) (lf 614411)) (node (lf 16040468655) (lf 128655075131446) (lf 16040468655) (lf 16040468655)) (node (lf 5973385241) (lf 1103490771497566246) (lf 5973385241) (lf 5973385241)) (node (lf 3326223) (lf 7453376395475658784780) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768341) (lf 837769590141796376) (lf 8781560015069509140550) (lf 18143619768341)) (node (lf 16644513974) (lf 1053958868151484500) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 1130531063107223622) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 7969786154746709934100) (lf 3178821) (lf 3178821))) (node (node (lf 12886220958) (lf 8633913990591875072044) (lf 12886220958) (lf 12886220958)) (node (lf 869298094524989600) (lf 1130531058946473992) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 109412288176133265261609034) (lf 6051252706886319079432) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539321) (lf 7453367393773962166294) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 425991) (lf 8560262115688654241824) (lf 1597587)) (node (lf 129205167022243) (lf 704564) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107603027) (lf 1130534358689366042) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 7231790286609372577804) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433739) (lf 128652189450326) (lf 855785095679164458) (lf 1433739)) (node (lf 12953460911) (lf 981886979388653626) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 1130511270018580522) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 7969669061156398088212) (lf 3391773) (lf 3391773))) (node (node (lf 50031738740763) (lf 1053947873035026456) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 15435874390) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099005867797004452) (lf 1130534363923857512) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342667) (lf 8560289130689348747284) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 954857684774584364) (lf 12013887651) (lf 12013887651)) (node (lf 11953868501719538221060) (lf 1130512367516958732) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1648378493358686254) (lf 7305649318299359805448) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 100064886702104) (lf 7305631313796454940698) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 8560081973902582349860) (lf 13221568645)) (node (lf 90673421184014633310388236) (lf 7822257256844736544822) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311307530437) (lf 1130531060557086752) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 7231817308207136849932) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 1053968765970890854) (lf 7969885249331675054128) (lf 12013707411)) (node (lf 1387172460461588500) (lf 1116998268757803072) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 6493974571253223391252) (lf 3375405) (lf 3375405))) (node (node (lf 156132396138508) (lf 136347495612440) (lf 156132396138508) (lf 156132396138508)) (node (lf 11732412989545260630046) (lf 136355146301546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608413863) (lf 6493920521460625080328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408225) (lf 7453205264187376533526) (lf 3408225) (lf 3408225))) (node (node (lf 125355869642884) (lf 9150638997438796218412) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821735768226848774) (lf 1130494775867523092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007699) (lf 6494019600652427411464) (lf 1007699) (lf 1007699)) (node (lf 126452897726488) (lf 909828290133966874) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1630343) (lf 1116994971498381370) (lf 8560289139485441769508) (lf 1630343)) (node (lf 846771849111306380) (lf 8486457137089800208438) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 1103492970386636836) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 954857684640038936) (lf 909835988728627270) (lf 116558232961156)) (node (lf 135802102669463) (lf 128649974693960) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520355442720) (lf 1130525565012131902) (lf 193520355442720) (lf 193520355442720)) (node (lf 3391803) (lf 6272640663966070390804) (lf 3391803) (lf 3391803))) (node (node (lf 14966595743) (lf 1026915279751774252) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 1130496974085505032) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500738633) (lf 7010438362724686807048) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211631) (lf 8191102048734865047574) (lf 3211631) (lf 3211631))) (node (node (lf 8486322024707295297670) (lf 954865381221548084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098123534404) (lf 1130491477466808342) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2056403) (lf 891813890416492552) (lf 2056403) (lf 2056403)) (node (lf 954857688331354156) (lf 8781388857392947822624) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1138821) (lf 9328836660) (lf 7305766425083811184672) (lf 1138821)) (node (lf 58827831861283) (lf 136347495497780) (lf 58827831861283) (lf 58827831861283)) (node (lf 1613965) (lf 1130500273828397082) (lf 1613965) (lf 1613965)) (node (lf 7986667575) (lf 8191327221019652587528) (lf 7986667575) (lf 7986667575))) (node (node (lf 1663115) (lf 1035944471588290644) (lf 8560172046994641551398) (lf 1663115)) (node (lf 12819226791) (lf 8412580091001303466042) (lf 12819226791) (lf 12819226791)) (node (lf 8120901705) (lf 909818392448942118) (lf 8120901705) (lf 8120901705)) (node (lf 3277079) (lf 8191327223218675843084) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 1035927976698888216) (lf 8560289168072744091736) (lf 48930482233367)) (node (lf 34638576115739) (lf 9150611997831264501844) (lf 34638576115739) (lf 34638576115739)) (node (lf 59930430971941) (lf 1130525565817438282) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211591) (lf 882806691967041556) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 864785692227010604) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 1130485979237498892) (lf 5033746499) (lf 5033746499)) (node (lf 1126030764498763946) (lf 7010483398720960593928) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3391869) (lf 8191264178321450680342) (lf 3391869) (lf 3391869)))) (node (node (node (lf 872488965) (lf 837769590141796363) (lf 7305658340891777351716) (lf 872488965)) (node (lf 8633913990596238000266) (lf 14630469684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 1130500274231050272) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 8191020978444014092300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 95668115947654) (lf 1138774) (lf 882806693846089776) (lf 95668115947654)) (node (lf 3691421747) (lf 8634058113476532584506) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 1130525563669954602) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 6272586620770541846548) (lf 3211559) (lf 3211559))) (node (node (lf 120409073868947) (lf 5771952152) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559227) (lf 125358956118106) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616135) (lf 5903588682303826657288) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 828747003898052630) (lf 3490133) (lf 3490133))) (node (node (lf 6778298403) (lf 1026915279752052780) (lf 6778298403) (lf 6778298403)) (node (lf 125908377182403) (lf 1103509461450686476) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911023) (lf 8560027915313891016712) (lf 16040911023) (lf 16040911023)) (node (lf 105562444922904) (lf 6493992588950267789338) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 11074183301) (lf 954865381221548043) (lf 909828290805055524) (lf 11074183301)) (node (lf 103915728511147) (lf 9150422830154240180278) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307415701) (lf 1103475378200330276) (lf 119311307415701) (lf 119311307415701)) (node (lf 137455329837244) (lf 8559982881516640485388) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 14161207443) (lf 15435874315) (lf 8191327243009885143088) (lf 14161207443)) (node (lf 34638307581975) (lf 1116998268757917760) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054863) (lf 134702926594110) (lf 6376054863) (lf 6376054863)) (node (lf 3211569) (lf 7305631310497920057364) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 14630469656) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 1130480481410842632) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266394278) (lf 7453151213295266594824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539297) (lf 6125057705276382412822) (lf 3539297) (lf 3539297))) (node (node (lf 3691372583) (lf 864791188308672564) (lf 3691372583) (lf 3691372583)) (node (lf 15436669062) (lf 1103486372243030036) (lf 15436669062) (lf 15436669062)) (node (lf 679987) (lf 7453250292487068925960) (lf 679987) (lf 679987)) (node (lf 136347495104523) (lf 7453376403172240179226) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 4899086345) (lf 105557948629003) (lf 8560054953404329705510) (lf 4899086345)) (node (lf 3288719399) (lf 1026920777310191670) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 1103509463061299236) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 8781388846397831544844) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 1053936877918584856) (lf 1071965575314260038) (lf 47832447000599)) (node (lf 105015642742935) (lf 1117012562409111624) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 7305658332095684329492) (lf 3211583) (lf 3211583))) (node (node (lf 12819095703) (lf 7084369473998944649260) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 138001058430984) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257893) (lf 7969669054559328321544) (lf 15638257893) (lf 15638257893)) (node (lf 3482023) (lf 7305703369191469744150) (lf 3482023) (lf 3482023))) (node (node (lf 3288653833) (lf 12482723892) (lf 3288653833) (lf 3288653833)) (node (lf 58829979607107) (lf 1130500273559961622) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 1044936277747367944) (lf 1728691) (lf 1728691)) (node (lf 1053936877918584843) (lf 7969741125347505913888) (lf 1053936877918584843) (lf 1053936877918584843))))) (node (node (node (node (lf 1138823) (lf 125351036878859) (lf 7453376406470775062560) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 1035944469373550644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1130511268944838682) (lf 5302214727) (lf 5302214727)) (node (lf 136356019617974) (lf 5682263784414951669772) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 9887652990688889487364) (lf 14228185172) (lf 8560181054193896308774) (lf 9887652990688889487364)) (node (lf 1450033) (lf 954865381221662778) (lf 1450033) (lf 1450033)) (node (lf 1777876) (lf 1103509463195516966) (lf 1777876) (lf 1777876)) (node (lf 3424537) (lf 5903633724897170210836) (lf 3424537) (lf 3424537))) (node (node (lf 48929945329673) (lf 954865381221548056) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104749883086422042) (lf 128657088397396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678058756990325784612) (lf 1103503968992739416) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342663) (lf 1044936278552674324) (lf 3342663) (lf 3342663))) (node (node (lf 6644129827) (lf 105564659515436) (lf 6644129827) (lf 6644129827)) (node (lf 15235326147) (lf 1130494775330652172) (lf 15235326147) (lf 15235326147)) (node (lf 7315742765) (lf 7969714090555602108424) (lf 7315742765) (lf 7315742765)) (node (lf 3506557) (lf 8560262110191096102934) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409392645) (lf 954863185889493046) (lf 6494019616045590200356) (lf 1409392645)) (node (lf 26941055131661) (lf 15301640244) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1130511269347491872) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 6051207673089068548108) (lf 1007707) (lf 1007707))) (node (node (lf 2214731785) (lf 1053962166686400523) (lf 999900284157935664) (lf 2214731785)) (node (lf 12282388643) (lf 125356808634426) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 138001058758704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408169) (lf 7305604288900155785236) (lf 3408169) (lf 3408169))) (node (node (lf 981886983751221386) (lf 116554004594712) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 128657491050586) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7305541231908302716936) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 8191048005539336503318) (lf 3359067) (lf 3359067))) (node (node (lf 55528894341157) (lf 11543429164) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 1130485979774369812) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958065) (lf 7010510420318724866056) (lf 1958065) (lf 1958065)) (node (lf 116557561364504) (lf 828753601236353050) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1105927) (lf 981886979388424203) (lf 1071957877390688292) (lf 1105927)) (node (lf 103915460059277) (lf 8486367065097252634678) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002017000365523092) (lf 134702523777060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 6493974566855176880140) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 15704342539) (lf 1044939579503476798) (lf 1220629)) (node (lf 11437512784544503578646) (lf 125357211287616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967062686) (lf 134704671424600) (lf 14967062686) (lf 14967062686)) (node (lf 3424565) (lf 8781370836397368541204) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 15435874328) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 1130485978969063432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076870067985174806694) (lf 8781316786604770230280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 7453223278585886048278) (lf 3457381) (lf 3457381))) (node (node (lf 100617059360931) (lf 981884780365135924) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 1130512368053829652) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 7231916385199915925512) (lf 2007267) (lf 2007267)) (node (lf 819749699509993516) (lf 8191327230915257237530) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 9195012228) (lf 1116998268757737483) (lf 7969786164642314584102) (lf 9195012228)) (node (lf 4228243499) (lf 8634058111277509328950) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 1130496976098770982) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 828755799320117260) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279848181766) (lf 105557411659800) (lf 1071975470918910040) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 1117018059967332424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789635) (lf 1130525565414785092) (lf 15369789635) (lf 15369789635)) (node (lf 3326271) (lf 8781397857995132813332) (lf 3326271) (lf 3326271))) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 891787500862357512) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093924) (lf 6051225685288554807304) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539315) (lf 882806692101259286) (lf 3539315) (lf 3539315))) (node (node (lf 7046832165) (lf 981890277923356724) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385788735498) (lf 1103489670912180246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 8191210127429340741640) (lf 958565) (lf 958565)) (node (lf 11543085067) (lf 7453250305681208459296) (lf 11543085067) (lf 11543085067)))))) (node (node (node (node (node (lf 155659) (lf 105557411659787) (lf 882806692772347936) (lf 155659)) (node (lf 1333122667527831560) (lf 12885426228) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1663173) (lf 1130525562327777302) (lf 1663173) (lf 1663173)) (node (lf 2007253) (lf 7969885227341442498568) (lf 2007253) (lf 2007253))) (node (node (lf 106507) (lf 136348770959432) (lf 909828290939273254) (lf 106507)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (node (lf 48934106505241) (lf 138001058676774) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 909828289194442764) (lf 3244303) (lf 3244303))) (node (node (lf 100065692762246) (lf 128649974415384) (lf 8560262135479863541828) (lf 100065692762246)) (node (lf 136902151184567) (lf 15704342600) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442819) (lf 1103500669249847366) (lf 15772442819) (lf 15772442819)) (node (lf 3506497) (lf 7231916391796985692180) (lf 3506497) (lf 3506497))) (node (node (lf 4362346521) (lf 7822257251347178405932) (lf 4362346521) (lf 4362346521)) (node (lf 869299194305118384) (lf 1130522262853320712) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801099) (lf 7305604282303086018568) (lf 61030076801099) (lf 61030076801099)) (node (lf 3449251) (lf 7453340372176197894166) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 136348502523956) (lf 8560199065293870940192) (lf 1335435)) (node (lf 129205167038635) (lf 126450683002932) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 999883787524096026) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988130267224) (lf 6493920523659648335884) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 253963) (lf 125353386082390) (lf 8560262118987189125158) (lf 253963)) (node (lf 11215908654132681342992) (lf 12482838586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 138001058709546) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7010438369321756573716) (lf 3277083) (lf 3277083))) (node (node (lf 3959644179) (lf 105558888153112) (lf 3959644179) (lf 3959644179)) (node (lf 103916399583387) (lf 1053967664244621398) (lf 103916399583387) (lf 103916399583387)) (node (lf 125909316706469) (lf 1130531064717836382) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 8560199058696801173524) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 1053936877918814252) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1130507969470382092) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833839) (lf 6493992579054663139336) (lf 61030076833839) (lf 61030076833839)) (node (lf 94560952975371) (lf 6493974574551758274586) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 9463472261) (lf 1026920779927552054) (lf 7305703376888051138596) (lf 9463472261)) (node (lf 59926672416781) (lf 16643981364) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308434414017740820) (lf 1103500666699710496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007725) (lf 6125012663782550487052) (lf 1007725) (lf 1007725))) (node (node (lf 1812127763) (lf 14630469643) (lf 7969876242132420296752) (lf 1812127763)) (node (lf 1387172460461703204) (lf 105558888218688) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853205) (lf 1103492971191943216) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 6051252713483388846100) (lf 3260715) (lf 3260715))) (node (node (lf 2214764557) (lf 14227767320) (lf 2214764557) (lf 2214764557)) (node (lf 96111964126363120197550110) (lf 128658162139236) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777095) (lf 5682263782215928414216) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539291) (lf 828750302432985110) (lf 3539291) (lf 3539291))) (node (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630151012419) (lf 738671711003901972) (lf 56630151012419) (lf 56630151012419)) (node (lf 974931) (lf 8191102041038283653128) (lf 974931) (lf 974931)) (node (lf 119852807421963) (lf 7453277323980437848090) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 1122439) (lf 1053944574500093963) (lf 8560199067492894195748) (lf 1122439)) (node (lf 846773498580123812) (lf 1035927976699035702) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641470535) (lf 1130511269615927332) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 7969714092754625363980) (lf 3449251) (lf 3449251))) (node (node (lf 10000416900) (lf 819749693805658136) (lf 999906881764573252) (lf 10000416900)) (node (lf 135802505339063) (lf 1053958868151468104) (lf 135802505339063) (lf 135802505339063)) (node (lf 23623090264) (lf 1130511271360757822) (lf 23623090264) (lf 23623090264)) (node (lf 3408183) (lf 8191093040436098662420) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 94562832252972) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 747672312786239496) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500755017) (lf 6272568599774962565128) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391851) (lf 7231871356900223533078) (lf 3391851) (lf 3391851))) (node (node (lf 1035923583015338118) (lf 12214255668) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 1103509461987557396) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 8560081958509419560968) (lf 2023635) (lf 2023635)) (node (lf 864785695515344940) (lf 7453223284083444187168) (lf 864785695515344940) (lf 864785695515344940))))) (node (node (node (node (lf 548899) (lf 116553870114827) (lf 999900283084193824) (lf 548899)) (node (lf 58826892337187) (lf 125351037042740) (lf 58826892337187) (lf 58826892337187)) (node (lf 13624713357) (lf 1130493676758532122) (lf 13624713357) (lf 13624713357)) (node (lf 8121147447) (lf 8191264170624869285896) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 116557561380948) (lf 1071957877524906022) (lf 1155211)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 1130512369261789222) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 7969903243938975268876) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 864791188308672536) (lf 8191327255104513048646) (lf 13745439023113)) (node (lf 136352328261814) (lf 1117009263874195540) (lf 136352328261814) (lf 136352328261814)) (node (lf 59930162520133) (lf 1103512763877933126) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195205) (lf 8560081965106489327636) (lf 3195205) (lf 3195205))) (node (node (lf 12886220958) (lf 102266124582956) (lf 12886220958) (lf 12886220958)) (node (lf 1597507) (lf 1130534357481406472) (lf 1597507) (lf 1597507)) (node (lf 109412288167125515646877738) (lf 6125039683181291503624) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3187075) (lf 8560172038198548529174) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 1105972) (lf 8560289137286418513952) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1026940568519524404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 1130493677161185312) (lf 6107619411) (lf 6107619411)) (node (lf 136904835801273) (lf 7305577262904345001996) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302663) (lf 136348502523990) (lf 909828291207708714) (lf 1302663)) (node (lf 12953460909) (lf 1026922976333447226) (lf 12953460909) (lf 12953460909)) (node (lf 12765696389844703002698) (lf 1103490771766001706) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440925) (lf 8559964871516177481748) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 1116998268757737496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150619963546) (lf 15704342614) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099004218327990436) (lf 5460866824533992112136) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375445) (lf 8781695095570539806740) (lf 3375445) (lf 3375445))) (node (node (lf 15235113123) (lf 8634031084182186917932) (lf 15235113123) (lf 15235113123)) (node (lf 11953940559313576148996) (lf 1130514566540247052) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503516619794991923246) (lf 7453223270889304653832) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 102258473893899) (lf 7453205266386399789082) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 10000375941) (lf 12214951990) (lf 855785095276511268) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 8043618185729653817398) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530389) (lf 1130534359092019232) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 7305604284502109274124) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 8191246178216592326704) (lf 14161191059)) (node (lf 1499191) (lf 12885491776) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 1103509463866605616) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 828750302298767380) (lf 3391789) (lf 3391789))) (node (node (lf 156132798791692) (lf 704536) (lf 156132798791692) (lf 156132798791692)) (node (lf 106115691405495) (lf 137999850315814) (lf 106115691405495) (lf 106115691405495)) (node (lf 127008828350631) (lf 828743704423596040) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 7969714098252183502870) (lf 3440993) (lf 3440993))) (node (node (lf 1368103) (lf 128654404042796) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1130500273425743892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007667) (lf 828755799051681800) (lf 1007667) (lf 1007667)) (node (lf 126453166161944) (lf 999900282681540634) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 1122313) (lf 12482723851) (lf 8781650068370359042084) (lf 1122313)) (node (lf 846773498580074636) (lf 8634031089679745056822) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65427317907479) (lf 1130514568150859812) (lf 65427317907479) (lf 65427317907479)) (node (lf 3383707) (lf 7453223273088327909388) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 981879282806915096) (lf 972886383511928902) (lf 116558232961156)) (node (lf 105015642841255) (lf 136347495612488) (lf 105015642841255) (lf 105015642841255)) (node (lf 23623041056) (lf 1103509464806129726) (lf 23623041056) (lf 23623041056)) (node (lf 3440955) (lf 6494001592850987663380) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 1053936877918650412) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 1103478674856214536) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032805) (lf 7231799291609604079624) (lf 8121032805) (lf 8121032805)) (node (lf 3285391) (lf 828755799991205910) (lf 3285391) (lf 3285391))) (node (node (lf 3288653861) (lf 1026922976333217844) (lf 3288653861) (lf 3288653861)) (node (lf 12101532535098123517960) (lf 1130493676490096662) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2056371) (lf 909828288926007304) (lf 2056371) (lf 2056371)) (node (lf 94567328825388) (lf 828753601639006240) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 1204357) (lf 119852807651339) (lf 7453340377673756033056) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 589876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1810573) (lf 134702523695130) (lf 1810573) (lf 1810573)) (node (lf 16712130791) (lf 8560262102494514708488) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 1035944471856726100) (lf 7453376409769309945894) (lf 1155085)) (node (lf 16040452263) (lf 8486367067296275890234) (lf 16040452263) (lf 16040452263)) (node (lf 5973286937) (lf 1130514568285077542) (lf 5973286937) (lf 5973286937)) (node (lf 3293463) (lf 8560262104693537964044) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 1053942375476805656) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 125358553464916) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 1103509465611436106) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 891813891221798932) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1130488178260787212) (lf 13356277955) (lf 13356277955)) (node (lf 1126030764498567338) (lf 7231844327605877866504) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3416479) (lf 8560199059796312801302) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 837769595577647158) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 1035953265466703924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569923) (lf 134702523744288) (lf 14698569923) (lf 14698569923)) (node (lf 1121530463204868280) (lf 8559955859918876213260) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1140957193) (lf 1026940568519524363) (lf 891813893100847152) (lf 1140957193)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 1103509463463952426) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 6493947549655459119124) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 125351037042712) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685107373) (lf 8634112174264247173210) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 6493884492663606050824) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 7010456384819777716246) (lf 3539285) (lf 3539285))) (node (node (lf 3557138469) (lf 1035922479141011500) (lf 3557138469) (lf 3557138469)) (node (lf 15369674949) (lf 1130531059214909452) (lf 15369674949) (lf 15369674949)) (node (lf 131407344877742) (lf 6272640657369000624136) (lf 131407344877742) (lf 131407344877742)) (node (lf 9060286488) (lf 828752501724708890) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 13221666949) (lf 954865384912748602) (lf 972878685588357156) (lf 13221666949)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406084) (lf 1130496975964553252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 6051252709085342334988) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 15436177510) (lf 891817192172601406) (lf 12013756563)) (node (lf 65425170161703) (lf 12885606464) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909938767) (lf 138001461477438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 7453205263087864905748) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 1035953265466703896) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 1103463281693196296) (lf 106115691372703) (lf 106115691372703)) (node (lf 8781695141208057757862) (lf 7969660047360073564168) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 6493992586751244533782) (lf 3375461) (lf 3375461))) (node (node (lf 6912598055) (lf 100060390408244) (lf 6912598055) (lf 6912598055)) (node (lf 126457193447558) (lf 1130507970007253012) (lf 126457193447558) (lf 126457193447558)) (node (lf 111830139851395718072385586) (lf 8560054936911655288840) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1105944) (lf 8191264180520473935898) (lf 1105944) (lf 1105944)))) (node (node (node (lf 4899151881) (lf 105562176667712) (lf 828759099599880230) (lf 4899151881)) (node (lf 4228259887) (lf 1035927976699150390) (lf 4228259887) (lf 4228259887)) (node (lf 5973401685) (lf 1130531060825522212) (lf 5973401685) (lf 5973401685)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 84022336846697872777953286) (lf 11543085080) (lf 1044946176573243466) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 14630469704) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181492323) (lf 1130512371275055172) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7453232284685629177876) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 819749695013699628) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 1130507969201946632) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835916005) (lf 8191029983444245594120) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359091) (lf 7453277321781414592534) (lf 3359091) (lf 3359091))) (node (node (lf 7046832167) (lf 105557948629044) (lf 7046832167) (lf 7046832167)) (node (lf 12175256455500754599946) (lf 134702523662358) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224480056518695862450) (lf 1071957875511640072) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1053936880133685292) (lf 8191102054232423186464) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 1204359) (lf 125353654517812) (lf 7969885240535582031904) (lf 1204359)) (node (lf 102816082665643) (lf 1053958868151468084) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1130512368456482842) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 5903624713299868942348) (lf 2039929) (lf 2039929))) (node (node (lf 11610988677) (lf 14227767307) (lf 8191264187117543702566) (lf 11610988677)) (node (lf 4362477615) (lf 102260353335354) (lf 4362477615) (lf 4362477615)) (node (lf 16644776148) (lf 1130531060959739942) (lf 16644776148) (lf 16644776148)) (node (lf 3490073) (lf 6124994653782087483412) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233353) (lf 981886979388424216) (lf 48930482233353) (lf 48930482233353)) (node (lf 105016045559979) (lf 136353669906516) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076771388835266596) (lf 1130525566756962392) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408201) (lf 7453340371076686266388) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 954857684640268332) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1130496974353940492) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 8191075019440519381000) (lf 7315693613) (lf 7315693613)) (node (lf 3539325) (lf 8560289131788860375062) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483134469) (lf 100064618528822) (lf 828755800930730020) (lf 2483134469)) (node (lf 59926672416811) (lf 1053968763756265524) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933972254741) (lf 1103490771094913056) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 7231799293808627335180) (lf 1007675) (lf 1007675))) (node (node (lf 3288473609) (lf 1053962168901124186) (lf 1044936280431722544) (lf 3288473609)) (node (lf 12282388627) (lf 8634112156672061128762) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 1130507971886301232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457321) (lf 7453178241490100633620) (lf 3457321) (lf 3457321))) (node (node (lf 8043618172539877081226) (lf 1026937269984591896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 136354072559706) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798886) (lf 7453115184498247565320) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 8559982887014198624278) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 8486484153190006341676) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 1130488178797658132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908913) (lf 7231871349203642138632) (lf 1908913) (lf 1908913)) (node (lf 9060401176) (lf 7305658335394219212826) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 73735) (lf 981886982677020730) (lf 7453340379872779288612) (lf 73735)) (node (lf 103915728511141) (lf 8633941017687197483062) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834291348) (lf 138001058660388) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293443) (lf 828750301761896460) (lf 3293443) (lf 3293443))) (node (node (lf 3556974613) (lf 15704612970) (lf 1071961177267748926) (lf 3556974613)) (node (lf 101717107957927) (lf 126456722931776) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967062686) (lf 138003608961118) (lf 14967062686) (lf 14967062686)) (node (lf 3473717) (lf 828752501322055700) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 15704342552) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327662) (lf 1130488177992351752) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1908841) (lf 5682272789415183171592) (lf 1908841) (lf 1908841)) (node (lf 3539301) (lf 7969732112650693017622) (lf 3539301) (lf 3539301))) (node (node (lf 127005338427555) (lf 1026920777309929524) (lf 127005338427555) (lf 127005338427555)) (node (lf 57730333745223) (lf 1130514567077117972) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007251) (lf 7305703361494888349704) (lf 2007251) (lf 2007251)) (node (lf 837764092583575559) (lf 6272631663363885400096) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 9195012228) (lf 1116998270033264704) (lf 8560081975002093977638) (lf 9195012228)) (node (lf 7449468971) (lf 9150566945342316298294) (lf 7449468971) (lf 7449468971)) (node (lf 5973401673) (lf 1130500274633703462) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 4832264216) (lf 1071984267011932264) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 15301640264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789603) (lf 1103509465208782916) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935))) (node (node (lf 270367) (lf 9150404810258172526636) (lf 270367) (lf 270367)) (node (lf 106115557171377) (lf 1130512367248523272) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 6125012661583527231496) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 909828289865531414) (lf 3252619) (lf 3252619))) (node (node (lf 7046733833) (lf 1026926274868150324) (lf 7046733833) (lf 7046733833)) (node (lf 14698504387) (lf 1130511268676403222) (lf 14698504387) (lf 14698504387)) (node (lf 958549) (lf 7305793433487435923464) (lf 958549) (lf 958549)) (node (lf 100059182432267) (lf 828759099197227040) (lf 100059182432267) (lf 100059182432267)))))) (node (node (node (node (node (lf 548875) (lf 105562444922932) (lf 891813892027105312) (lf 548875)) (node (lf 1400875) (lf 116553870278708) (lf 1400875) (lf 1400875)) (node (lf 1810635) (lf 1130531059885998102) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 8191246156226359771144) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 1105992) (lf 972878685722574886) (lf 221195)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (node (lf 5973385289) (lf 1130507971215212582) (lf 5973385289) (lf 5973385289)) (node (lf 3260687) (lf 1044936278015803404) (lf 3260687) (lf 3260687))) (node (node (lf 100066162565254) (lf 136347495333912) (lf 8781623064364780814404) (lf 100066162565254)) (node (lf 12886417590) (lf 16643981384) (lf 12886417590) (lf 12886417590)) (node (lf 15772442787) (lf 1130525565549002822) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 7305703368091958116372) (lf 3522881) (lf 3522881))) (node (node (lf 12886220958) (lf 8043618180232095678508) (lf 12886220958) (lf 12886220958)) (node (lf 869299194305052832) (lf 1130525561388253192) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61030076801067) (lf 7453178234893030866952) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473785) (lf 8191210135125922136086) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597579) (lf 136347495333899) (lf 8781559994178788212768) (lf 1597579)) (node (lf 102816082649251) (lf 128649974693940) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 1130525562596212762) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 828743704692031500) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 81605370723245044590002182) (lf 125353654517846) (lf 828759099868315690) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 8634031091878768312378) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905947) (lf 1130507971483648042) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 7231799298206673846292) (lf 3293467) (lf 3293467))) (node (node (lf 6107127827) (lf 1026926274868150296) (lf 6107127827) (lf 6107127827)) (node (lf 105015911211163) (lf 1117018059967332438) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 1130534363252768862) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260747) (lf 8191327227616722354196) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 1116987273641525292) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1130511268005314572) (lf 1613893) (lf 1613893)) (node (lf 13503516619794991923246) (lf 828752500516749320) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 94567328481304) (lf 828750302701420570) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 10000343173) (lf 1035927979182309430) (lf 7453277329477995986980) (lf 10000343173)) (node (lf 59926403915789) (lf 7084387493895012302902) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308436063486509076) (lf 1130522264463933472) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 208915397509228) (lf 6272586616372495335436) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10134659219) (lf 14630871130) (lf 8560172052492199690288) (lf 10134659219)) (node (lf 1387172460461703188) (lf 981890277923422272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810651) (lf 1130514568956166192) (lf 1810651) (lf 1810651)) (node (lf 3309867) (lf 6125039689778361270292) (lf 3309867) (lf 3309867))) (node (node (lf 156132798840852) (lf 125351037157400) (lf 156132798840852) (lf 156132798840852)) (node (lf 11732417495893935505438) (lf 136354743648356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407277777063) (lf 5903624711100845686792) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277151) (lf 7231844335302459260950) (lf 3277151) (lf 3277151))) (node (node (lf 125355399856260) (lf 125355869110316) (lf 125355399856260) (lf 125355399856260)) (node (lf 98530627489893313900199942) (lf 1130493676355878932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 8560036922513145774088) (lf 974899) (lf 974899)) (node (lf 119856096296984) (lf 882806692369694746) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1237127) (lf 1053944576715079738) (lf 8191327236412815376420) (lf 1237127)) (node (lf 792728653582860428) (lf 1116992771199664182) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470487) (lf 1103490771363348516) (lf 52232641470487) (lf 52232641470487)) (node (lf 3482023) (lf 8560009903114404757516) (lf 3482023) (lf 3482023))) (node (node (lf 116558232961156) (lf 837764092583575576) (lf 1044942878038360132) (lf 116558232961156)) (node (lf 101717107859607) (lf 14227767368) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520355442720) (lf 1130512370872401982) (lf 193520355442720) (lf 193520355442720)) (node (lf 3522871) (lf 8560027921910960783380) (lf 3522871) (lf 3522871))) (node (node (lf 10805829783) (lf 954857684640104492) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (node (lf 8121032807) (lf 6493929528659879837704) (lf 8121032807) (lf 8121032807)) (node (lf 3457387) (lf 7453232285785140805654) (lf 3457387) (lf 3457387))) (node (node (lf 1035927981061849222) (lf 864793387331960884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1130534358286712852) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 855785093397463048) (lf 2023603) (lf 2023603)) (node (lf 94562832187403) (lf 7969732118148251156512) (lf 94562832187403) (lf 94562832187403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561364532) (lf 1044936279357980704) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 126450682888244) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832722061) (lf 1130494776270176282) (lf 14832722061) (lf 14832722061)) (node (lf 7986798679) (lf 8560199052099731406856) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269899) (lf 1026937269984591883) (lf 7453340380972290916390) (lf 1269899)) (node (lf 12819226795) (lf 864793387868880954) (lf 12819226795) (lf 12819226795)) (node (lf 48933972287513) (lf 909818392046288934) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 8560199054298754662412) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 954863182198259736) (lf 8560262136579375169606) (lf 48929945346069)) (node (lf 16644571321) (lf 14227783764) (lf 16644571321) (lf 16644571321)) (node (lf 59930162520101) (lf 1130534361642156102) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342661) (lf 8781442893991406600212) (lf 3342661) (lf 3342661))) (node (node (lf 1573025) (lf 864785691287486508) (lf 1573025) (lf 1573025)) (node (lf 4765294659) (lf 1103463281961631756) (lf 4765294659) (lf 4765294659)) (node (lf 131407411765419) (lf 6493974564656153624584) (lf 131407411765419) (lf 131407411765419)) (node (lf 3219847) (lf 7453376400973216923670) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 425995) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1035947767908483124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 1130494776672829472) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521933528) (lf 7453151215494289850380) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1433735) (lf 136347495612427) (lf 1044936280029069354) (lf 1433735)) (node (lf 105564995961004) (lf 12482953274) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844703002650) (lf 1130512369530224682) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490077) (lf 6051225691885624573972) (lf 3490077) (lf 3490077))) (node (node (lf 102815008776339) (lf 12885426200) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224218816401005428890) (lf 16643981398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099005867796758692) (lf 5534653800828964536328) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391829) (lf 6051225692985136201750) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 9150539918246993887276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295802051) (lf 1103500665357533196) (lf 14295802051) (lf 14295802051)) (node (lf 16040943847) (lf 7969732104954111623176) (lf 16040943847) (lf 16040943847)) (node (lf 102263909990424) (lf 7969714100451206758426) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 11074117765) (lf 864793392365174842) (lf 882806693040783396) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 8486340043499488362550) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510599237829) (lf 1103473179177041956) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 7453178237092054122508) (lf 2007229) (lf 2007229))) (node (node (lf 10403111059) (lf 1117019160754192486) (lf 8560181059691454447664) (lf 10403111059)) (node (lf 34638307680295) (lf 8634031095177303195712) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376087631) (lf 1130531061630828592) (lf 6376087631) (lf 6376087631)) (node (lf 3506477) (lf 7010483405318030360596) (lf 3506477) (lf 3506477))) (node (node (lf 1302559) (lf 1026940568519524376) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 138000118751274) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407143297191) (lf 7010429355525432049672) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 8191075027137100775446) (lf 3490145) (lf 3490145))) (node (node (lf 3154436131) (lf 136350985551916) (lf 3154436131) (lf 3154436131)) (node (lf 13356253318) (lf 134702523645972) (lf 13356253318) (lf 13356253318)) (node (lf 811091) (lf 7010528434717234380808) (lf 811091) (lf 811091)) (node (lf 128652189450264) (lf 7453340374375221149722) (lf 128652189450264) (lf 128652189450264)))) (node (node (node (lf 4899020805) (lf 12483387450) (lf 828755801064947750) (lf 4899020805)) (node (lf 1433647) (lf 9150539923744552026166) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 1103503965503078436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 8191093036038052151308) (lf 3178761) (lf 3178761))) (node (node (lf 14228299908) (lf 1026915279751708696) (lf 999907981276201030) (lf 14228299908)) (node (lf 105015642841239) (lf 704584) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 1130531062570352702) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 828753600833699860) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 1116987273641361452) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 1130500272620437512) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047258185) (lf 7305586267904576503816) (lf 7047258185) (lf 7047258185)) (node (lf 3309935) (lf 7453250300183650320406) (lf 3309935) (lf 3309935))) (node (node (lf 2617548809) (lf 1035930175722176564) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 1130494776001740822) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 972878683709308936) (lf 1859795) (lf 1859795)) (node (lf 981879286095626284) (lf 7305658338692754096160) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1335429) (lf 119856096297012) (lf 7305793446681575456800) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 116554004594740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832672909) (lf 138001058578458) (lf 14832672909) (lf 14832672909)) (node (lf 16712130743) (lf 8560289124092278980616) (lf 16712130743) (lf 16712130743))) (node (node (lf 3020038157) (lf 1053958868151468043) (lf 7969885243834116915238) (lf 3020038157)) (node (lf 16040583343) (lf 8633941019886220738618) (lf 16040583343) (lf 16040583343)) (node (lf 8120901657) (lf 1103500667102363686) (lf 8120901657) (lf 8120901657)) (node (lf 3326231) (lf 8560289126291302236172) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 12214255640) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957909034) (lf 126458065109076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 1130531063375659082) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 909828289731313684) (lf 3260743) (lf 3260743))) (node (node (lf 3422855203) (lf 8486367059599694495788) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 1130491476795719692) (lf 13624713411) (lf 13624713411)) (node (lf 1126029114627145898) (lf 7305631303900850290696) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3441021) (lf 8781559988681230073878) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483101701) (lf 100064886849590) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 1417261) (lf 1053967664244621364) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 138001058627616) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 8781316788803793485836) (lf 2056315) (lf 2056315))) (node (node (lf 2214731789) (lf 1035947770123173978) (lf 909828291610361904) (lf 2214731789)) (node (lf 3959873587) (lf 8486529196882861523002) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1130531061228175402) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 828747003763834900) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 136347495497752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559213) (lf 9150621008329054142554) (lf 12953559213) (lf 12953559213)) (node (lf 57731273252903) (lf 828739306377019400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 7231817313704694988822) (lf 3408215) (lf 3408215))) (node (node (lf 6778363941) (lf 1053936877918928940) (lf 6778363941) (lf 6778363941)) (node (lf 14295801989) (lf 1130534357749841932) (lf 14295801989) (lf 14295801989)) (node (lf 1958121) (lf 6494001586253917896712) (lf 1958121) (lf 1958121)) (node (lf 9328721944) (lf 7305649328194964455450) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 13221798021) (lf 102263910219834) (lf 999900283352629284) (lf 13221798021)) (node (lf 103915460059301) (lf 864791188845625398) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406036) (lf 1103478676735262756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 6125039685380314759180) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 1117021359777448042) (lf 909831590682116158) (lf 14161240211)) (node (lf 65425170161687) (lf 119859653066816) (lf 65425170161687) (lf 65425170161687)) (node (lf 12913148743045081579550) (lf 138001998348358) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 7969714097152671875092) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 1053967664244621336) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 1130484879457419272) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076843046387410583718) (lf 8191020976244990836744) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 828752501456273430) (lf 3391845) (lf 3391845))) (node (node (lf 6912663591) (lf 954863182198259764) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964805) (lf 1103489670777962516) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 828759097586614280) (lf 2023669) (lf 2023669)) (node (lf 94561490010123) (lf 8560199061995336056858) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 79791760533807327459983364) (lf 105562445103168) (lf 7305703377987562766374) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 12214517814) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 1103512761596231716) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 7305658327697637818380) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 100059182432280) (lf 999917876880851032) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 1035953265466703944) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 1130514570298343492) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 7969741118750436147220) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 7822239236948668891180) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 1103489669972656136) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016103) (lf 8559964864919107715080) (lf 16712016103) (lf 16712016103)) (node (lf 3391859) (lf 7969786155846221561878) (lf 3391859) (lf 3391859))) (node (node (lf 7046750217) (lf 954868679756480564) (lf 7046750217) (lf 7046750217)) (node (lf 12175328513094792527882) (lf 138001058545686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 7305766411889671651336) (lf 2007157) (lf 2007157)) (node (lf 1116987274916986924) (lf 828755800662294560) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1335431) (lf 126452897726516) (lf 8191246169420499304480) (lf 1335431)) (node (lf 129204361732267) (lf 1117009263874179124) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 1103492969715548186) (lf 7449731147) (lf 7449731147)) (node (lf 13872496543863466164312) (lf 6051198665889813790732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 94567463469188) (lf 119855827861590) (lf 8560199068592405823526) (lf 94567463469188)) (node (lf 4362477613) (lf 1035930175722291258) (lf 4362477613) (lf 4362477613)) (node (lf 16644776148) (lf 1103512761730449446) (lf 16644776148) (lf 16644776148)) (node (lf 3522841) (lf 6272568606372032331796) (lf 3522841) (lf 3522841))) (node (node (lf 10330573015638421454868) (lf 1035930175722176536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105016045559963) (lf 1053962166686400598) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304034852) (lf 1103509466550960216) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457353) (lf 7305793440084505690132) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 94563771940908) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1130500272888872972) (lf 14161600707) (lf 14161600707)) (node (lf 1639370194860933164) (lf 8560009900915381501960) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3383707) (lf 6051252716781923729434) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 100064886964278) (lf 7453250307880231714852) (lf 4630618117)) (node (lf 24741897609229) (lf 15435874356) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 1130512368859136032) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056427) (lf 7453160222693544607756) (lf 2056427) (lf 2056427))) (node (node (lf 3288604689) (lf 1117012562409111563) (lf 1071957878195994672) (lf 3288604689)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 1103489672657010736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522857) (lf 7969687075554907602964) (lf 3522857) (lf 3522857))) (node (node (lf 2214813717) (lf 1035944469373550616) (lf 2214813717) (lf 2214813717)) (node (lf 35738356244527) (lf 9150621013826612281444) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214755541699262988326) (lf 7969624018563054534664) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440987) (lf 6051252714582900473878) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565637) (lf 8634058105779951190060) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1103469879568367636) (lf 1630279) (lf 1630279)) (node (lf 15973810352) (lf 7305658325498614562824) (lf 15973810352) (lf 15973810352)) (node (lf 5771558923) (lf 7453232287984164061210) (lf 5771558923) (lf 5771558923)))) (node (node (node (lf 188423) (lf 1026922976333217803) (lf 7969885242734605287460) (lf 188423)) (node (lf 97318390243469) (lf 9150449851752004452406) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 1103486373316771876) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7231844329804901122060) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 16643981323) (lf 891820490707484740) (lf 5704458261)) (node (lf 101717107957911) (lf 128655746220096) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826974) (lf 134705745166440) (lf 1826974) (lf 1826974)) (node (lf 3506485) (lf 7010501419716539875348) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 16643981336) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327646) (lf 1130491476527284232) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66527500755045) (lf 5903633718300100444168) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359079) (lf 8560027923010472411158) (lf 3359079) (lf 3359079))) (node (node (lf 127005875298467) (lf 1035927976698888244) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 1103500665894404116) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 7453277314084833198088) (lf 2007219) (lf 2007219)) (node (lf 837764092583575563) (lf 828752502127362080) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 9195012228) (lf 12885426187) (lf 855785095410728998) (lf 9195012228)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 8120901719) (lf 101166210785318) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 828759097855049740) (lf 3326221) (lf 3326221))) (node (node (lf 100615985488019) (lf 5771788312) (lf 8560199081786545356862) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1053968763756265544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772475619) (lf 1130531062973005892) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 7453250299084138692628) (lf 3375425) (lf 3375425))) (node (node (lf 4362346521) (lf 100067101294636) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 1103492968507588616) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030211084363) (lf 6493947543058389352456) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375481) (lf 972878684648833046) (lf 3375481) (lf 3375481))) (node (node (lf 7046832137) (lf 1035933474257109044) (lf 7046832137) (lf 7046832137)) (node (lf 15772246211) (lf 1130512368188047382) (lf 15772246211) (lf 15772246211)) (node (lf 958517) (lf 7969876220142187741192) (lf 958517) (lf 958517)) (node (lf 100064886702132) (lf 7305703374689027883040) (lf 100064886702132) (lf 100064886702132)))))))
set_option maxRecDepth 524288 in
private def p34770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487690d80a6a42b485405352198efa1a42901c08d0cce32ec90c804f2405480613b8bf7186e305c02f80c5017e03d4900921b8d221df43425219a41a2fdc90bcb7300be09dc05e8c37182e480408880c5242b1a1c8aa80f499c333845b952138526023403480b299c307fc6705211814e1a2415286d58cbe1b52907d20f184e05845f4520f82b20574602520d810e0224608520b833a482602781c099c70a4c046806919c602ca903cc1102b22fc28f8c08d23691a363c6868c99c7338c3258293011a199c132806902de05a490381e305c2471c8f85207981a30b4902c08d027e027c0268bc6a40701a403c51b9814e46e4337520197ee337402f8425014d47fe149806923fb0b840f151fb8eda1a928fcc1f9047247dc03c8b80a3ef09f404486410c7e107c2c489bf042e1b0432b8683014e02fc60584a9189147c665d81f916e5473e01491d9005a190431f817702e6100c5f98bed17d2300460282390b1212a44df4c6598ca2d8c1ed8c6899c7005c3258293011a199c132809e8ccf190c31f91f686bf192c321863f0cce473c046835f23e20a4c671826523ef069411a4ce3a3e247cc67151f58a620f328f9c64306ee0b841ae51f186be31e48e78ca103de2e348f7c045226d46ae1bc818686bf473c333825f19a2013c1af8ca103e646aa1afc069052606741af81e2a3d7056407a51cf976e199c8f491e1189a473c0b791eaa39f199c8f482890c86473c1b051ed8f1e1a828f5c141185547a632586430c7e09a41368091051e47928f3c26d23cb067c11a47118f1a1c428f1c78f0d0547860b4864305120dec1b046678cce338a5f3cbe7028202345db51d78bda1784033806905fe46b2333d1d70cce33441bb82aea3bf190c0b4837906c1199e8e68cb90cce08e463c823b176e477602791db811a027a8ecc16f2345475e33391cd197202ac1448cd1047208ec63c8bb723ab013c04f51d3818e04028e8c6930eda1ada8dbc68d0f1a19ba333d1d319c60ddc66891b70cce190c0e18c7903da32848e882e106c9474e8db864306c2474633382930512328466881ed038631e28e7c37719c54736321863f238302448e051cb8126100a8e4c65f0d7146de054816f02d246da8e3c04500f11d963ca8764a38b0b8c08051c38d72029c32f8688a377190c32091baa3830a3c11841c38386005c0e551bf8c860b8c1bc835ca37b190c32087f9811e04e2333c667235a1fe28ddc0cf027946e63c68680a36f30ac6268be7827e05045f38bb7236b013404f51b38c8218fc210841d2363343c8b18d18a35b190c05680af06c91fe68d68293051232843fc8cd0a35f15742df47f983e61fe45c651ad8cce190c1ae87f9171a338c1bb8cd103e607e465091a798f21b960ce81e28ccf199c5c680650ff1199e33385e10bb21b94695863105c207dc6504d2388a603aa372c6670dca18b467146679a46199c4e747f98cda01fa333c6670c1626ea336c5e90bb20124025852c8ccf1b94239855d135218fc4e687f90c3e1dfc3c3866d0cce1d7c38f8573139213d429e91a7171a17a42ec83ed074e01f4024852ca34f07cc2de8cd09a4717a42ec852b0a5226a402b91ab1a5617a42f083e11a1e44ec1af85528dcb17a42f085d91a461b948d3852b0a5218bc6958057134e0fa48d5d1371719469e2bc91a6a353006401681c0a34f1b944e751a5809644da3c8c7910c8d468e32186410dcf023c09e46e59352348c24189ba86bf0b84671435d86be02c41ae466b8cd61b9a331c3190dd21bac33686630dae1dfc37282c50c4207c416c5187a30e1ba28d0c1a7035217d28cfc18109cd467630485650c3d466e0948146a3331e0436cc7950db119963c186650e060daa8cbc29b06d5465630783c308dd463632384e9231a1e4a8c9c6170c020c14319517b8c0245ea8c8c1a3005d463e0bb84de8dff19b437f836c8dc71e7c371518d8f2a1d2a8c5c18306d946260c184e68db71b6c1b686650e05461e3cf86d6a2a30b1c32391510db5188e2fc8622a30b131c329518381e60b6a39dc2b303ae0b62398c7850e611a7639d879f0d5119a6334869ca30301d42428d72a2ff1d0c3a886ee8e5b1cb48bec79f0e7545ee2bb862ea2f31ab48bbc7850db50aae15580b2a2eb00a40158508a2e706b4148822e88e3184c24080f308e145c6146822ea2df187c8b6c4e522d71e0c3c2874ca2d3180c29451678bfa11dc214843ea2cb032c072516381260e742015161818e03928afc0e50052071a197c643066a0cba8aec643065d456e0ba84daa2b30cdc32951578e2e45563b686928a930f442a0c5410a9217d28a9c6470eb245463c28796834706840d185f4a29f01ac1e7514d812618fc201514b82ce061a8a4c0cd0871451e0b38188a28b02b40c546358c0218d28a1c0b10315450631f8643158144fe5c084a9170d44f60b58188a27701ac1ca83d0a27305ac26e513780ca01ea89ac64706d61e4c3ca8700a267183424b8622a26312b4323873b225f1e7c3c8512d834a08b2895c5f90c4214643c087578f2a1d5a894c5f30bca05b40b782fca24f035c09b51258bf215c42498624a24717e43068622a24310c4219802ea23f17e431185c70589447631e82b7067a0c5a88dc1a5051a07aa88cc63b099a10b4256511788fe124c562511595a611f4565461f8bf2187a1f5c3c307d5) (ReplayFast.packedGroup 6 0x496c8a052798c7e190c92d8a96a4d718fc4e65267981e30642f685e10c7e190c5f4830305a6496c528526586ee305a92dc63f24b60cf456f525b8c7e2a2a92cc2b505894956674841f19e1481e047863f0c86481a921c16f06c9481e1198231005202c48d151df82ca46f28ddc16d2375476604786410c864716064813aa37f17e415a83190dd21e7c3bf8620853b30442c48c20814b0a6c14e87f5014a46fa14ec0a5053a46fe64281ed03e6317490f8b72a27f44fc5ae429d852e0a7405291d70c7e16d42a38ce1235b02cc32bc013226d0a8e3209138853b0a5c05291cd0536192c31f8643029e05bc0b9817702d216d4906838b2452153c1ae82cd1336335c66e8421053a0a8c5fb8c1708d6031492b40a585360294926829723b2477c8e29207235a0b845f78c2f181e48fc5b381110cad46b6052829b249a471414b91df23b2490c8e6920d0c8218fc32191ad06ba0d941b381770b6a46fc5f78c7b24aa326402f827124224916210841d24b546fe0f18547002e067489b91bf171607e463a5207852e477c321920700d20b841b281e30152005c04f88e6a40f30bc92c8c0ea3b3190c0b982e306c9471614d924d052e190c0b791d906ca00a400a82e1226e2d9c0e081f918a146fe0fd81ff16ce2d8c0ce81c0a36b02a48da48e7a4ca239c5c8813f1729239e0a281411779072e05f8b96825717fc09540a58396029414b91df226e0054023804924ce47648d588e703da23b65e3810b17d9239e0f6864311ce19044768049025230320e5c0a5052e477c0e581f324da2d7c027805316a605145ab51ab80ce05cc8e241cb814a0a5c0f981f524da2e2c0e58573137f18fc2da46578c82190c476812911cd029632b814f014a01944df91a3230f005403c49bf80ca053c89b80152356471492141c5809201e2095c2b5230d029632b80a5029e09cc03091cd0c8218fc32191bf137e262c0f981f524da04ac5b58b8b16ba06648d182170052005401580c101921b0c0e2914d16ae1df42938b810cb22de41c88043001d46fe32b814f237e481c92191a3005200540e0926ca487490c5f4815117d5481e32b91bf029e19048dd920702ba05442708c48a40f07cc5ae51bf8cae0d7c8e691bf23be02ac9359245240d49ae2c481f3029e190431f8b5b170205642018b5d0056468a32bc29b0cad49a610b9241814e478c360465fa4d649045ce46578cae196e03280808caf0d7c92681f30cae107c21192608caf0d7c926926903e602fc030827724f22dac04480a70d061a2432b865f0e461dbc32d823b24f62d4a32dc06106be09dc04480a70d0a196c35a86830cae1b040cc8643042e1624930853b03b20b34908836706b949ee044827708122e042c485a70a6214ec5be806b07a20e341fb52798c8618fc048828f046247a412c926ca4ef05dc05952758c8218fc6589163195d49a6926926924be07cc5af5273833214ec0ec52718efa1ad2937c0bd01722d4a936c1ed03e62d8a935c24304763152934d25f00ca01e4933c015008a011c8ec9265972e2f040a18c0a8ce71df4339526380ce041a930c6410c7e2e048b18b7ca49b1fd4926806702e60b8c8df81012376303c61780c724b304fc5e5524d8fea488c92a864117de49340a9816124b230ba911c6430c7e020c0438089181e31ec0b79222a4ab02f45b3806524a949363fa8bef00be0d7c92e8277014e1a1432d869124c231ec9268c2f24bf05a48d5524da4be493402f86410c7e03dc26c8c9908d613346468b3b22c6162464a52618c8618fc048828f046a005c00f819f18a207e403c8b66a4bf04440858b67247e2f2a92ec6410c7e107c211925b992a458c6465259a272326292bc05f014e486c07e5255817a02e45b391c71735493606080c52499461e16291870631494e3cf86e8a4a314d429d8d0aa49f02f405c840916a549368ec8c0ea497190431f916308122eaa924c0bf017a2d7a923c5ff058a4664310524582de46f2921c15302b2302a920c239173148fe0239136a47b190c2f685e102d2477c17f8364a477325429d8d028cf71e3c33d52398c8218fc6078c210a76458c60e512f8baa191c8978774a46f1e3c36052358d021e3433c5233811a011404f5231883e108c68146618e36029c330868aa45f1a14053522d8efa1c5238cc6b90e921c62915c06100c63232914c64b0c8617b42f082ff07160d72913c39308d60f32912c64109c1488e8d1828f242f00a411a52138c8218fc20f84232403331c8b18cc2a39f16241c984a907f546ee04791ba99c7458c68347f599c647a48e6835f239e1fd46524bd18c82109489c8cb28feb0d7c67191cf052601a432586430112484c3fa838b06ba0d8416682f3029e05dc0b78bf7186e480490b810b00f2011c5e85221983a458c61047f5a4260d7c67191cf23d20a4c0b487f51745487e02491368feb01a411d80b30c7e024c3fa858919b1484e1af8ce3239e32ea901c04700f147de04980b2a39f47a48e6829300d2190c320863f05c2477c1b281e30152053c0bb816f002e00b40c8819d0806473c8fb8c33182647e60a08b9ea3ef017c90191f923ee08e411d8b98a3f3017c8fc8c6ca4072e7460891fd828230c28e7c173015247348e78bf099c70a4c0348ce3033a47f4671829306be192c3219213029e05dc0b9816f02d20e2c1ae82cd2405)) (q (ReplayFast.packedGroup 6 0x199c0b8814f00ba4c24975876d261e059498592ffa5fe312a989c64114fd4c3e02e816503de07dc98081230cce02c40a7817125da4c24975876d033202242c4930f262316f4692530f84fe4bb40b2814f00ba190431f8425014e1a143be86b503b214ec985930d9886458c61f530b8d26499a984d3090b7a31d2984d2b90b7a32da983c687260b1db437b530398624ae46165301817616f462552ff8b723132933c14f0152017432086430222499c07a52ed82de4bb416992fd83e607dc97dccbd25ef16f467752ed82de46ec97b81f325d94be62dd8c08a5ef46ec9798b93015219043218bbb977604ea97ac237055d2eee8dd816517d603240a28bbaa5e746ec0f78c2317d94bc6320863f083a1084600916317fd4bbe95a8234a5db32f41698bf2a5d709e40cc80890c7e1a1c35b80a703b214c42d185b52366349a974c6430512490a973d25b152d478e00780a723c61952972c689042a1b1e3a486c6a5c718fc3218c591946479604891e4a5c330e41bb830ea5bf014c8b052dba5b630aa95cc19f257104160338104a5bb019c0ba8102a5b70c5465c52d180ce031c96852d98386071c0cf8268a5af0a1463d52d5818e46aa969c06725a3059c08152cf8d160f2c38dc6fd0e354b36046863f0c86095411852cba2c20c0a91ad235014d4b2602792c784b24b160cf81c0a5871a0c05352c18176477c61752bf99460c5465e52bd81222a0a95dc14118462e8a95cc63f0c8602441288232977b04345de52b7852a16fa95ac02902754a761568268a3ff06748ff4c03a53a300a959c14117354ac606280f4a55f0c5410a44af885a133425752ab8c864aaa956c06925214aae0b792a585120d8294dc08904294a2614f83708ccf01fc8ef8666a4d7192c31f864304da09ac8e2c28504692a0e31f86431505199e03f91bb011e190432192890cce045c08891c51775499e060813a8dd71e543754bc18eda1b125dec11717d5199e8dd8beb021a16b68ec8bc080ff01fc5de929b0b5a304c0ff8c29182e199c932c62d0941199e2d68c1303f230340ff8c2900fe2ef402981f3181e06740e385270c9217642f5845501dd16b603f8bbd247e2d742d692650b5a027c2f685e10c7e199c5f482fd07064aac605466780fe2ef40638667181e07bc95245ad813e49ac95685ad0cce17b42f082fb181e07dc614862d061d199e04f82e7182d16b6956928900e2306402e8be924ce04441438c0b055e08dc0c38be902be18fc054816b0cce309c608920d04f616b460e846b165916b603486410c7e458c610841d014e1a0c344878f0e921b043b7821703220794298854f0b5a30aa956c63f0c8647841448c0b06c205cc5f492ab82222572954c06b072a0f3a935d26b254f16f461452a5981a4a8602980e4a53f05ac0c55299981a4a1612f82aea4d717642f0855d0c5e0c3c60b4c23811a097c8ea49058f061c0a03fd26b182e241403f8b5c920b241404f830f2512043408d8be918460b9c3168c0f03ee30a203fc0db0c92176431f85eb00ca198c22d804b00fd49ae31f8a42920b241432d8b5c950706941468234920b027c60b863f12ba043408b8be918160b9c1c188d9981e07cc60946bd8cc6241406f8a1c8cc70374071894082730f6c60d409f8c7e4a6404f8bbd25120374521409f8cc64a6409c863f013e2a2a32ec6c7001e1d2432e409fa376192c92d9279067605ec1c388d90c7e1af404f8bef25222a0c5f6409f8d7a023c325925b24f20cec0bd838711b21904321813b23762eec047801524d605145c9825f013d49ae5f681ef00fa2d6a5e5c28703c52f1e31088ed8c8e1e043ca87928d7b46ec169863f0d7a2f2c085895c8d7b192c92d9279067605ec1c388d90c7e4a4452186bd24d606d4476895c8d7b496c15692788cdb1dcc35e41398cc6236492d92790676192c31f866d02720e1c60591bb17d60b4c6179291185a2a0e52181b5055a273209cc63f11ba1904321813925124a7c54180f302ce2fa2541d28911b2041c94f80f317d119b6950863f1092190494c86430cda04e45de466da51219b446c810d15062fa40b38106950718fc4248641250919b6336863f10921904321813916b919b694c88d90c92176431f85eb251201e4024804b0cda116c54189e114da06e40708bc6a54318fc424929911b219043218c0b178246ec5f592a116be4a8e03c801502754a8631f810d12294a6632086432532023c8e2529f8c7e2cb294ed29d17d604745ad529d822a044c5af4c039806311c0888b8491b318fc46c52998cc6496c93c929517d24a2494c929ba47e2d7294cc111022a305c6058c230706304c0ff8c290c5a0c2a94bc0ad24054a560339293818e0412948c2870dc94a3e8b584e6a51b07e460646638cc64502945c64306ee0d72331c63f0cc62a2a39ed24d18f91ba63ca873c8cc70adc31b863f0dd22d2c2fc860d0cc6290a374c2b70c7e290c2ff863f0c6e190c18c86e90f3e1b5c9458cd5182e05bc1b282930512290c6428cbb03da0b12945c6490bb217a431f85eb1486257416282c7036206e406d80e1168a2c6c295862d08ad0dae306862105b207d41b552898c7e2572943d2190d851bfe37f86e8a50b190c09cc16502711e0e3c28782a5071a240535281a376305a397c7950e5d49fe2ff82b5058d49f62018ce8a4f708d4653525b86ce) (q (ReplayFast.packedGroup 6 0x4b823bbc7950eee1752975cceb247a3122914cc5101e217b42f0833b060648a45dd81f303ee4c4466552bb846e0852926cc2702d6302a914c2d32626133453b52238c862952628c5a301e216b405880a90c8217b42f0863f0c86303c617923d02d60c0c6438c9918a247542548c9522c6100c646802d08d608d463d8315155d4756320864326260cf455a4c518b4630bc0b58c99248a02c4078923d190e16b46078087029e02a402e86410c7e190c6288c7b046a08c40168237080632542548c89055a31f405e8275242132263208ad698a3168c61780b101e248f464385ad181e190c18a8a99016203c42d18c2f247a321c13d816b193249146288c7d07063212628c5ad181e021c0a780a900ba02f49088ba3846e08ec11c8b9b23aa31422d1cc750b462e8c64482cd25163212644cba318ea168c0bb8c99248a488c2d68c0f022202ec0a780b100ba4ac434981410eda2e6c34392cd014e31ec13e85bb19412e8e63a85a302f603c463e9229249a1ade2db81ff1939168e35b85a317461a4c3b68687017616b40a7805d03e607dc0e98c13199e021c05392130b6e33425d1c14f02221adc0bb85ad00ba19040f98c131996031407b84cd12a51ade2d182cd25161adc0f78c5c8d6f16b495d8c168b4716b40f986b71826305c1bb85a28d6f053c0f981110176017404392b10d2605043b685a30d0e1adc0f78c8906ee2e8c6118c5ca54f4a9c60952b5855a0e1a93dc3150689499e05880a90c7e190c0c8819924f531d60bd80f10b5a05e45ddc64109b1168e2d681f30b46304c0fb92a68b47053c0f981110176017404392b10d261db434386b70b4607bc64445a380ba04440a792b10d261db45dd9267017601740f781f7256a168c14092910b7232dc95c8c74a56b02c4054863f0c86064411a929982822e722d1c687010e053c05386b70162190431f864303b214c42da92910b462cec0948ac0a52332e495c8c78a4cf0174088814f25621a4c3b686c50d6e1a1c04380bb016218fc0cc8279014e076429882af0b6a08dc10b821525d6168c18a817719e12eee08880bb029e02c402e8bbb010e4ac4349876d0d0e1adc36281f303de07dc64492cd055e4a1411b8c5518ea066413c85b9042e029c0ec85a318f132260a780b10c7e4b8c0cc8279014e076490985310b6a33425ddc5ad016207cc0f79299182516b605880a90c8218fc3218171177616b46448c988b5b05940b780b10c9618fc95e92f324ce16b420e8425084246cc93a85b525da153c6858c3f19ce340c2dd924b081210141c38269198633d41b4823b07ce263a933c089010a022c5ce8bbd881232c22d6d2bd02ca05bc0a7805d0b5a329c61880bb24ce2ef40535267a57a0a0c13a8cb90b76328a5ded29102ca4af461892b524cd16b6948816523764c245de81110b594c2698492f3256a4a440b7814f016202b4054805d0c8218fc321813b005200ac060840301ea1a4c3b686870e2e029c13d827d03ca33a467885310a9e489c673530982ca01b405d9249016a4c24619531d84f609c465e53098246199c0b280bb172e10249848c42a5e74af495a929102ca05c40b7814f00ba33ac6248cb30176022413d92f3014e499e342877d0d22499a979c1710152190431f864325de4bcc68952ef816218fc20d841f1a0e349c960c54f0b694ad695a8171059a2eec64c86e518e24af465981230cce02c405680a90c8218fc0fe81e31a4a00b497684031a4e162468952b5977602c405486410c7e190c95a8c8999124bbc63d4c8997764914948816f190e4b040918667029e02c402e863f011209ec05386850efa1c546448c950b1232842da8531244e32342a28c9d03fe16ec63e531b80ba00e41f3807699132eec922929101520174320863f22c6100c646838d072e11ac1e383db19114916320863f24894c661418cb8a61316249844c658152017403686410c7e31b48b1840318d20e341cb846b18ca0f1a98bd2bd0dca31528fac0b1015a02a4320863f19d2458c2018ce7005a0e3423591f503d54ad616680b1015a02a43208643256a078a97bc46b155d1b9605880ad0dc9469e16680b1015a469a978c1f903fe31d2948cbbb0246199c0b2817102de46ec0a7805d17de2fac5fc8c05257a02ec9788bf1011209ec05386850efa1c5497b82cd262a30042c48c0925da301c94881ff17e54c5605880ad01520174320863f22c6100c5ff802d071a0e5c0f58bfd0a624c2e1ed83c8a5f314c40f252f7a37605c460292f102de2fe45dd8bef257a2fc413d816517d602ec0a7805d0112029c343876d0dee4bdc5f9836906914bde8dd8171180a4bc40b78bf917762fbc95e8bf104f605945f580bb029e017404480a70d121d243b780b1015a4bdc5f6819d03ca14c42d592f8a5ef46ec5dd8bef257a2fc409186670152190431f864303fa301c9768c090b123004979c403005604ea976c0b10c7e151c2da5291a3762eec5f792bd17e2048c33380b1015a02a4320863f25222f2c0f48bed005a07f42018c071802151c2c48c08977746ec05486410c864bb497b92f317762e4a97bd1bb25da07cc5f952ed82ca01b497b92ed0176492461952eda5ee4bb4091866702ca05c40a780b100ba07cc0f78c3325c64bac3b6930aa61f10948d953098b76313297bc16f03ee4bdc058816503de07dc98092ed0246) (ReplayFast.packedGroup 6 0x1a14343877d0eda1c5437b834b059a11b4981816725e22f442168aaea6074af432586430dca30b4132823913194bc6167931518012f4616b82d1225d11b605485d90c8217a431f86430bf62d4455d86e508060ec42964467a41a053c31b8643186230445a78bd102ce05ac0538bf119661a0c3428687018a1e3c3be876d0d421a443a3831324ea11ac07e833d155d0c4e06284a90b0a15fc09684d7062611b4233912ea4b748340a786410c7e01fc92d82cd25e230c45e8816702d62fc465980c524ae11ac59d84a924e94bc618a9140a4fb108c0b58ce2a463458c6894c47a57a48340a783f9a5e630e460c8cf1194e33ac0b38c4717f2029c06286830f1e1c8c1fc91f4847b08f489751f5829e311c05386850efa1c54320863f19d247d48b182cd19ce11ac92b5221859e4af465385ad241a02a402e86410c7e00dc0ca800f042e0e345dac58924f92e660bd85ad059e4af4906814f016202b402e864b24422ed43fa85bf070e4bf45cc823704ca09a40ce840903ca078c2a582cd2452029c908868506d21df460c92050d2204449585229a462343c20d8d18a40b33ac0ba8bf8973316b40fc8b99240a08ec9148141183148a61b4899aa40b16b416792bd028230425ccc5ad245230349028b98a4530b3c05880ad2605482e34080a6976b48a4985823b046e0b3c97681ff25e2482c5da5311881233a2985c2cf25da4af49845229859e4bb495e9229261307fc65b5229859e192c95e930b04d21024058863f0b6a153c0bd85ad241a053c02e8271245205dc984931106d23074610841b24214c4613882cf25da192c95e930b04d2102431f817b0b5a48340a7805d0c82190c1c3930906d20c549088a91152e0fc4986c1ff1a2d4c2e16792ed02f64af42d6864b0c8602941c3930903fe30a44c08cb6a6130b3c97692ff83fe33ba4c0c369062a2602910c2cf0b5a02c431f92ff084a10742109221236616d42a793079a064c060a0924aa5ff132c0bd85ad059e4af4906814f016202b402e93010fea16fc0bc92fd014e1a1c3b686f703f24bfc1b49211046e4c0c6068c55062a0d1a981c19d03ca15cc0e152ffa5fe3182980c4cb02f648a616792ed24514bfe66a82e70dc94bf698e8275194d48a616785ad00da4bc467086e505ce0b840bc42cf859e48a497e86b718f94bf62dd82cea443190431f841d08424882975c0bd0b7630ca914c2cf03e607dc2dd85b7199d311e320863f083a108467485a3a2c6339a167c5a302e60b3c232c46505020a0c6434465994209fc67842cfa452168c0b38173188e02c4054863f0c860b3c6508c4d19e2349c2328cb9046a067c0f78c7888cb16b46158087029e01748d980a70d061e3c36083150332085411b8be6859f48a42d18173188e16b4320863f059e32646758c2708ca32cc18a92eb083e108c671cce31a254bae2328cb3033216b46138087029e02a402e86410c7e029c34186850f1e1df436087150436162468991630806341c1c683970a7611a69858cfa88cb02c4054863f0c8608d40cf81ef18e10b3e91485a302ce05cc0a7805d0c9619042128465070e0b3c2348087014e1a143be871525d64bfc6178c87192a4bf463e52ff816207cc0f792e2a5fb0da42548ad6a56712a466344698b5a2362167c4650b5a0b3c46c4465884a48a42d6814f01520174320863f08ca199c6078469241a304414e80a70b12458c2018685247230741c683970efa306c38a930a88d316b495c81ef181911962d18167059e119461781ef2605119616780b108ca11a405685e90bc24acc657855387a616f42a952b381624bf2234cc7b259a4aca232c4252452053c02e8087014e1a143be8715059e4bac343876d0e8e1a0c3c787230b4605cc32085e90bc218dc32183bf0ab64bfc5a68c87192a12a41c983fb156a135c59c84f50afe0c4c2348465225d4bfe058853b25f64bf696692b903de05045cc52fb8c8232c42548b38a5d702c4054805d0c8218fc32183ef080600b41c68397046a32ac63d92eb24e90b3e2129229029e017404380a70d0e1db437b86850efa1c54341878f0e46168c0b381730152190431f82cf22c6100c1c6839708124bec95992fd02822eaa97ec05d0a760f241ed8141174d4bee02e8c2f187e30ec975c53b26150b3e0438425029e0b3c67483f989520b562c483f8859f190431b863f0c860c5455a834b158212a425385870b0232545a882d5059e44ba62ec6410c7e190c62e8c38a453168c0b38173188e16b405886410c7e190c05d80bd016a302c61c8c49189a30cc5cb92cd081230c462ecc43062a16242548ab298a302f42dd8bf2988f05d42d1c5a317de07cc5f981f70b7a301a2d1c5ed0bc203c42d18c512452311c19d830318b94b86320863f083e108c98652a7a60e029a62ec5ad03e607dc95381ef03e60b4c3218c5d18664c0c911c31514a931760f781f305a602c4911831525c631741c181291911317665292b918b9311e6288c4725f948f62c48ca6988f02c407885a325e64bac628923d0b5a302c0628087029e07cc0f781f7186e30cc9818c4b188e4a2a914c5a301e216b4058922925e64b8460c923d18154bce0b5817718714b86062808724520d9c62885a301e2053c058864325d607cc0f781f725f648f41ae8c3718664c0c6258c47859a4c0413c92ff084a495c2308c470c5a)))) (q (q (ReplayFast.packedGroup 6 0x2a402e86410c7e05e41af827d18622fc4659846b09520eb4658869308061db41c683970e2e0f1c1ed8caaa39f06cc5db8bcd0b5a0b3c95e920d029e01740788173240a329c678827d014e1a0c3c787231842473c6744c218b5a0b3c95e920d176e053c02e81b3179a33c4653827d014e02c405680a90c8218fc2018c21072e33928fac1b3179a16b416792bd241a0174320863f0252049492d817b02ce05a45cc8bf9194e33c4235827d163e16248fa525b97aa05dc5e68bd506be05cc16792bd0c822fdc13e922197e232cc2358b2097ef2f540b98139059e47cc5db85ad257a48340a7805d014e1a143be8691186e2fdc1d6846b19b92f560d98bb7179a04e42d682cf257a48340a7805d194e33c461c827d027e05040538bd5174a1a0c61191b50f1e318411b86550d824882926c6410c862ad418a8bf1196611ac26b4c658b5a0b3c95e920d042a08640ca8c7918e216246324bfd976e2f3416785ad016202b405486410c7e46cc2018c21072e306a2c3c453094516062c0858717a111a60ca92ba875b017408880f6836716b416792bd241a2edc0a7805d179a2e9c05386870eda1d1c23491b3249a32c45fe8c4b07261a0c3c787230caa1a043c6870b176e04e42d682cf257a483402e8c2318aa00dc2098cab07b60fd41d681270366003a926cbcd08d246cc2d682cf257a48345db814f00ba2e9c05386830f1e1b0418a925b042a08dc926525b979a0b3c1df8139016202b40c885e90bc2496c0f2524d979a11a48d983150b5a0b3c95e920d176e053c02e8ba7014e1a1c3b686f7077e04e405880ad0bd21784926925b8b7a1542926c1e9055e0b341b38344a3f319043218ab5155e12a42358c00a3670b3c95e85ad234f199c680c29d18550fee2c483fa98970b3c95e8c310b5a4a646084bfd829e059c0b58bf1196611ac25484d6974f09ec98c4469976e2f342d682cf257a48340a780b1015a02a402e86410c7e0fbc2018405081211a465c8cab050630840534469871a0064015802d176e16b416792bd241a053c05880ad00ba09ec05384691842306c5d3831517fa05040b38c3a97fb190c97b8bfc98431a143be8715071a00b402e83db25f20f22234c5ad059e4af49068bb7029e017413d80a70d0a1df438a80b1015a30840b592f908d130862d682cf257a48345db814f00ba09ec05386810f1a1c2c6108c3b00720f6c1d5843b01ce239a610c5ad184205d46138c4782822ec2610c5ad18422e4c0a08be8984316b416792bd241a2edc0a7805d04f6029c342877d0d221a043c6866f016202b40888c21183600e41ed807698434ac4605c2cd03c52ede5e683bf0b5a108c21092291856349c204816b176e05046264bcd8b7604e25ccd2f319d605a462443f9a3e6337209cc2cf0b5a053c058805d0c7e04e460983f9197a05a40b981770fea30cc5f98ccb0b6a4bb42368111018a14c46678cc307c2108423580f722ae0f2a1fcc2cf027216b460980b107f2484c668846d1986108420d8ccb198e05ac2048983a3f230ca1fcc2cf257a04e4651827b0b5a304c906814f01620174320863f014e1a0c3c786a10d821c8c1fc8cc322c6331c1f9846d19a21b962c483f688db18fc96043f384f60c54005800d025a0fcc10d43f98b5a0b3c95e920d0272328c13d814f00ba029c343876d0dee1a143be86910b5a04e460982cf257a328c18a814f016202b4054805d0c960fe4619846d199605d45f98111018a03d4166813f02822f345cf86e504ca46d2236d2bd194609ec18a86410c7e190c55a834b09520b34663840308cf00b40f143f98c86059c0b58bf325ee332a09cc5ad059e4af4906814f016202a402e86410c7e2e6409c85b525da14c42a783f904ea11b40b3816b08ce029c342877d0e2a260c0ff8d25180e489c2358d17079a0e34201498383fe342a233c2cf257a16b4325864308ce30746838caf1a16107418a8d0324961024202823b04d233d41f3898288cf0b3c95e85ad0c96190c210841b249a32cc6928d13062a0f842048bb104d2119a236c139059e4bb45cc81ff1895119e11d898287f304e416780b10c7e16d42a7853125da2e642d692bd241a053c02e92f307f230c461c8c4b187e3124138817307c210845f580a708d64b3a1fccb9925e604e416780b10c7e16d42a7853125da16b495e920d029e01740b3816917f24bf46778ce719d60f8423584210cc20f2a09ccb990b5a0b3c95e920d029e01743fa92fd07f204e416792bd0fea4bf45cc846708da107c93e446d8b5a0b3c95e920d0fea4bf40a7805d014e1a1c3b686f702720d24166834708da07e498b446d8b5a0b3c18a86e52519119e2d682cf257a48340a7805d189a4b6c0b58d272366029c343876d0dee0d140fc91a682730b3c95e87f525fa2e642d6920d029e02a402e86410c7e311c09c8c2b189a4b6c0b3816b1812349c06291b3014e1a0c342878f0efa1a8438a812d095234648b184031a1e0e341cb846b078e0f6c680413980ba16b41678b990fea4af497e8c47241a053c05486410c7e496c23385810b12161c93e80a70d0a1df438a846d18164934610816722c6100c5f48c1d071a0e5c2358139078d11a6054805d0c8218fc68991630806341c1c6839708d149f6320863f25c2109493e446d862a190c3208ab5173216b416792bd241a053c02e8637014e) (ReplayFast.packedGroup 6 0x2aba5dec03301352ede0538689174f1d243b785aa972734642f485e10c86156c91d8abe955707cc64c465d8cba16ec2db8ccb03fe3492345c37719b9197632e84a90252190431f8aab22c610142db868b172633d41f38d0a97270f841ed8cfe963f07cc63d4aab852a0a2c66381f319292606320863f03651a2e3218aa48cbb12a401b86410c7e06cc2dd85b7261a331a2d6c63f0c860244234c235003e0b3a1e7cbad04d20c4e11d8980859f024405941b38126100c01080b2827308e405241278bd2178431f809115060a442da85b70aad00de2d68127017a02d401b8c13172a10242dd91b2806f06cc3218641156a04e40b480b1059e049c05e803704be0c4c18a8cf1016a492c6748589174a4af495f81b30c8218fc57884130b7a33941f38cee86270b3c01b81b3257a02b43208caf15ea0f3c1e983950a9632ac1f38cb684bf11b42dd8cc2836700dc09c816b059e049c05e80b502d22edc92581b3175a331c95e83ad062a190c55284130b7a33dc1f38d16836700dc09c816b059e049c05e80b504be2f5495e83ad02d22edc18a84a90b12049c0b580b5176202f4665863f0c862a8420985bd19f60f9c6924037827205ac0b48167024e02d416792bd0c82190c189803708ce2eac320863f19d62fe46788ba508d610240d98b1e88cf19049104037827205ac0b38169024e02d405e82cf257a119c234865d062a2aac34584a9006e332a555caab169f10245d84aab8c864bda345d1f91a2500de16792bd024e02d409c816b08ce05a432e831502ce11a40628313014616b490683930952349c5d88589006e308c638465d99d62e94254931088d32fdc2048b9288cf32cc5ce84a917790c4e09c816b02ce05a409380bd059e4af4320864318a20c4c2dd92bf199611ac5554313824e02f409c816b016a097e2dd8b9f199610249594139824e02f405d82cf186604e48f98c368273049c05d80b5172e102462181390722104c61d4139824e02ec05a8b970812310c16792bd186204e46268589017a30cc05185ad241a30e462e8315189205d45f580c5006e30b40ce825f241100de02e8037032a197410d4139824e02ec9754127859e16b405886410c7e049c09c8c1d22c611b48d94139824e04e42d682cf257a48340a780b100ba119c234816702d205ac5d38bfd014e1a0c343878f0eda1a8436087230e8e2f34236863f0c822f348b183130d162f74062812d062a3042345cc090d1633c2189c6410c6e18fc5a78ca724ea2fc46598cb906262cea5e6cbff195e339c345c0c5062a04b2234cbcd0d1605dc23381270c8218fc3218bdb08d22d448b18bab24a92d4661f9301245111a65ed8bcd01620b3c093868b02ee2e9c0ba8467027216b495e920d029e0174320863f014e1a0c3c786a10d821c8c5a8846922c62f74062812d062a31d461c4bdd97f230041f983fa88d3339c18a846897b72f3405882cf024e1a2c0bb8ba702ea4af45ed8be28d170b3c95e868b179a02c40938ba706be09f409c91f319491a2e5e682cf0272049c5fe84670b5a4af4906814f00ba029c34591f306be3154625863f0c82458c2d682cf257a48340a7805d014e1a0c3c7872308ce2f741fd8cd897bb02b45ee4c55824e335a625c2cf257a3292345c6830f1e1c8c36086a1241a053c320863f0d162d445f38ce71843458c608c2d519d12f9e320864317570c5455a4b51989a33c45f38315046e04b400482148d171904618818112a5160634580a688cf049c09c85ad059e4af4906814f016202b4054805d0c8218fc5d5816702d205ac5db8ba7075a2ff405386830d0e1e3c3b686a10d821c8c37b8bcd08ce458c5ea8bf7062a18dc3728d1316a2129c8a0858106952fde60284a918012f5669384a917a9119e95e83ad062a190431f8d070952340c1a58403059a119a5d3cba704f609f4673846d19e12e9e95e8ca7195e11b45d34bdd871a0f3a5edd275083e32e25ddcba724b52eae5dd8bdc8dcb0fcc3724469987e04fc0a08bdb1756308c8da846918d12f8e2d682cf257a48340a7805d014e1a143be8691024e04e405880ad195e30c45f88c4b0222308c9588c55059a07f40f4854b196d2f762d682cf257a483409c812717fa053c02e83ad17ee05e4608835f04fa029c341878f0d82190431f812917ba2f8c6834bdd825216b416792bd241a04e40938bfd029e01741d68bf702f230441af827d014e1a143be87150d061e3c36086410c7e12a461091631886300409f814117ba2eb461191b5046e3192610c4a9260e30fa608c139059e16b40bc91f3024e02c42368cd697ef0b3c09c812717ee2ff6320863f0b764c3c68392ef24612fde16792bd024e0eb40b98bb704f60c542d6920d029e0174320863f014e1a0c343878f0eda1b0437b8bcd17ee341c6938be39892458c09f81411a262f8c5d88589236a08dc10c4bf7976e09ec18a86410c7e12a45ea834717ee30fc8b18c5c97ef190c0bf892297ab190431f91b0976f190431f8ce719d6458c2548ce8875b49d42548cb2824f16b416792bd241a053c02e8bcd176e049c6158c1117fa09f405341b38b1233a2093c64123ea190c55a81b3239e2edc5e6812717aa05dc1d68bf68367473c0d98bcd059e4af4320863f02f605a45cc8ca719e230845fc846b19d216242548b1ea4b7329c13e8cf0875b0b3c95e85ad029e)) (q (ReplayFast.packedGroup 6 0x135c0f992448b4708ec4c344d785aa049c01b84d7184210745f94553a3aa322226bc12705aa108432e8cca84bf049c16a803704be4c3c23384d70846107c91286410c7e338a26bccb901222a0c0f98ca088cf484c668425f824e00dc345825f24ea107432e8cb284bf10845a78bfd1965049e16a812704be119c3fa873c88cf097c093803700da190c14b83650b6e119c1708ce088cf049c2a986b684bf049c16a83f9010e0174320863f07e6097c95e92fd014e1a0c3c7872309ae119c3408be70b451a0623384d707e6021c02e812705aa097c95e92fd014e1a0c3c787230d021e3433c83f90e8e2f6c1fd8ce908122f8c5d2474788ce0fe45f3446789ae0b5412f92bd194a119c65785bf0d4301a42a583d288cf097c95e8ca707e6021c02e812705aa4bf405386870eda1d1c03483f9006e192c320846723aa32241c39139020e4932233d2bd0c820b9c270846689af049c12f863f052a135c35085b50a8e4bfa350c29500d216b61fc8037116d135e14a92bd0c7e16d42a3930884bf135c1f9808700ba097c23280a70d121d243b7855319423234035885889af0fe412f85e10bd20efc2ad83f3010e017423280a70d0e1db43a386410aa6197426b8c988aa707cc093425f87e6049c16a8553263a097a2a9c127179a2c7a1f9c15b02a231a42a9425f87f2021c02e86410c86029c341878f0d421b040f98c87062a2174096800917460852093c2d507f200dc320863f024e097c66883f3184216b4651858915e201d44a845ad851e16b21f9c7f518fa334432586410bd2178431f8643077e14ec2ad8b35156207bc1f982070b12083c66389bd16a3102413443f399460a3c971425f824e0b542db8297199e0fcc12f81f718f90fce01b82970c7e16d432183650b6e17a42f083bf0aae0b8465d412785aa021c02e8cbd02b6049c6688283014e1a243a4876f07e6330c0358cbd19a20a0c42cc5ab0a620f4a1f9c2d5197a056c09383f907e62d42093c2d5197a056c09383f3a57a2162093c2d5197a056c1fc8087006e017443080a70d061e3c35086c10e46049c610868b07e6328a093c2d5197a056c1df812710b321646514cd7862a0b4c5264c218c8218fc900473d83e61cf25f9d22519952f3601b868a96a30efc2f085e90ab6190463e8cf719a12166043805d05aa4c7405386830f1e1a8410383f9006e190432192bf10b204b406080c502062fca16ac2d5050e01a41fc803716a122de3208643116d2d4632088c7016522e60538cf10d0522de18a885d01650fee1c983fa8b47339c6108bda8aa7056c0ae8cea85ab0b543218289006e0d841bb91d707f2190431f8553130216ec0598c9506be024445e858918f5154e16a83f90b760d7c3218289006e0d841bb91d70c8218fc2a98cd722c633640598091117a1624652455385aa190c144803706c20ddc8eb83f90c8217a42f083bf18220d7c2ad853b117202ca16ac3f9006e190431f855305aa16ec92a88b70b450b562a980370c820b542708cea85ab154c1fc8087006e0174320863f02ba16ec2328bdb014e1a0c3c78723116e339c035916319d22d44059828505a92d46320863f012248f445e48b797b6321c32085e90bc218fc32183bf0a76156c45b88b9166a2ac40598285194e0aa410789bc9187190489c8b508aa70fe401b86410c86154c55a88c3118e02cc18a92d68aa716ec5e6806b0b7617a42f08552979b0fe401b86410bd217842ad8cef179a33de29d8b38979b0fe4320864317562f3226bc4d716720f0c57a43f387e60fd267ac71319e31e3c3914cef8c82190c55a88c3062a32bc167c285059d0b5616a8ca699cb0e0c0c34cdd98f630fc5cd4cab974a30fc6534c75814e486c07b4c71814e1a04342878d0efa19bc38a807700060f1a634c641227230e2632c641229931761698c518b12294261dc06918b930462f485e10c7e3042372c6a10d821c8c372446d852a11b254bc369152d1b960ad80870dc9304614585b50b72155a5fec641081244e45ced1fd17390fe632e83f8979b32e40488a83194207bc9484b4f877e106c0938cb090c309d413f8c7c8d170a442d6465d8c8200dc27043f98cba2f346088c3b10c233ac34583f890c32d3c043815b062a21825a7c0b5169d2186693827d0c7e19048b18d070846017405386810f1a19e44308ccb08122f8c5d848618c7e19048b18d271a0e108c13e805d014e1a143be86b517fa349c13e8d07006e01742f485e10c8632642ad81990a76076443082cd05a6041c6024c3b979a304465980931506326461d8037050a2602608c65d179a349c6898c11017602f405a8c4919962ec48f08ceb187e32cc2c4831518a1317614380b298ab14cc55e4c518c7e190c0398aa0989714ec55e4c3f850a4b32608c65d179a344c6088ceb187e0fe664c83f90fe930fe5e6868b987600dc32182890d160d82608c65d179a349c20f808700ba056c14180a70d061e3c35086c10e46304495e86e51965304632e8bcd1a4e107c043815b00ba0a0c05386830f1e1b0464c8c111966162418a8199043530465e68c990cba349c20f808702b6017414180a7182230ee0f98cca98230244340878d0cf22f34043863f0c860a149668231176208dc5de4bfd806e0a1c4c04be384762ef25eecc8d0a6616f464e473d8e7a32125edc35f19e12f363218129099a) (q (ReplayFast.packedGroup 6 0x197a078c0370c7e190c1fc80a9016203c45ae85bb08d21cf2078c3f9016202a401b863f0c860eb45ba80f108d2329a078c3ad0b7649545ed846507f2321c9338ce9006e2dd4078814f015a17b42f08589116e0c0c46192f3238e018401b8b75010e2e9405b80a70d061e3c360807d042e012411f8c60918705e466a8383060d22de0b38950875b0eb401b865b17010eb61fc80b1015218fc32183ad02d622dc61f823510b2097a45bc3f9075a05ac2f685e111860c0c2dd80ad116e471c2f685e1060622dc94b88e6875b17b42f088c3060616ec07883bf07f202c4054863f0c860eb411a885911b300dc3208b6716b644fc1698a7e875b0eb418a88d913010eb663d8bf105a60eb2461c3f9016202a431f864302ce05d44618a4f002e011411a89bc949f02b403e49bd973a2f9c2548c4718912606320863f0c862944526858917a9230e01b913f16be2f9c5b58c3f0e8f05045a946b785a6190c91144d7815a00dc8e38b6a84bf00dc09ecb5302822d7a078c08707f2053c9158c112452119409e8ce9190e2f6c6739267072614ec0788bf9018a097c2c48ca719564ae4630803d001e19543c786830e26029c91380b71731097e2f08c8718222f6c673853b0bd2156c31f86430d6d03c66088bdb01e2059c9028c390952097c2c48141195504f609e8c111a3248ec2f085e90ab619045c98129167104f61fc8c110bc217a42ad85ed137a0c0c09e816b1302135c10392b90e8e230c617814119b9230e1698bed0b7a07c460347478e8e2f743a385bd24a11d1e32086430e8d135e2f085e90ab618fc32184d70b7a230c6468c7b193a0c542c48c54930317842f4855b0c82190c6508c091a1e16f41698d2b0a6e1d1e527812914f104f61fc8c11016202b4054863f0c861d1c4c0813d0e2a08d2461c2d311860c545f844d78c7e190c26b8a83862a314245bc03716d60c5445b49bd87f2304405880a90c7e190c0ba89810e8e11a409ec13d196511a642c823487f3190c1fc863f01220a1423449818bc217a42ad80370c822d9c5c68b7d227e33da42cc01f0e2b005c03c468ba46a026a1fcc3f90b761cf4345871510b233546728951806e2dd403588d180fa011c02288e690b317b42f083030c860c5442c8c9518020b4c52a4859862a17b42f083030c8218fc321885911a22acc32e858905a63282468c8590c82138446848d997ce23462548bf705a6326242cc3150c8218fc3218a4d14a212a42c484e11a4d1c5634585bb0e7a17842f4863f0c86156c42c871519d121662f085bb0bd2156c345873d0bda0fe41818643062a216464a8c011a3248ec1698a4e90b31a2c2dd88590e79230e31f864305a62ffc604865d189522de01b863f0c862d9c5ad8c5d17191a2e2dd873d0bda17841fc83030c82329c63d8bf105a6135c1df84e1075b19041d68a7e89af17a42f08caf0ab6135c54346678bda178418180370c82190c5b38b5b16ea44fc66b43f987f216ec39e86670d15216632084e10e8f0c5431f86430e8e162456047479a4e12a45f3473d9a0201fa38acc8719ce2f6c29d85890d6f097c0948abc8d1700dc320863f0c862dd45c08b8d062a16245599225227d1a068c381008ccf019c8c3810287f300dc5b58067010104f62f485e1195e156c26b92fa824f0114033807c806f00dc8de813d07f200dc321829306ca0b840938c1688074aac974837705fd0fe635b8667027a049c01b85ed0bc2190c144836106ca0ddc94082fe85ab0174053805d0d0a1df43488c0b01e904f6093813d0d6e306209ec13d024e00dc32083f90d1601a495e829d0d020b5431f864122c6024c09380370c86100c01b873d237a049c01b805d0c82304c5f4920d185602f421180a70d0a1df438a8c65071a0e5c60d83db078e11ac2708c268e7b00dc632802b02051a06034829523ed0b5627082d487f30fe434592bd0d6e1a0232ec65d18111c8e6638ca30b123342345c13d0d6e199e09388d887f300dc8de813d024e304c09381ff0b6e30a214ed31d25fa328a09ec1270cce00dc320863f0c8616ec14e8c1917b6023c09e802b176a0a741fc8285194d0a762dd80370d164af414391bd05391a2e09380370c8218fc321868b0e46024c8b1840388063074015813c8e471a2c2dd8037237a049c01b8c1d0d0201ac167468b806e190427085e10b7617a41df855b08ca049c01b805d0c8218fc16a868b07de024c201802b071a0e5c8d18c1b185648e41ed84230792234c38a877d0d0a029c05a840917291a2e2dd8037237a1a2a35bc03723791a2e2f085e9077e156c09380371856303c340853b01220a1446880b28d03049c8d3429d824e199c01b8c2b13020a7232ec58917e1135e65c853b18f5119e388866e87f3049c01b86410c7e190c60c8ca7011e485c09e42d582be058c60291bb184d097e6438bdb0c8217a42f0863f0ab6339c29d8b34824f049c1fc864100e62bd2093c2d5024e097c26b835f0fea119c0f9925c89af097c09382d5006e01b432586410c860a5c1b083650b6e260432e82e1071644e467084d68cbb197426b81f3248a326226bccc7083a332a12fc3f90c82190c12f8bab09ad16b61b48a9089af049c26b930f0c8218fc92a8bdb19d6458c21188c289af097c093803709ae01a42368295130216b4673841b19d1135e01b92250d022aac26b4681824e) (ReplayFast.packedGroup 6 0x2d7c3a3807e80fb01e4321828906ee0d8405491e100fa04f661f825f002e44dc01b813d16b901f6321807905120ddc1b0807d055e02b48e380818c96487c135407d806e020203cc07d0466072c03c407d80f2477c03c8037046201e401b83ad00fa0d2495e829d0c960e1c03c81cb011646ec01b8b6f24922d6c5af805f02be47645ab80c3021646f40b88b87083a029c342877d0d2203d407b82cd099a154a1d6c1cb17010d2603c91bb0bda1784181864b00fa0e1c18343138186042c07a407d80f2477c03e408196d616ec2c48b8c80fb01f40348079010201f495e8079006e2e045b585bb171a162401b91bb16b62d7c31f895d021647645ab42a3811e05c4059425f8c7e190c8e2407d80f2477c03e4233806e2dca03ec07900fa00dc118c1cb16e901f603c91bb0bda1784181807d03970194040c08f0c82190c951407d8246027c01b8b6717022d7c030827f011605542dd8b8d083e16245b59207257230fc11b8b6316a602dc01e868a80f301e495e807d0e7a020401b8b5d243e304c14a8c0d137e07ec2a38c28810301f403c92bd0b761cf203ec08100f200dc03e8b748103020411880788103020403c92bd054608ca083c1670165020603c8069006e02044688b748103192c040838700f24af40348037020e0c4c5c0410780f202043258387020e01f6034807d0c9201140258418820f4af401b864316d62dbc5af865f062a072c1b4846d16fa16dc5c58413151e0f645bc408180f201a401b810701022dd2083c07900d200dc08380811701041e03c85bb020e08c60348080820f4af45dd828700d200dc2ec85e90c7e190c5c68b6b083e162418a86e50f1e1dac0838b7d0b7a169c5c5853103ca44ec0ce8b790a522d8c28a8ab8820f107c01b85bd0b4e14cc5c540f1a482086a03cc0f100f2303c609803716ba07b490f8c0c80f303c403c8c87020e32f210ac2910b69041e01b8b7500ca07b403e804918c101e63208231227201e203dc4ab225d01e6078803700f62e0403c80370fb901ee03d8231006e08540838b8700f30194048863f0c86487c1d68078820f17b42f08106846700dc5b5913f17cd041e254855322960c0a03dc0f1006e01ec5c08c95198e487c0f68c6c80f703c41b3807b006e190410a83f104662d9c64c8065095223048e3810684670fc412f836700c2041c8f792c924d9041e20f825f012221840ad80870c9618fc32184d7015e02c4083921f04da1c541194107a4de029c343876d0dee0d24166810711b10fc612f8037171a487c234425f812200dc31f864316de487c12f83ad802e0114935823284bf00dc89b8b6e842b097c078864b046217b42f081670606085446c921f04ca48ca12fc5ed0bc2097c1d6830323de23621d6c25f011a01ec078829900ce02ca12fc231228e0852118c0f10c960e1c34485a3016202a432580f1070e01ec31f864304be05d41fc8231046a135c12c83ad185e30cc0f68c2c875b08dc2f685e10606154c255886102b6021c31b83ad06d202fc93c83f108d216142bf865d169a2fbc5e88a608cbb01849084469994207b463c43f98bda1784181864b070e218431f864307f211a46178c31189a2fac1698a8288d3154c0ad808706d202fc93c83f10cba017c05386870eda1bdc234858918f61ade1698a6088d3056c6508cb905a649ea1fcc63f0c861c8c95f92e684bf192c078838708d2097c61983f91995168e32580f1070e168c344ccc718860da4320864315ae04a454c45a381e222dc2d1922504bf192c078838704be47bc01b864116be44fc1b48ad684bf135c057825f0ccf480c47345a38c960e1c61983f917e5135e048864b0c7e190c8f3823087f319042548ad7030a254a1e7c08d0165072e01b863f0c862e345b58b5f0b120c5454b407b81e218fc0e580910522190c11a819f003e005c1d6807b006e49b45b343ad803e005c01b807d16dd072e07885ed0bc2168c0e58c9519620eb40b383030d6e30021d6c037170202b432583870627310c8e383ce8397168c05681cb02ce05ac10a84d7238e199a10ac0f1042a0fe446142158c9609a42f685e1060600dc3208b6b194631ec6598bf109520b4c1d689788397168c05680f10c9617b42f0838708d205d418181cb09ae0c548e380370c862d9c5b78b5f16b60da41698a468397192c07883870bda17842d1863f016216d423481750606154c298886102b6021c32182690b6e254418a8983039630bc1898b9a839701840cc81cb03b207d41698c068397066403086b90d6a1d243be86890d86086c10a83f10476072c0534951994631ec0fa8cb68cbf192c134803716d6197c5b745a381e200dc2d187dd970232c418a91ef1962331c325864304d22eb411d898c879f32c4663864b0c860f3a2d1c189116d0fe618a80f110c2056c043864b0c8218fc32182690b460fe411d80b9130e1f744c584a907e23264053819925c9168e01b86410c8644fc2d18b5291870c543209139006e192c3218b6f19960194254921f04ca31644c3823f238e2e7a45bc64109c211a232fc0370c862d7c1898b528b5b1a1c05344698c9603c41c3846923de192c3218269173a0c544c185ad095231241898bb08b5b19043218a91130e0da411d8b9688d300dc320864316d62dbc5af913f062a16b21fcc64b04d219043218b9f176212a44c383ada43e))))) (q (q (q (ReplayFast.packedGroup 6 0x21404d42178112085a096c08702590f2603183c887ef022c1fb43c780c60f1a1e6c06307990f2e03183ca83b301840ec40fd80be03f207bc05f01ed03e602f80f881f7017c07d40f580be03d21fac08b07e90b262ff82c8858f17fc16342cb8bfe0b2a221c5fd0885111e2fe8446888b17f422244418bfa1102162c5ff0589086e044821a8c4317e431043178c7a0c5a258c63b09610c6e31e831a863318f418c46258bf2189221fc5fd087d086604482188a3f17ec28f45178bf6145a28cc5fb0a311d9e03392028e731e1439c469b8f0a1a6a3acc7850eb11d463ca877a8d9b1e5436646ab8f2a1aaa007c77d001d1c863c6920a8e131e3439047078e121c1a378c7090de11b8638486e08da31c2436846bf8e121afa358c7090d611a7e384869e8e9f1d443a747438ea21d0a399c7510e651abe3a886ae8ec71dcc3b347618ee61d8238fc7730e3d1d6e3b9875a8cb31e7c32c475f8f3e1d8a37ec79f0ebd167e37e859e8edf1bf43b8470f8dfa1c3a3a4c7490edd19563c786548e1b1e3c38646478f3a191a3c9c79b0c8d1dee3c986468ef31e6432347758f2e191a2eac77b0ba91da63bc85d48cb31dd42ea459f8ed2167a007c659001d195632a800e930f0c540ad827b0689260e062805f23d526060348bca92f317fc92c44af8c7612ba4a8c09122e5239e048917091b3014c8b2452b8c0614aa0f1c06903c5164e31f859283d701a40f541e780d2079a0f2c06903c907a603481e8846b024411a422d812208b2117c091045d2346048912c8657190c195462f8c0218ba22bc60508ad12f632084bc8b2f18fc2cb44bf8c8212fa260c641098112ee32084ba8213019c084410380ce040a297c6030a5d14b6301852c88bb181422e44598c0a116222ac60508a9116e302845a8b2b18fc2ca45918c7e1642318c6010c6118ce30086328663190c198432d8c860cb2194c6430651230e0479126826f023c09b4135811e04d209dc08f0275130e32084c287a701ac1e9407d87de01f212fc09104bd230601b9260916f18548bd4861873a453a3eec06922351db601b8b8c8ed700dc5c34747806e2e1239ec03717011cae01b8b7c8e4700dc5bc4715806e2dba37cc03716d51bde01b8b668deb00dc5b146e5806e2d7a360c03716b51ae601b8b568d6b00dc5a946a5806e2d72351c03716e91a4e01b8b8a8d230a5c05946899b321a1e0a08d3c8d07354c0a18d3c8d0339e40a18ef48203059c03391d2814f029c0808fc5228e400409f92951e11168e282802e8203040405385a30d021a0c342c1f31b0d1a0e033868525261a0a342c13f03e63662341c1f31aa51a060338fbf1fe204fc9498ef48ccf0cdc13245a3814e07160b392628203029c0e28fc5024e3a0c2d181010bb30504800410180ce059c08045a3818e050c78441c5814e168c03385d9024e199c0f681c51f71199e333806702024a5c32f4667818e197e32f8141027e38ba32fce6302863b522ecc06702ce1a022d1cfbf228e3fc409383ad828239e2053c0a7075a423c860858583da11b690f905c875b0eb47e2907921523dd4043815b062a09fc0cc82d30b090eb68f783ad08da07b490f903e88db0f4423644a782823d2a236d21f03da3d6a1e8c3d103da11a689b80491f710f46169815f0332022413a83150b090eb60328fbf1cf2050c9018ef48693056c03082d325610b5e1b482a4814f029c234423d803a00ac1e8419b810e0eb2053c0a7069241e48388dc11f7e3d9c13a8089062a017405e815b018a0fc416b82d10bb204b425285a31fe204440cd84d92139066e0628089191e324c253846d043608640cd823c8b4709d42d184d48cbb44e484e45a38d821e3c37985a289ab022426a446d8d861b043be878f0d221a0c23680f68bb30c5404482750d4a1db436284d5843608640c88195046e482481a43f1818a056c05e805d062a022413a83f1025a0fe484e84d5022244f47f844d582b6017418a808904ea4ac434986910eda1df436286f504320a7c93d43f987f203f434a829d06950fe626a92a706950fc602e80890d461a943be876d0d221b149588219021a08dc8f88ef486930d241f8827f010e056c1fc83150332086c360878f0de649ec1188367060d0fe629490a8814f11a4053834920f241c46e08fbf1cf209d40448315017a08ec10c86c10f1e1b4c0a08ff107f209d415245a384ea0d1c1fcc367031d029e1fc8469010e056c053907920e237047b38e7904ea0c5402e823b04321b0c360877d0f1e1a4437992b124f604441b383c5831e3fc2053c15b010e018413f85a31bbe42a47ba8e83062a066406280b50066086c36186c10efa1e3c32c86b50d06003c0ec80a7071a0f1429890c907ab01ac1ea45a384fe056c0438529062a06642c2c21b0aa71b043c786f3069514a60f98dd288db13540534469a11e4304201c1f31bf10fe67df83f19b0e07cc7e243ad825a086c5e086a486930b4c7ba81f31ae10a763a486f8846342dc0e5c1f31bd904f6842807f85a63df203ec0790bda178403e91bb080501f603f807900fa04f48f091d70ccd04f603c91d7238d020637e872a80ff08cc03ec07923c20a24321837706c202a409e864300f20a241bb8361015a01f48e3807905120ddc04082ae80fb01f403c828906ee478401b8b6700fe00dc9428b6303e216f45c5407f806e) (ReplayFast.packedGroup 6 0x3ce459a8fca8aa72d7c032828904f2066404480610aa60abc11b8217246e4b0c5b38b751faa05dc91f8b6e96eb10945b9c5bb1fb12dbe75e8fad016602345b5c1451c9d2d9e032828902d246b25afc1531f5a497c7e5455386ee3f2a1e7c3cf1bda154c69e865d0282366232ec3770601154e1bb830116fe1cf432e82610f3911a623492c2879f154c1e74a97802a44da2a9ca970aa52d3627c91688aa702542a94a97a4be48fc54b43cf879e47bc2a94b35a26e00548d543cf82d20a2492f83cf1d0911a61579237046e085a1e7c065079d0a9e10c80a7054e3f3c6c391ef1c9e11a45a68fac88d347bc72784691e72452c4dfc3831f9511a6169815f166a09e40cc80c301ea1a3c91b8217047e11a2153c219014e0a9c341809504f206640a0865f1b32405418a821b0d8648641a487671e951a0e04a82790332050c4df8df90d060c5410d86c30d8a486498283490202452c6b849bf937e48fc78e49bf84f2066418a821b0d861b1490c9305069226fc8a5838302023c5a4dfd23f1d510a9e053821904f206640448061054e2d7c5ad89bf1bf234f418a808d04361b0c91b921925860d246b8806716c702cc0ba8e0d084a16ec70849bf84f206648f789bf1d112d7e153821904f206645af8df91a7a0c54046821b0d8648641a48d71020f019c0834b5f843209e40cc80a700ca47bc744831504361b0c90c83491c7e059c8a580b30f5e0e0419642a7814e0a2c1538b631bf234f418a865d04c22d7a5b1c553055248ca5adc15b02a240524dfc65f062a1d9c10d8e3f0d861bce90c83488cbb48cc8ed8d99009a26fa153c0a722860a9c1c18e85246637b210cc0a71f7e2d6c73c821902822d747f842199f7e423c838831504f61a046e08b5b1cf202d4053814102863fc477a865d0de60abc11b813d04311bce7df8e79014e05047f8838321091976847805d0162197408081868cbb423c0ad831504f6021c379930523da48dc2d6821b0cba0024252812c827b1b1c33e877a82030d9c1c18987059a040409e465d85164284212865c96bf0cb42ca892096b71a046e080a7184640d40fe8b5a96bb0dec1804b5b8b7a427a5abc2610ca51a067df91ef0d012d4e1b182b922b91a0691f8680969f0d440594af1851249da55cc1770d211e6e27f859683970e3c1e340a7814e072c85b468582e6019c34843ad8056453a17bc39b07790bbe17b82ef0be908c627c85968397029c7e581cb028208c20e5c0a71d0a0eb405391ef039517660b9846c814f029c3cd86851f8a3a0c92f85d88d0b1e6c1d68ab915e21a147278b4d828a2cd691f8ebc95e307cc0f68af0963f132422b4af1828234f490f8e6c9573029c1188ab88f37029c8f7873d15e241e47e28ddf24be40040f781f721a2411c0278cc50f3604fc7844af1a3de1cf405383ad03da07cc0fa8dad16fe361c707804f04621e6c4df8d86957b18043294ab9a4be3eb21d6c3ad1f7d2ace23580fc95630b0407249bf827e354a118c3ad014e07b40f981f5137e08c46218c411b323f94804902500921e6c32f423183ea07cc0f68ab1247e1cf45bf8dad0462383c029879a9563497c555ce85152f050c78b49bf83e626fc92f91ef04612a4600f81c0950713243294a7982d20622527c1a3039126fe8f78d988f3f0a5c1b14689a2a614721e2cf8b22763e3a1d6c0a7078a3fc41d686891b8207fc84f81f90f3d26f629383bc8f3f1e7c81a498b82e6498a3cfc04f210a3254648813f0f363bd23cec4150ca51e6e3c688d901ca148c06685f505ca18a418547198a4e070a369c39507791a268f783ac8807191c383836c87370e6c1cc85f4878b421492f80a6860305a40c342a58dc61b5a053c0a7078a0c041528fc521523a0c860819902863c2413d8315059a056c10d86c5260a0d141b3923f0462377c0f79047061e0f4630b805311b24b2a152c30107a20a9473e8ffb02823f0a152c3d1078a09cc1808199080648dc36986891f9e3eb47278369016e08ec1524689878a0c040f983d10aa61a222c2c1412029154e91f865e8807085c201823b1c9d0f461e283d103da07cc81f921f1ba511b6063810287a30f1418080a7059a0f4423681ed03e63ee490f8d8688db066413984030d8a4c140f681f30aa611b46fc4553930e0d9c8a543d1878a0c0405382cd0aa63f3c79c83d10d09154e0cc827308061b1498281f30aa616146fc455384e60c540ad834a8807086c10b831504763a22180c3c5014e100c18045298222260a180c2cd21823f140ad90a9062a09ec0cc8300880747bc1e28529078a47bc20180a689ab086c91b86f28807100c166819904e607cc6c3831502b60c062a9821a85f30be42f3830087e31c641e443c5814e0b347df908f20e241e418a827b07e239e411d82190d8a4c144c3836706d20f121f8cfbf211e056c838827b062a41e405382cd23de37041f88ff106d20d14379923709a90fc67df83f11ece059c0ad831504f6061c26a83670d8a4c141a242d580d20b521fcc16307f11a2e042868a8f3318348df454980d615223cbc089255d0fee04583fa8f2b018c939478f883a489a3c6c05322bd1e1688b91148627054c189477d80d602ca3bdc085177904ae31e812a8ee700dc89f477180a6070203bc05d00ed163631c858c8b1718e42c544ad8c7612b228dc5fb0a3514762fd851c8137)) (q (ReplayFast.packedGroup 6 0xf7c86242199d2214ec7454127803a04da080c16d019e04d2073c4b51185031e0af82d301e9029e09a87f901ae12ea03fc0a701ce01fc83886731ba6031c7fd811702223bfc7b781ef25be40fa063c3d1215901fe073807f00e2031a078c349031d031e03f80c701e2361c7d68065016e471c72740f1818e01fc0538683247e366405b8d3d009a105491f8b7f0e7a2d5c8ed40c7818e049c46c40c7824e3f2c09382611bd901fe10c827900c2022407380a7060200dc03f80f1183e3eb408b81111f963af479c80c725aa4b747e78fd502aa0b7c7e98421250647245be82790f2a2dca078c07f0602086407380a7020203c42ec83a0879f05cc08143a1874216f423443a182221a020cdc451093503c605380e704320c0403f819b01e207dc32e40f182020e840bc80c701e22df41e740f196b606640309015204603c421285bb204d0e8623683a0879f09e40cc831504361b1498283f887432d6c0cc8061094e03c41e7811107410f3e18a8279033201840448f4b079e408a0cdc07f16b6029c07382190602137c0ba84a7033604440ba86818b7a07dc7ca45a38a0e168a2a9c4a509b5066e0cc8279062a3d2c062819b09ab129426c44a7a02a04447c241018b7a040408b846983ee4092080c1f71e4901fe10c80a700fe26fc0c380b102d2059c0b58fcf1e723f545ba827903320184044815f08d101fe05380e704320c0403f8101031d0e867c984250b763e5a080c27903320dec1c1810121ad0d2602680ef099218141c0407f87a20d240b3867d07a20d240b390d700fe061a1a4c3491ef901fe0cc8279062a086c362930502b60d9c1a2914700fd0d260868f168603086407380a706920e846c38d99060237b46c382790332129c6fc828906ee16f470782af060e16ec11b82cd1c22085c29a86c324e20762253c27902a20664030831501e2129c10d8d710d8a4c143438279018e1354033808d16c513560588109059a0d2a253c19904f20c5410d86c5260a0b4c1fcc17f130d0e8691f83a11f5a3af48f78b6a874347bc32f4349843209e40cc80a7074248fc6c38349030e09e40cc80610112053c0b4816702d637e46b88e0d062a0f3e06282d307f2066a1d0c3a107a237b21d0c3a107a23f2a1d0c3d104c10d261bd8df902030c5426a810084c347bc555421981ce029c6488fbf192a1a046e0805d04323fc405d81170222421477a8f67018e4b5496e908f213a0984210909505bf04148a782df05d60a9e1d0839f0be909867f8815101e2065481a8c23094d0866842812787a2029a078c08904f60c5407840e7814e0864073812704c2374c05a8e7d03de308c81f4261a47e049c1538fc2824f039c0538127006e02ec05a8261183e3eb472784150702063a130c0e7024e02d405d80a30432029c1308e63079e154c0cc831504361b0c90c834925a238fa1e7c3cf0aa72d7474443cf83320c5410d86c324320d241e743d18706063a130c0e7024e02ec10c80a704c207bc0fb83d118463f921e8c28906f60f42130c0e7024e02ec10c80a704c2308c0f78fe484c3049c10c80e70146029c0f78b5f04c2066418a821b0d8648641a48c230aa63d6a1c0c3810ca519762de90fe824f049c32d8d86824f039c10c80a7024e1bcc5b7923f1a7a02dc6cc865d1bd92dbe8f78ded05120ddc9428dad03e22e12379c6f316de2d7474280b720112dbe92f865e8de747bc5ae8300824f039c09386f316de48fc69e80b71b312dbe093821901ce028c05391ef033237e418a821b0d8a4c14361927116de031c5be81d9130e0d9c5c08b858b7a383a5c0c1f10a6a36b4708828b25092df616681048de7049c053821901ce1bcc46cd23f1bd91bce051923f0aa62dba093c21901ce028c05381270d07197c8f78300824f1a0c46c86f31d0a049c6f646f383321bcc5b748d98332154c5b791ef1d12236471f4b6f833237e46b888d9862a0d24943821a8de73a149198237042e1b0c86b86f31ef90c066a9813f1b31039e10c80a701ce2dbc46c90ad05123f0c1bb81ef207e4a1473e837702820c047fd48d981ce42b40738fc304322dbc05381ef207e308c73e8b8102822df47fd8383061e2364183861706052e0681f8c231cfa3f0c0a18efe96fb05042a98ffa96f301348b04b6f81ce374c339cfc3247e0a9e77f91ef028639f2073c219014e0a9c33980e68cfb0dec0c5467384f2066433981f70cfa16f487a467d86ee0a241578237042e1b1c33e877b0b7a3a3a5b3c06702e602ca339c28903de19cc1bb8b5f9846414a339c1f707a34a142de906481cf0a9c07380a707a208622c2c02901c90f460fb85bd1fad0f161be865281cf0a9c10c81ef014e039c1e2905d21ae3a242c2838302863c7418783d1060d0f160538219054e07bc073827903320c5410d86c324320d241e284a78cbe129c96f8e6d02823f92253c4a71c7d0f1610c827903320c5410d86c324320d24362930524e219cc05382a703de039c1e78101229607dc7ca8f7d1c7e00cc187830700ee18b41668f9103b20f7c1f2853107890f3e1e7855315552cd62bc830e8aa7059c67243cf9c7e050c75440e781ce0986611905c81cf00dc13c8199062a086c361921906920f3c2a98c231fca31ac09f8ee1018e01348ed80e704c22a0a2a9c1671846339482943cf98463d6a153c219014e0a9c1e78d870aa6) (q (ReplayFast.packedGroup 6 0x45f425788b28687178c2cb43418252231a18bc60d0bf218f4049808d0106024404788230f261d443a787812266188c23f8317115608c44534317856e083c18b8fc11eda39ec85683430682025c0a08c31083a13a2411c093011a02442cd88c90462226426483b50831091e16d85f90c7a11ec2448247109a183431187810ea2167446447a78b5e16fa123c4890f4e1ccc21d863d011a008c009882301c603b422085c50c46389c1238780904712244268093012208c42fc863d22461e0441187508f4f17e431e87890f26448c42242db98f21f6c3d382da99473b3475b81411c4d1e9e3ed847b18f220dc3f7808f0f4e04a479980f30fd932860c481811f4d1f663c086d924fd0b6e3ec87a7056e008c0098091011e1fac07580e1058e1b5c37182db0fd9326616386e10f16188a64ac08d002602440128c93838e09aa648c08d012209a2647c75b0db9318619b8c60990f0acc06e82c698d30acc16348578e924a0a41acec50282387a40bc6030ca511ee23d830a90271e0436c8978901713cc28c47ab812231a43d5814102863b223d5cc69011a0244711813f1cb1184e215844088f702ac01281e318f211ec309880b0f5603743ff480b906e008c00980e5226e02a440587a90f5e1f1c09488351026205c0c48c74906b004c89b8025011e3cc46ae81d703de07dc3e68f2f1e7a15d40e3481785a607bc0954813811a023c6be8d3105a605146c183791af1202e41b80dd1006205c094880b01e6204a405c08f1aba01d440542db856e0b6a309c47b106e008c00980e5015600940f18c790c2620d464887ae906f024c04784c5190d20d6309802300260394055802503c644dc63c80a903120604647461388f6008c00980e518f20234048808f106a1eac3ff8857056a0b1c36f86690d5e184c0c0812100ea20da309c47302262f340a38129108511ee3dd8613106a1eac3ff883b056a0b1c36f873308f620fa42bcc99192a0de475247bb90ae1ea407187ba90af037c06e880e8c27215c011801301ca31e4048808f0f76215440782b7058e1b5c371888d05b7184c0798c9905b5323e7638d471d360b4c0f98ecf06ee3b2a42bcc8f10060acc16386df0e661d5442b4c8f8046004c07280ab004a078c63c8c8f192532760c08ed6992b3a6470c81411d35324e64882b70122023c64a82c70dae324c64c80f305a6228c0948eb099333a7c18a8e98992b023c40b8813025203cc74c4c93856e1b8c92983190252228c309918299230adc04787a90f8e0b1c09486d71d323ac492982d30631323e055802503c6024c04784c70982109c15b8023002603940548189191e0b1c36f87330eaa110424587c088f710a423d8440991f004c89b87a90916060476b8ec71a8e18b40fb8ed8991b11041638c898dc21cd2643c42f098131f60098025038131ee046809104d531e60548023021131d6046808f1f423ac40a28e44894f129c1354c6d8ef21d6c28b4c69811a02440478e471f4605147594c61811a024494e4c558c7a1d42411c7d90b36208a18bc63d062d21263708c548cd719ac3c54845812602442cd859d109208c44224c5d8ca20e2a62cc5f90c3e1e043ab87510b92146262ac78b0c4131460a18e64989b0a340d281e481eb4c6c8db80f498970a1c61f42478bfe1b643a8824705950c5e2cd820f0f22494c18b4c49835606b42fa4c47a23211fc2668c438dd21d2c2734c41811209c49414c3f833a079261cc383055d30ce20f83930a760f32618c0c5180d30be0b78327026930b60b480b298570a141288c27833e08b2610c4f30a390c0618083c6983f38c408a8e18983b09cc13b8efa983712a41fa4c1980a603aa60bc58907ed304e14482ae98231d3c3c94c0f81220a3c0594c0d880a38ba605c29303c5302606180c51c35301e02f8c74980b015c29381c69803015c0174bff8a022ff630c85f497f309c40ca8239042d2fde0b680cf02112fce0a9921d01f52fc68bb870297df0d3415c832897db13c428c4755885211d422046fd8dfa1d52077c0c9026903a6077801501d12fae355874a97d317bc8b44be7851e0d8a5f1c42f08a90e761ce83d497bb1abc5ad4bdb8af22dca5eac2b30dc20b125e8c7330f252f36262842f08ad1bce2cc86f297971cbc3ab85170b9e10fa5e0c42f08b52ef631f8652977713e420091690b6e16425dac42f076a116a5d8c7790ebf1d8c2c646cb8ebe1b2a5d6c3b50a592eae112832e974b132c25e4ba389f216425cfc4c7080212ea5cec74b09c92e6e27e802e9733021c04586c508561cfc3988440972f0a3c1b04b95830a13b25c9c4fd09f600ba5c6c42f09752e2e15480b2970f0cd43294b85920a0db25c0c4730c452dfe071814a96fb494c3544b75844a164a5b9c4f90a552dbe3c882b524a60c6a5b5c22506512d8e15a831a96bf067c11746f3811602243794b5d91da188a5adc087010a2aae0c18148937f12bc3b4873e91b30c6c37687698f06188a379c4f30b191b1621584b08d870a3c19392428d0f00540e04683898e1302340c53d0ec21da2339c3150695197602981c68bb319740ac85d88cbb197479a81611fa119760af815b02c63cea2ecc15d02b63e1a253c603038d11a627f859087f309d41b49283053a0d121e8c0b9074300fc345434980720f6c1e4830188ce01da16fc26121960f94861426187b6) (ReplayFast.packedGroup 6 0xf8460ecd272225156660e855907c2349c7954ea38b7607cc7864e9f8db20b2a2accc1d00d601a477981f71e4515562ac85e30aa9307660e806900d63bcc723c5bd03e63c1a60ece4707b630743f84e9da2da189260ec0210022181430183bd17ad1fc62de85b700d21fc477881f31e091fc62de8405082610443298ea30fe23a7c056801d066e04d40c581f31d9638940a08eb48fe302b4034806700b600747768e9d1dea388405e8c1d083600cc3f88237066e1a2c09a818b02b2054c7d047f180d23bec77a80af003e08b42ca8eeb047616243f84ea3815a01a4033805b066a0ccc0c58e9f1d8e3bb474e8ef51c4202ec0a98c1d083600cc345814104763ac41928eea9d3f3a7c0f98f0e9d3f3a7c0f98f089d3f14ec1408423015e007c1c985a70afa162411781f31df93a6641e88ac9d230f7c8784e8b82224012744ce8907ce0f6c8784e89a1be0f8487349bd804200444de4cd999ae3362663c06b00d2420c0fb8cc70b7a43c2661c527198539367268fab02863982726c145027e3932237c5d30b8e11ba742c06b00ce3d240868ed29d07131c0934e7b88021642456c49308fa22b2736ccf507e9399622584989cc70e4c1fa4c3182b230c2093c0ad024d396600e801101c9391e05680650c8238fe26e876a9c731e04708c6d90589383e0dc89788fb31f643124e0d9a6234ce6a38d2d02823512698cd311a66050c6bc4d31828a04fc6984e078376167428f4de5907a12826efc28104e637d42dc8dd69ba70f0c70440998b3a02621c5c337055a0e2a687c06700ca343a6d6c617060a18c26c3c4631ea50d261c783489aaf40cc0fc90769a0307b40f78de099cf323c162488180d2019c0328dc31ed204447f947b58f6a120424a88808f6b1ed423e87bc907b349c6738d01107a21d403490a303ee07cc8898d2b8b7a434a680cce7107a34046954d3d8e1a0eaa695c87500ce01a47b581f703e63e742de8f789a0320f42318ce710ea01a4035909903ee07cc88885bd219921d6035806700ca384c6ba84631c0d20f66738d2b00ca34f46ab8e13107a21d43de80ad00ca06140c68d9c907b019c0328d75060a1ef441e81131a020de46ce4d5799ce34ac69e8d57060a20f40eb88b71151355e43a8d570f7a02b40338185031a3d3a6abcce710ea02b40c687bd030a04548144d3d80ce01a403290a31b8a3dac08a87bc9a5701946938df119ce349c033806b21ee43bc7c083df08c62202693c0ad09bd34666f781131ad1339e05684df19cd343e6858d0f1a9a019c0328d13821635a2687c0671a1601946c84d0b9a16044408b8ea29a173b340868f449a0f007400880ea9a0719048c24ce78faa342c316801d002233fc67380e51a05339e034806719ce341c7b54d0b8faa019c67f8d0b1f0204448064d0b80ca37c2673c11119cd340e03380651aea340c6ce4d0780ce07dc7ce4d038216355a680c06700ca35d41698dfa99ff02b40c44cfb8c2e18c267bc1ed1bc933be8bb874c99d714dc6a44ce9876a126a673c06900ca3fd46ce81f720593396199838699c73c346a581f71dd93386644927e99bb01d46c84cd980d201946dc907503f240c266bc1f303de4102668c06b00d2332e27b8556998f01ac0328deb198b07cc85a4cc38022007c0e344a78c9e129a65ed1371977005c0f14cb98bde17cc0d74cb3846a08bc15c8cb1866a0caa657c16d020532ae1c783d7078d329e00c8021004e00b48908458994b152c61f4ca184ee02e49174749a342078a2d3c3f70b4e1d243944c8d895204b2612c16305060d2a07ec159018a03f25f7c3a50be92f2e00b80e490af09e40ec42a180c614ec045858903320a8410b86c90ede169a150c2a110ae169a463c3bb00a614b22c5c7790ec6162a451c33317dd223644680dd01c624f2446c90101be286234ec69d0291213632183330ca521161d4884389e6145a2e2c5c50b8e323241fc169181d208e1d48bca8fdf100420c424f8b3a06dc14f824e8f37024c048879a8fdb43a46fa83db21e51f6e6dc908107b6420a3e3d06f210a162484647a383ae422a274cc6100fd0d0e06d82c8862f17e42498b5c80ff01fc4374247812602441a1420b8c2213d4897407f848e01fc4704209848639ea04cc1b70a3d01fe03f809908f6082441b820a841301fc04c847b0412082e054808f1146136c41f420988f613a203fc093011e132c03f84c7097d01fe04c847b0412228c4118093011e024403f84a90152023c65087c08413228c3f68091011e083c0948fc0824b1854318409981521f6c26d831708f631e4013808f229e062442187c701e63ccc0ae8093011a020c0488129024a1fbc3d184d303023d0471c8f4b1e920824105809701320e4c8f147c7899a1f1a421c08f1f9a210c09487c6908703cc7c0483f82523f32411c0ab0fff00940f147db88f620dc274c3410c62131c049808d004e004c2bc83bd08310d060548093011e179426f84c2862f18f43ed8845062e210c41b883b0bfa1e4c399883f0eaa038c3ff4317825212943ed88450c7a02a404784db107e12bc2668743184a1e4a16dc1bb0591091e16d85f90c7a091c18b884510761e4441b917d108604a4257883e862f091c16d85f90c7a11ec63c83170b3a1d443c08341224611fc4464341906e0d0441b88c718f211ec16d82470bf218f418b859d0f22)))) (q (q (ReplayFast.packedGroup 6 0x22a468141cf827a01ac1f081cf016a074474484131d0d07460e780bd016a04f41ed85bd2166104c73f41cf827a0f6c0358069039e0d1474441cf839e16f46618cd8839f04f41f081cf080a43d20e7c13d07c2096c034908b03e642f40f7905900ce3e0c061803500b6022c20d8393039e1a3c06390db03a2403c18981531a46074c91741d1815a19f20e7c0671f0601a484580af00b6195461981d1039e42bc90a825102a6057c157900f06f6436a2acc16108d603da1a2d0810b7a07cc859413d99fe156412d806b1522401c6a98fff027a01ac61e80650e5610545ab413d80d639840338f49018601a47f780db1d0a02bc056801d1c9a04d41888d5b2026057c13f82d3018e1a540f7829d1fc60d141b382af046e094409e8ff89ab700740568135062202bc0358377185e3fe497a813d80d201ac7f7819904f202d409e929a9aa71564548806b00d207cc7f74d45828a096a663c0ad003a004475b91da97533a0c3294a918ab2096c056806b003a2a446638ba91dc2131c09b8e4c9a474864061831303a2003a5d4c06b028a2ea2663c06b0826105477086050c0233cc1f284991a092a462ac825b00d601a46918a91198e16f403581f3028a3a02548cd2304b601ac0348a91198f051473b4a918ab201ac66381f303de07dc54890cf04ba418a548c6510c9e01ac032872b152235148224d238ab2348c12d4d4b83de4112548c0111521351605783c5055d348e00891db027e02b40358069003a098c19a81351f6e07bc7de455980ca01ac12d855919fe365c0a28d3b00ca01ac00891db046e35146918dd09a8b019403580671ade054c061810b01ee1a3c91b80691b7e02b400e827903324a6c1888135027e3612691c01123b601a403580651b7e348c12a8dab1a4f07b46ee4d2380224b1a619c08903321952454c0ad003a0c7c09a45598ab2096a3f8d1690f8717bc22d47b5876a341a2acc06b00ca1ed470284a1107a132c24d80671ade036c2648cff1b2e042c26687c3085e12ec150c40508b5096e03580650ab23b3c3f88c3304b6348c035806900ce019493282a11b7a35b4700846b0a6e07d46ed85bb0aaa22a2150d26500ca007400883d901ca356212dcc330fe21564035806900ce019402d823316e237ac6dc8d691bd21084751816108d60e3c2db85bd1bbe1fb46eb853b079a1c6c6938d37082a10243298ded1d660a8412d8dcc9a4f021413980b90b01348e72c8d5098cb09cc691489f899602b403380650042007432086c118ca468c2358773113d348e13c8dca986701ac0348c331de6348c1f38c3300d639647238f228487090c04d4d2398661fc40358e591e3d341e27b916899ef1e1c3124c3398660f841ed87f11d9e019c67b8d07022249947c64d07a4ca33fc80c4cf780ce3dec67f8e8a986715643f883db1866328623587bc9867019c72c8ea68fe33b3c00e80111a46019435c8d071d520e9c2ac8067186611ac6a183e10fe23ab2619c0650d7215646838ea9074e32841f087f118652d5e05783c516ae0aba619cca1084201a40338ef91d5a101420981611e4a38d41c98cf71866349a67bc0b5011601a477c80af00b6007c389922d19e219ec91783f70ef609e42be8237045e3c02650c065084202b4034806700b600746a18d4919ee101420981611aa634b41c98ca11ab214dc3c7871319e20fd425284a9026e3512650c06500d2352402d85b70b7a356c6a58c33245a3282683cecf0ab2132c68384050936104422584bb0826049c67f8e989dfb1b841654efb9dea37ac1f290de9deb0f7c1eb8de89de3182c3114ed5830613b2767cef11d9e3b541ef8ef51cb207cc7854ef580d2396477b4ef180d601a47788ef39cb23bca778cecf00d63bc472c8f069de307cc76a4eeb8c4246641634ed59cb23b52770c06b00ca1cac3294dfd87ba0f8c6fe4ed580ca1ed46aa4ecf80d6019472c8ecf1aa235541ee85bd1ab13b3e72c8ecf07c20f7c2de8f289d9f01ac79083e90b7a3c8a764cec922020fa48814ec987ca0f9c8874ebb87b60f841ef91048a3f16740dd82cb191e147a75bc33502693ad670483d71c013ace00891da9d53008400886050c060ef209cc1390df13a9603e873c9a0f114c6834ea39be60f646f44e9d8b8e0b1a74cc06b1b8f3aec76981411c59349e7518f2c99ef02140458d2d081a354a60ec4630f7915660328559107a3a6472c84a11aa9233638b922d22aa48bc00280f6910313cc2cc85188f9713dc295458799ee371a2accde50b0e15743e583df1d3a156232eccf10d6515663e583df07b6161c2ac883d00d2007c60e88cd1102349c45685270cb9349e2db9106983b01a400f85730cba22b645681ef03f216f483d48ada06e07cc2de9048910320f41ef853b0fa233fc44047cb907a22b42c3806b00d2425c2de81f32195161e2ac883d0f963a942c38c1d115a349a60ec3df1839161e752806900d6155441e85871d520f6c84985bb03e6431a754c06900d6155484d85bb03e6433a752c83d07d20f842508d27815a01ac26f910c8f9715640358d271d4a0fa41f387cb1d5233fc80e4ea9907a01ac2c38cff202d1f2e1f3883d00d6019c75485871f1204443e54ea987d201ac03481f7212d1f2e3e885650f953a9641e88ad00d620f4250910e9a4f20f41ed83e107be349c25091049a4f0f7c41e85590b0e) (ReplayFast.packedGroup 6 0x2ee435b8bc89aa7024c66c8d45183a28142fe89f1830630844f883449a8b18043298c491a8a094c11a85771a970a442df406b855a01aa5f5c18309da2fac0a34bbf81c6060c5df4d45989208d428480af0bea03540174d3f834a0a3411a4d2381c6060c7664d0f81c6060c76b4bd7971e2ee402f8bd680d70cdc0354cd9802e005411a80b102692f8606480ec95db121c244847515d92f66243847512651f563ea894308fe24ea44dc5ff01ba198c4468cff123520b60b2818a80d709b40cf81c680b710242638641012608dc19a8133064e194c66c801101da1014416889b00d601a4032805b1a1e038c5ebcbe117a62f5c5e48bd916aa058c01f827f084202d43454d0f81c62e3a67fc59916dd336610e8131016530be1478c2f02de334600e80b2998f286450e8c210bf631c2661c63918e316646384caf8af20c2489b84990fda2422650c4410ba60b1a5b7c63d16dd32363c186ac98e313cc5d848d9856a2362476c8ed0c49314630689e493e3290c2cc8a3a93db27c42cc89ed223a27724f8c9f1223a278261eca390b322902619ca010b3227f2610c63d0c7227c24f3c6391485082e2fe8a0113ce27e44ff89d30c720adc214820a983b12242458906914b060c1a245a7883e169a3ccc63d0f311e8e2b387a28ce709ec33946918be22292121c08d0d2100f601e824298233aec764415d82ba3232422c59910891fbe26387ee91270a24616479784f61e5a1fdc41b07f51e5613e87948f1f018c3c741a7834e224a1bdc17106f52fee2cc8c209753033c657479f82ee1e7a3bdc0b50ef5227e3208643027600ac31f87f9239605bc03c472b815a0194035872b0c82227c71f40e782e2039a468c28d11a12d661cb845a96af12f42f9915c9523021c0448b62937b0a44059424d837609324a8c19d03c5239e2b181b70b3a2fb2456c28703d122a62b181b70b3a080c5f687570d750c060148015038d00066388001000e0c02452c32b06620cd44a8489385ba079a43ac19d03cd215e2f88556907b17cc17f481f8332215a0e8c1d118a23eba3f6cd0b1bdd1f566858d691a16044c6c847d18c3213dc2a8469180ca1a423dec42f09791e860b880ee8e0b17d41cd86c18a0600ba1b2c36506c60ccc8ae467d8a8a0f5233dc1a511cd0f066ab81f31a950dee25b84dc84b70894132413d850e0792093c05123b5026e8ac818680cf019c032809b027a0dec093825b19fe357a12dc3db0cf6019c67f84111e8d049e1bd806700ca026c360813d04b60f6c1e0867d0ca6019c2638127082238f40a08f368cfb105433dc3db078219ea12dc25b0136019c03287a101360dec032806716b21b043ce437b813604f412d806700ca33fc33e83db1abe0dec03280670f42357a33eccff00ce019404d813d04b619f43828d5e8f430514697470580ca026c033825b1a8a0dec697467d87c2019c67f867d0e0a3d442de8cc31e8607e479f470580ce104c1f08705028a3902382c067082601a42de8cc30e0a07bc0fc8f608e0b019c0a28e3a8cfb019c0348f651f1a16f40f98f708cf7019c03286c10ca50f060338ea917f50dee663813f1ab9026e12d809b021a0dea063c4c908b5026e1e080c704b6026c09e837b02161284032862d19fe19ec1ec8d9486f7031c09e837b09410f06063809b24ca0f0221fc42b087d0f06063809b027a096c1e087d5021a1c1433e84a08e0b008400883bd0e0a3344315849e8e0b01a4032867b0e0a14dc67f8d8c8e0b224c070881e8cfb20f423583b5114a15bc33dc06519fe367a275c72f0e9613b21e0c0c70942096c085813d06f7328441e4345982213b2189c153017e301a139c1c10a59098630286010931074e203865283a3051409f8e50818f096c063810d027a32840e880c704b6043441e87d083a304f406383df04b60f8431287890e9e074475d84131d2a051427641d1818e04f41ed83df00d216f40e8826103e642420e8c13d018e0f7c1f086250f121d3c12d80db015a104c0e98bcd09b607442358e93028a13aa0e9c069137a22b20e8c25b018e04343de40c784b6031c09e810f1839031e09e80c703a20f043de41d1818e019412d8cff0f42366c09e81d11c2a0f646ff8413028a34fa0e8c15300d201946e180c3015a16f46f08273017e301c23584df10e9073e1b884ed0e9e1c12063c06504b6042c67f8d9a8137096c06d809b19fe343a04dc1cf03a2026c34b871b027a01946f4838f1d46019c6b480691b7202b403585b70fda108c29d83cd08d6137c6f8409b80ca073c18980691b72019c6b4825b0186031c6f38b71046602b40e98d370136101c32983750315074e20a81d2862701940e7813d03a23bd46f7825b00ce35a40618d9102a603dc2358de483a7194c1ba9144813704f403281cf1bda106c045825b03a237a4021838f1d46019c6b480c300d236e45b8823300b6025404d84190ca2377c2de8ba91bae360405c81592585074612d806500ce073c6b480c300d236e45b88233027a104c69b803b080a10446f6841b0726026c34780c703a2379c0ac8d811152194a04dc08500d201946dc80af00b6007c678867b0caa30cc1fb81931b9a15f46d3822f046e094404d80b91bad07460e7806504b601a46dc80671ad22dc42098d37027a10140a28d910186031c07b8de708c611ac6f78df1107a44e424c842f0d06)) (q (ReplayFast.packedGroup 6 0x27822e5c6df0dc21ccc32385cb0889120e2418ae493ef15dc4fb4b5d8bfe2d72520ca3902022902008c40700212d4e09b8b5280770ae41ac83288023004419a803b17ae05bc5f24bd7866a2f5c1944011866a00ec0088be5a2ba2f5e2ef8a928023004409b802b23952d46194816f026d004626380110c062a4a00fcb8b17ae06f4132401180760cd45a884090022007c6494be18c7213cc2cc8bdfa2a614625ecc2b31c712d4601d83350126131c5ab813117162d425ebcb8b005e0274134458b8c7213cc2cc858a96fb2df45484b878202206a5b1c4c9080a1154218842f23952d663c086e92231188e3b48622964b13243028a938c862e1a49ac093005e03945ac48d98926125c49a46ed89ce45ac30f46079652311c59945f7866e2af2150c45b04a7032407241ad8bf217ec51c40af885e132425e80af01920a82057c42f099212f45e98cd907fa18143208093015e3124303819f035a2eb48ac8123040e0fbc329825317ae2f6437681010bee2bf424988d91526060c5ef86228ddb2d2c5828ac116c61bb43c18b2497bf2ba43c44bd99486040451d4bd78992185410a85bf0c4e101422a4b258c42188c2b5848316492f4e3208bd1899218145c3487180ce21c25e4c12916c52e763748b9c9633036c16340218042472a575c475164d17de2ff8cc3168d03b61878c5a80b700ac00c80ea8077016c2fb803b01d9095e31c84f50c121ddc58c403b8bfe081c1f7803b15d6330c58a803b15d60fbc10385ff19862ccc1f782070bfe330c12b8aba95d72c6c59d820707de2b0412bc1290d8a45fc5b140ed8bee016c575803b8c0634fc8b18237179202c4137828f050a0a443fc91cb005600641d2839701da44dc296825904ae101c32986a50d721dac91587150d6a493c98783f300761a2a575c20707de331c2fe8aeb14852f2611a802d23952f0e17e8bbf82da033c09b4bb98c462d563c086d90e5e3282396d1190e5a1d5258cc7810c412a763a887750f0245dc74e8620947b15d427b89f6945b15d46834a1d97a21112504c62d1b2127ee56f8a9d163527de30a855093c345dc165493d8dae0b12482c0f323011e8e2458bd88ed33a7c3c0474183060dc2331ca33145627dc52245f780b6198c516840723960e5c1d282510a5a00840498b8b0056006407683a314120cd43219163040e0fbc55e86530b7a16ec2fb85df0bae44dc2a88cb1189a0cec1ac883f0e821da4661888d17862d540fe8be48ed327ec3b447418612281449e87a28cc7016c8e5802b003203b41cb83a514120cd43219163040e0fbc11b8123064e04dc0b68165145a0954128852d16321d042ff84070b7a16ec32991370bae1544626866317ad1e161b889050c411d061cb83ef0b7a1d043c28a1c8f4728f44f087a314812c662038abc945b016c11083350c8610241368a2d158b180c0e94a2d8ebe472a4fdcadf177e17d23a0c741127b24f46618a2d1472288c4fbc183188d1d7e00c81c68e8330cc4fb89fb13fa1b14279875f0e81282619a821d01260ab48e58021005628242038643016645641a885df19612826193813702ca0e1a06ad16b0c49016e263805b097a17742f78a0914422c6c2ff8641098e081c1f7865304ae2b1406a4acf8af214aa504c05b1412131c25e84370bde17745678b1907fa024c5dc89f1015e067c5624bb98c82131c8ac820707de17f46618adb176328645944b19898e190410383ef0ca6095c56285fd15d7330c51d4ae98e9e13b2567c05b098e12f452185dd098e19043298337153a2b7a562c4050a592a765968a1988ea038c0c184eb0ea902be11a80af005d282626384bd0bba19045c34769959e2c64585918b0c1611fc3b4870294032e1489149f1877227b60df852c928345dc163493d8bf217f450f489b83620b2a3f6c05f17e51f5631c8bb08f0b28dc50887850ad629023c2ca01146e28440c183a920311ade0c089268cc7223466186628973111c105cc89059504062fd8cc280d7060c0a3405b881212e426383fd0c82081c04983ef00b61014105806b0bae178c32982570a5a28842ff8b1b01ab18e46388b1480d734fc66c8be1185e0404320806b0c06194c19b8257105a14b429785f10af20c0c89b830909321f543f6894480d730bc69f8cd917c20404091864100d6351441686b70c9e312411a80af005e035489b8303061212643ea87ed1262250449e8943127618e42cc860b062d1ade10386b71a7e1904329914f046e44dc44d8bd68d6f308450c8a1d140e27dc50f85fb0306166424983448417016c69f8cd9080a2f842048123098e0ff432082070d6e175c2f18653066e094c12b882d0a5a082c24d87851a1e17f4243847515d22bac67f8a9c8f0b1e140718ef71e1607b47714785890e11d4562420b8bfa082c57689f11409082e2fe86170c2a082c3c28183184213b41a2874b0dd627b23c2c48708ea2822105cc3304151ade69f8cd917c2024c61781010c821adc3018653066e095c416852d0a5e17c42bc830306122bb424c8caf01c63c6235bcd3f19b22f840498c2f020212e4320806b105a35146a98aed0f0a193c6248235015e00bc06a83030612348c35b47858c82194c24c8bdf175e051462246b7812633646a28c2f00d634fc5f081010f0a038c35b8c49046a02bc01780d506060c2424c8f188d6f177c18180e317a6) (q (ReplayFast.packedGroup 6 0x12f43ea83b51406116c06d845508e6048c5e9859b135227240358c8d2339280e27b857322d127ee56e860917011fa643085548fab00445e9842f098a12f43ea87e913f62b84262842f097a048c2cc85ff0c721e4c357806b01b6115c23988a493f71f545a347e982460fbc4b78a39140630f40d686390eea1e4c52081830eb21abc0a3814901b608fc22d83a717f51f565e980110fd21f5456d85f9133627ec2b58acc8fab17e421784c5097a048c31c83ef10321dd43c991770f061abc3ea8bd908e62f3406d806a97b3447c31281bb0ad626a23eac5f9085e131425e812317b2036c22b84730fa92f6631c8a0d8f261abc03547d58c7217e43a887010f261abc5ae89c70b86060c55587d504760dc240cc5990b36271a3f4cbd30fd2004450285f90c721e4c35787750eb21e0c21784c5097a048c5eb8605012601ac06d845708b611cc1d383b722462064421856b142920663218819141a27748ce82b917b228d25f8c2b906ae0ca25e9cbd300212f6630c870497371314217831780ae014c22d401180220c5c58d4b578c02190c15c86170be92d4e2f385568e87166c3a846658cca188218bc3170e86180c20391cb152609ca3a1c01116a60c5c3a18b5696b30ae4198474387de2c442cc86390bfe1e4c3a19119161d2d5e0088b1496a700445104ad98b3a1d4251bcb590c3d21160708440874b1b841d2472d80ae0ef21d2c5c70589004618b8011136e0e9418b80111486038c3964825904a2b62396c5fd16762d144e6863b0376167465743a580220c5c4db83a501c60c5c422872c93f706ec5f0472d87de2ccc3968b2893f3037c48443a5862e28dc00883a506ce101c6de458b8bae176c2a843a58c7217f48b183ef13f61dd43ac8731136e28ec2c585a123960e9469189f71ab627e251bc31707de2d4c1b38333002227ec51b84f30c7217f46618d6f040e17f43c8917d1466279421586c50c1a44bc09182b122b92d4e31c85fd146e16643ba87591ad2343c4fa49a7826e269a51bc317002226dc51d46638cc628124fdc7e9136f09cc8e549a796a60cb24b6c477134d25ae15986110cb11fa62cc859b12d51d4e30489de8e6b126c45b43178e6a131c4fd8603109a00445eb831715a228843f4896d08e6060c27689b70ea51fa604983fd0af21fa43b181b1030625b423984ed0e961b6416580dd11d50c5e26389fb0c06213439a8ad10e6a00441f78317146d1d8e297852b07722e6a2c6c33b232d0c5e2ff8b1b13622c7457386390b36060c24986470ef21dd418b87070dc21d8c3c185c306e2163411c911e946f1cd451049fb8e6a131c00889fa944f166445249ab88fe26aa50cc47f142d27ee5108b1b13622c542ff86390b3206ec5f087790eb62fec2b68b1d0c0221345738ad107c622924b6c5790c5e178c4b649b78e0e4a2239ac011098e1cd4301884d136e038c4fd85fd15be266c31c859b0f261ccc508c75515a927ee4db8011098e1cd4301884d14221e8c0c180e313f617f431c859b0c8e1e4c3588733028e311c2204a11943226ea4dbc4c70e6a180c4268a05002226da4eac5790c2e270e24d862e936f279c2fe8971148628540c1859b1aad25b620291688e832f64891473580221d0439a8c2101c617f4263896d138626dc32189cb18e226624e1c643168631c456c496d81c617f4412896d136f06ec2ce81c305961b8432380e9178925b607181b905961b7c3998755136d20964e18183036a4a245f882ca8e6b18e4008874101c617f4412873512da16643ba9177188a038c634897e92db1cd431c80e30bfa271c2cd877522ee31a454247358e6a211631c85fd0b321dd48bb80e303720b2a39ac63901c617f426387351926166c3ba9177036a0b2a39ac2b907de271c31c85fd0b36191c358877522ee038c16582c70ba21f54103823f04722dfc89a812306760cc234fc7350d3e048228ac2cb058e174c2e384450a2a1882412c01118421d062fe89e70e8225b451b859d0eea1cc450883a922ce289a3a0c9e707de33fc3a08a3b0b3217f4263864301260fbc4ea8cc30b161dd410385a10eb21cc44fc8333157a2d5c4128a130262211415591ae93f327d41d4916713f136f65028a451a0f180442649d58b3217f43ba87830eb235a44ea848922451d0651d85fd0b16341c3a04d538be60cc23a0c5fd0b32191c38387750eb216846a98dbd0aee1d026dec5991ab5354e51f8a150ac2211267fc9e707de33fc51d85990bfa330c3ba82070eb2228c6a9856f13e935be2cc85fd19861dd41038759114627d46b4c56b108933fe1f78cff0b3217f42c587750c8e16843ac87071aa615743a0c5bf05361d026adc5fd1426060c6abc4870689354e2fe8be1108a35160db89649a4725c44738a3e9a0f17f42cc8d069a1f17f4683c489114933fe2fe896b0b36191c383890119b305fc9444cc785660b125f7c3a317dd32be77e8646994306c45f24c938c8626544e28c7186662af2623c427024612f2622c1bb059509ce016801904e530ce2ee865297ab2f543234c2f86660ae41a6832a84e70e941cb8272984312245f9c0e317712c2e1598bf28907120c5854bb98b8a2ee21b7c6b10e0e060c19a832f0652048c19d8aab06de025414d826897e706c41624bed9d863b6c0a08e3697cb13dc2b9852a97af10dc09984bc95cb06e45f649e18372) (ReplayFast.packedGroup 6 0x280a770c5af0b253b6e047809122b90826853820920793a9e0498ea69d9f05dc1954ec9861e43e209cc71500f204e437a4ec389be12fa75dc2850516164a75bc4f917ca16bc61585929c7313e42958e391d67015c8b447a78ae61e9a755c0b1055d30f68e680a504761be20d0c5f1034230f2754c16f0dcd1a1e01486869d4f0e5c0174e999d323b5c6aa81111d5516a62d4876f0df5001600287209d47030c07b4e9d855a09b274cce951ae6045c7a64e95821604346cd4e93851e08d209cc63f238204e2745c589042d0f3e17f83cf05f5299e2498a668db71b6c1624e899bde42e40f990869d0f0a4c0f24e85852e16d2741c0b109bd2a36561833d15193a0627c8ba30b2e067c1164e6187b23812533ca630912299a72cc5e51269394630c899f0be9391e50a874114d1169e2c485a69c83159c5814d57836a355a5a7cb4f1ad138fe0da89789c7b0bfc71dc0d30be908b62cb85b1045938e627c8597258a14aa4cfc2bb1c71095e2fc825688ef267c23b4dd7938213344dd4b4f9bae2d3a71cc2bd005d380614a81e49bcb137c6efc0b10b69376e8448df103e642ea6ebc1f903da36e26e6cdf3217a07cc8454b8189122e026e5caa912f228825b7c5ff16dd121e2438a6e86d3436485c836920152b8e19e89228f471e8c5714dbd92a6335e266894c969f41d466b8dd68003018c0004b3180aa03aa56fc0cb019a17d24d5c9ab20ea07dc6eb49af861e2b7a269c4d30c4126ae0fa81ff1b71122e1a78b4e88ef2cc42458476933f26ac2468479133d120e244848288ef24dc23b894a92db26bc4b689b89adf40f482d858920a535a66d3903103e64102368c63916351b061838630849f239c368824e8043008428c45018a021b026adc3af08b51d662ce875899ef33dc28c47598bf606ec3ba851d8eb245dc16582c501b6174428e845a9aaf01d46d349bf88fe26fa4e5c59d0b32272a67bc75b19ed348e30a85770c61343e0dd8cff837225c2621c48118864462673c10d1eed14761d3851c901706e440546d18da21d72405ccc7191e202a661cce7101522a60eb88a899271b6434c453d83ae14f25f7cbef2395323615383d497c317ec5f04c71809a03aa623c2950e9130f68b4805703812b8e61e8ae3090224c24dfc60b137d311606981048ed31da488c4c3d88fa125449d4c1d893618d2238c42d099a11c25fec67b17f70b841944be7a2ba2f9c1954beb8c722d2a5ecc29503c52f4e0cf8996973b06141b84b9b8c0613dc5fe48718c7221c2535c60d0c1229aa5c0c4971289121e2438a6696bb0acc30682d8943328645098487143d286660e8a18968b0b041944aed95da24cc598c94309022c32593d14f0aa92c663068609150d2b7e08182f8948317e43a84a31895e13345ce4a0d9466133451548ed8bf223b24fdc32b065a024416049e1811e02441964933892e11fc249893285830afc160802e939313f40d749b78bfe45424ccd1cb0831265e142822e932713345ce9118931f11cc22e48a5884e174c452495d85620b124abc5e5089618ba4a0c1b5058924d68a78556914b2c6422d48718c762cea412c1b5198d206638083708fcb190c01782bf0e091f8e06e82ca8ed31ce439f474b8c1a2a2a0bec17d0b82173464c4623a2561e042e88e108043171c673401f8ed21892008c011003e00820a3c0dd0c4502be0c08146803f007c521874b0022131421784bd003e02bc30384c5085e12f43028a9302461f8c3f2859d104a20644cc482581ba23ca40cc06b13c21ab23f2c82501ba255a3f1c5ff15be27345a281bb0fca1f8c03547e581ba25723f1c6ad0d6245dc32385cd05911d2e00884a116c5007e008801f0043008426491cb005a00ac00c83a31269007e00884c5003e10bc25e8605152602bc40c874a8fab063c80f474b880a004400f842f0c0e1d2c26284bd015e18e422a8473147617ec4528a048e9700443038405085e18e4262845508e617fc3a8874b09da22943c8c181125d15962bb85b30aaa0a8614385be815f13142178579076a14bc5cd82a0803f00442648605152602bc2b2801f0c7225bc2cd8a3107de26dc0d6879122fa446451447858c32140c2fa4565802202bc00f87850aca17fc2cc86390eea1d643ea83a703722fea3eac607099211542398639114a2b823c2c011164a17fc057801f0c720fbc4db8b31138a166c3c8917d22322c9a38fc0750241198e8ae832b051e08ba057c0af003e004430383ef0cc502be0088607015d05f62fc817c8c0f1814264884c89a718243058b2a815f0044057801f0b3218e42648565080a134a2b2c4312395134e2fc877522ee115422d847301b63a745ae40af803e02ba1f5c1830f0902be008860509922a4c05743a18be20ca2057c3ef136e2b6c0c18606803f004430284c5109a004400f87d515c213141da842f08b6036c22a8473097a048c5f5401f8faa004431c801f015e18e42fc87750f060ed4501842f098a27ec22a417d96ba1dd42e38940815f00441da842f098a116c06d84bd0bf2048c506401f8faa00441da8a03085e131422d80db08aa11cc25e81310246024c2cd89c9003e263c3f187e5132e46742b287810f0e1e24355871f0e9e052c0a380b702fa264c27280b309a60fac13783a0803f004421784c5097a0ff40988bd701260cd40578871003d2726008842f098a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ac048857d0b6a025c0c6853711a906366da85891b91025e055802503d6024c6fc8d711b82397c1698846801302ac0548091011e002404b85e70c320d9204bc4c31fa6025c004833b1a7602ac054801301220094047855d031a17c427f836510e223846d68631038e0d84701832f055e0bb423588ab114e1f0443b85fb0b3205fc20142ed9b6237140f68de2831b002405580250aba155c176855d0aae063400444c38012024c047855d1af6130c2f285ef0be6155c0c6ce030c62238204bc0a909be025c05480230205025e2988d3b012602340138013011e35746978d751ae212a4210839307ea1c9491683cd0792050c22f83d91a8635cc6b684530779002669d8063012602340418091011e23846a78c791b2635ec2ec818d1aba34bc6b28d751ae212a4210839307ea09ec18a87290e4e020436391fb0b02057404b80090f2d06366a788b3011e36240468d410152368c0c681411b3922ce23588b29b2714c4049808f1bf2360c6bd8d6b0f1e37ea6bdc0a909bd1e3e1c9841b095239b43c74d4f811e02445ac855d1b5a353c0098025038e024404788c910de20c40dc8d7a9a9f023469c80a90046004c0c38d93028a03946a74da39faa13a26bdcd7b062a368a7eac091011e3f52196c091011e0cd41964fd586660cb269dcd3b11c13f4e05484e09bef0c546fb4e03815602a4048808f05c20d9269dc08f1b0a023469d80a90aba380c6d681870282365a701c0ab004a078c6df80131c05382e70585351b7d380e0f881c71b5528f67e680911ba2024c7018e0b0b12235c51e88ca858700b401582c29fa312845f147c389920ed43e1480b8b32202a7e7c02b086a3e2e3418f8b09753ede2b68fb69f9b0244049823093db0eec4f64fcb89fa06f45d64fc584aa48ca7e1c6051f8323dc7dec0e3121d38463ab85d19c22174428d4d3d896e44e207cc0c301f1315e2de8c56962718043028aec961b34f43384a2983722c4a424c60d1092331a50bc5d10589119e2338f64804316740104a0b844a228a49dc605127628a424880dd142d27a64f4812914152bae0af8ea29453180451486010c0a3ef45864a198c1a2e124b6c6010c0a2864301896d03762bac5894fbf8c0618143694fbd81c2252a49dc60511ff23fc071893a9eeb13247ba453d8c2214f2259c8ad0b7d0e8e1d184b323953ee656f802e9c7b0bec17f81731c7a040a3d0c6830f4212ea010c1bb00410bb617681e29f6f06e40104faf89920ed422a4ecf82e23b3a443c1d7110d161e7d785871b653ebe7d781f303de412a7d7d03903f241f209cc64b04ca04e27d6c42f1ef93ea63028641098a194a7d3c60b099a45ba7cbc65104d13b8602a84549d8313fc7704e499f2e3b047244fa38192033425e4f9d8b5e11a24dec09113793e5e0a28e489c8b051409f8e449f2b435429b907e9f270a4411a4f398c22075c79c4ec78992117272fce5f212a14cc8504e5f8a6e14d48854e4b9c96050c09f8e5e9c97392c0a28fa89cbb39747104ebfa29e006489b4eb19c623afc0a08ed69cbb3ac40a08ec69c93397409f8e489d83050c7d34a399db238d40a08ec093bb05140a18fb092f706d40db8a38901f203c4ee81b512f5203e0dc81b712c11fae40787eb037622423ffc7ff0165346668c811d02223dfa7adcf93023a3d6a7c9cdaf022635827c8cdb307be418a07bc0c501ed3e3e25281368d4b227c3524f8d806601da18cc2b706313e2e0b881349f1305d493141c980ae00bc1d981c89f0f13dc2ba852a834b069414681e29f0b07a405892629f032a5c082492583060604492479183061e427bec4010d05188e14a81e88043188c2e180208c47188c3104f7b899a139a0e4c05703910a961528cc69eef077c0e04c598bf631642e185c117bd1a7e34f84469eeb18fc55e435586aa0e227b8c33725693dbe29d853521e13db60b2808f01653dae1c9841b00c6022c0ac85812586020491b83f502524a6a7b3d1a103cd069e0d383d5191a00b417481e6995710846554f6588360e4c1e3437586ea194a559c16115653a8608b81111d413d7627c85929e873d0c38047bd898a1ef27adc1111eb93d4e84382d321b13d3e26584e69e9718742504b7589fe2dd27a1c6eb1e853d2609484ae9e8f038c6344f4185663d027a1c2b506313d0624b8c989e7b13144264887856e0b62033c067110d3cee086810b1b3d196631e82b50cb11bf66dc853b1bd514fe37e853e9e730adc19e82d89e6f0ab42df4b6b866a2daa3e1c7c30a593cd65ba822507413cce2a78e008ce7056c3394f2f82163cba421c5991085090e0bb824284b70cd412d403d817200f25f1c4c517c506b62ff81ac86d717e41b54f3180be48521fcc15507f1233602f88cc9e5f054c7514c31810e30c256cc5fb15b13cb6071927e9e4b466c791d17924fd2e165c286209933037464c4f21811a024c20c4e61811e024c2604dff982237fc7308e149e3f0b942fa4f1d8bca179c06c4f1789f60ecc8b44a678c32155a243ca67090d3c3e21784330dcd3c3627e81bd0a553c260b286e6951b2a345704f0784d609b429682a909fa13e411a4f05a0d238540f790a49a2709ac13682a904692f9e0b48be685d70bac2fa4d0b9a1636446898d4c987b1c5461e86b49e030f0c5974eff8c7a18e45604efd8c7618f455a4ef5876610c422d4ef3876a) (ReplayFast.packedGroup 6 0xd860d081c28683196c0fd42a589ba025c059420d841a18bc1a0849a84830dfc94f408399c6020c6ac81f31df1020e04181f51a9107ee2c381fb054a09042c381fb054a36921adcaaf14ee0cf456a434189be13640b88fac83f7161c0fd81fd03e236da120c1f51b41084675d85b10b7d08362f284d903a3137c0b88f7c821318f455240eb8306466a004c0eb0212002430e808d0046004c04787a901ca125c0be81d1103a063425141d18ada00220bec1d11d6103ae00480eb02fa06343e4856b0f6d05f606e80090026008c0728109041a1eac0468211030205f470e82410682167c33f877b226e351a1a0c013004a142c28981c71d89084606e834100110836499800881d7004c01180eb06b604243dd80090bf202443d5821106c208342af83731d820d9431c85830ea21e4c4db87750f021ccc15a82b322ee145442a883b05960cb43f543738f9a124444a4361811e04240468013004603ac3dd8eb10012187424e435b86b600240848013004603ac7e687bb0bf20d841b2c89909221f3a1b0c2110f563f34055808d011e18e42c4858317da1dd48bb82cb03622f942da435b801204243dd8fcd06b62ee444c435b8026008c07587bb068308443d5858302f90846049808d011e197c75e420d8f921244448418d89920ed479041098152062204bc0a90126023c761408383ee07fc7764009804e453c004403386663b6a00dc5e70be21542004c0090152023401180130122009404788e10422006c0fb80330106324413581c7030e039408480970f76397204bc1f70036185c2ae82110066020c64880a9030e004c01180e5004a0244046826b038e042463a809719960d6c0478837042604a41f08882821302ac012855d031a0792041c01b042202ac15781fd03fe0174049808d0106004c0488025011e07040849041208e3ecc8228e692076079417382e108360e4c1f080b50a623d5482183c902b209ec330403383fa07fc00d8617042202ac0098091004a023c2ae86310066083415781c102123ecc81d82e1062a410a106c6170aba18c40ff81f7015202340118013011e03940c3820d04ba0d041b087a902fe3b2c72d81431f490d860ff801300460394046808f04260f843db817f01ba3b2a1a0c0a9030e004c01180e5011a023c40387b301ba397476582e71d41083605481870026008c07281fd011a023c10688070f66037416cc8351d5d0836009802301ca07f4046808f041a1ea40bf82479caa3e7c0a18ec4841b07f4009802301ca0234047821307c21edc0bf80dd1d8900ce0fe81ff0152008c0098033065a213c40187af01ca061c0bf80dd1d960974762403383fa07fc02e80ab0126023404180130122009404782af038204247d990451cd240ec82381e505ce0b8420d8393016a00cc3cd8f5516b2410c4338159018a1f8413d820d23c5006e00d8211060d04260558013004a0abc16c401b803602a405587ff0126008c047855d024a18c41238341021213842da81f721123d8c8428fbb21064234299878e842315746d684e9003602a4055855d1b5a1ffc0098091004a023c7ea83650bce18c41bb821105b30704152c1f703fe07f481741eb90ba083c45e409785723b6a004c009012e02a401180130aba0b646d68657030e03940f5882110f21f3406e82a483d7004c01180e5004a02ac0f281ea86b7218c2b48850865b024404782b9065d0b6600488cf0ad222120f5c08d011e34c467582128137050c72b40098012025c2ae84f714ce026c2ae818d8b761f4204dc6570c32180c054808d00460244047855d14062f9463e8f9704d2192c470863125420b7404d8b9b12ae1eec69940978012157404b80ab0152006c3ff8ccb0c2a238204bc18d0012157404b81ea854b05fc6a341eb8156004c0488025011e0abc6d184e906e645740e085f10a55025e0c686570122023c2ae809709d20cb41978377108e179c31888ce812f002432b8fcd015607ac15280970b6a211c51e42a58aba1b020f5c08d0122212c4678309105218440eb81eb05660cb419a833b04d60b640d882a483d702ac054835b004a07ac425887d10d6233c19e8f94831b195c0c642139c9a371a108c08d0122130a0c6c213042200247e680ab01520234048808f0aba0d8c1b28e85108e179c51e88cf031a18c41bc81f51a6a35fc0a08d8e8427084405580250aba078c05580a90122023c2018364842300247e68093011a0244047855d0bb2195c3e0884b11ae21f43fb836118f221ac42b833d1b06373c69c8df91bb235ac108820f042602e47b543619f9a02ac39383608fef00247e688d70c7221f442580ab01220094047855d119e07ac437887110d60cc419688290be21fdc295859b03622f52438c857067a14dc6dd486f96f614dc5b247c180123f34055855d0f8216d42df4847815600247e685b5004a07ac4238e0a8f8302ac3e048578122023c6e88df71b09211e29b818c8f8313dc30a85570e4f25443e545d9811a02447ea807f066e09a2261c33504d1100e2f3885686c31554048808f06621a445a940098cae002446a856311910636055802503d602a4048808f1b6a35f40c685b505da17c41b28dbb06620c54437418d815600940f580931b8202440c68dc90a66165446540978bc6179c05580a90122023c1b2809711ba0bb604980910b2d025e63c80ab004a)) (q (ReplayFast.packedGroup 6 0x5b61df85a10b7a1552001c27d1d150006000800281f707cc71240c583e63882000c0011c42031471a81f30159031600081f71c41002e6248234800f02f4001c65b1a5900060588007000232f40018726800f000c70c80b1000e34b489b80170cfe078a003c0031c3202c40d38e371c4e10e41738950800702c400182cd0cb634b400081a7022201d471b8e1d087205940b5819d187e30247198f330a6238b4559846b08421a5c38d83ca800702c40f18017033a000c89b8d2d034e10e471b40038162078c00b9137000302c469680011c6a000c61f80c48007000471a8d2d00ba053c29885470a9638dc7168423000638640b9816d02ce38a470d8e1d0506021c05d8bb68007000471a85471c6e152c71684231a5a002c0038e3302ee05ac001400b800238d405881e3033a387c713800b0aee0c22005cd2d1c4e07e4712838306ee000e0018e1c800f38b42358e370a62053c16680fb0d2e1c6c16a83cd00e6001c0058f31050609f43308e28800334b40a780b117222e3c29481fd03fe38cc70f8e271c4a254461f82e705c20b7416682e91c3238a40008e1d02ca30e470d8c0904a2260c7608e230d1e0c548f6815d025a38bc2528bee8a5305d40bb816b1c32000470e44399c3e07f40fc879a834f069c7188c1f023a059c70e41a7834e38d49328e26834f389c05881f71c42069c70c82e70871069e0888e1d00be01c40d342d588d60f2a0d3c1691c520a0c0b58e33084a059470d8087029e02c42d68581260a1dbc2d5853103d2313416680f58ce6388a001c0011c6a34b40588003059a2544062ce1f03f202b62de8e248007000471a8d2d017638a45c88b8f0006387c0fc8e251c4e16e471b80ad1c5a152c0d340ad829e0a0c21180ad08d638cc0b88e1b1812021c79840ad919a1fb40448005800e388c1e685311899000e0008e351a5a02ec058819d194a30fc71685310a8e38dc2118349180a38aa000cd2d017638a40a780b1000a38dc05681fd1c3e254462582d5059a14c471683e1000238cc0b88e1b181214a407a869722aa38ac38d867500ee000c1e4841b181902b60568d2c800b34b400280ad83fe3892002cd2d0176031470d81711c6610943dd8e29029e02c405680a900ba2e445c781fd1c3e389c0ce89510002312c16682e905ba38b42a685f501ae1df4715931b01ea001433742d58162153c61f40018176053c1f0846b0842000414182751c6e16ec71240c58f7634b416a8e2d0846175c06242d59a5a0b542ebc19d0f910b563dd8d2d018a107c2eb40c5818a021c0a780b105a91eee696827d050609dc7118e291c4a1eec3e4c1fd1c3d1f0616681e28f774ab41ac8c2a8f6f44dc69646618cc2388a21cc1e300520412178c06905e217d41cd80d3224210e23cdc79b1c491ece298828d1c460a1c71282951c6e017c1378ba7188103f60ec91d101f91ebe0688e3a8f5738bc1ce8e2c8f5316f471a479b8b7238d23c9c08904f648ba3c7c2a7229d1df61cd8c008e4f389c1738e188cff0b9c7134661834a197e1708e268caf07b40f985a71c3d17662db8e348baf218471745a7a43e34b22c3d21f1c3d160e7248ca28abf2b7455f833d150d14565428adb067a2aea274c91715c624ba270d00b1b2204547a244a7822a046c08e8e9a86f30cd41bc447586ca25121f8c3f101ba037c4b343f191d6038c47140318cb600c212ac02d07a900c601882ad0abd00c630082ad061e00c2076c5bd196900c6076803109c218141568c710b0e11d41308cda81db180430282ad061e03b4074858681db2e840a28143186a20b460a403181da16f42dd85db0bae00c429885510c9a180c8a78861005a00640e38c6307e2095420c43f198ee193c1358c5304fa102463583910b4d00c62de80310b76180c30082a907e2312c0f28c7318ee00b41ea8c670a6617621f8c0ed0b7a00c42dd82a9055a160c9428251094e0f542748cfd0a2a34a464d8cb51a120b341c784230f2a14ec1f844e98c06180427485d9960215b457b458398e607dc62740ed8b7a0ab4209858304a203b463944e189c2181407444e1803a008c01485d70bbe18042ee82a9055a0c3c2c384e10bb203645fa80b302de0bf466981e31f860b4c64045d98c020ab41878587019e195c0b385d88caf305409f8c348bb30ab40c344e189c20ab4300830f0b0e043408b8bf5229630d22c3c601061e2f3a23ac4751275138600a82ad09c111d630086050b0e11d423f8a1e8b0f180c300860508ea11fc514456b82de0362274c4e90a6a14dc68644e9993e14cc64544e1a26e157a076c60103fa03b2018c56b0062138467e8cf307c2196c5bb44e1806246943008605093213a427045838c06193c302826b094e1cb2274c6010c0a2bb468283e1170513865c48d0907be347a018c65b0ad600c49548b76806300c41f482ad09d100c632d856b0bb6193c15482ad046e33f45c485151f7e13842dd805d080a005c009803100ae2ecc6948d150b221df413580b5083e08d40a7868b06b20a0c676456b8c020ab4187856b07ce337a2b5c2ad0cb6157e300830f16e11456300830919bd129e0168019094d13a63008605061e128c66d44e180a23efa261cc07119a0f1e00583c68923124482c908b03de37ca248c49103ee07c46d34491a06207f46dc4379865e05bc1944373935637321b2c0e313f1) (q (ReplayFast.packedGroup 6 0x175e0718ad08bab09b413383351f25172626484548b630dfc0c7405b88a6016a161c08924d10a9e16182a6823f03cc08f45ad85fa0bfc14980c48b573fb47b181111b71169e09483188b0f18342c0c5f9178d154631e82b70eed14662ff87790c8e1d6c37085188a9f16740dd87570db2146650b85188a97034c2f78f7c8a8f2c1c2a1c47f15dd14a60b6850922ea2f2a283c4f10c1e1752270c42f08021e8422d44db8a8e188a261c135027605c425d4071883e01c202dc05500b60ef221cc09504760822206c05505ed0fee1fd80df01c6240a1fdc93f01ba286a1fcc33d15990f2e20e8c1a87931dd42e48516875b0854742832885f70cdc7d442eb8192059409b411f81ba047c6498c6885d315b457e42d38b2e103413541a78372069c16542a38a0e034a146c225066a09aa144c4c9157908f62d78b74843716c405941dd876e031a0ecc5c92255069e647851a832701d46f9416d80560064072415d899a310a0adc5e50be60bf209ece010b2504b6156838480d3185c5d482fc800b01a400240fd9a32138207dc2b3193103d6112859681a710042cb40d18be2178c17d40c1852e30b2056c0c9026d01c61c88c16800f2bb478c4005833a1df2000c0d100e2034432d8d2d000207fc71a40018182196c696800101a60a5471b80d103f2387c71392650159000606982951c6e0a347118089052638a413780d103ba001471784051c560e3c00040059c6e388c0448393000314c421180070cb634b402e8005000207e470f8c051c560f6c1e4922d020648bc0af8e1881a701a406880070cb634b402e800117222e3c8fb8e2f0116034c716841b072607fc0fc8e350bb2387c7138e37187e47fc4a882e705ba0ba413b85310a8638a470c85f502be48bc91683c907be0f6c7188e2b0c5a3992069c069000202cc01380091c6a152c1ea40d19c4a1ea4004865b1a5a00040fb821a818b46840f240c18d4238b2056c42304ee001c0568e23011201c471883df23fe21d471482e71c32307c231815f098502b662680718cae388200ec4f90a5900361ca867c800b0eb4716800d1c360014210841b1c660dec7174005818a38840028e33075a38b4000801d000e0f2c712852905160a1426d8e371c4614ec40f865d018100760388e19000a38cc00e8153227a387200ec0c51c42007471483cb0512195c712401d80e238640628e2105a602b40028e33001a386c00e82a2815b034471280c5015a3882068c0c51c420eb471680711c32017c175828b050a38dc711853b0112470c40f40c5800a38cc1e5828d1c460a5471b808905d60a1c712800700e2386402f82931c52057c2c080810182000426d40c1801a386c1d68e2d094a12dc1fd8e2e800b0314710800505260f2a002ce29075a38b406080711c32034455986970e3648640628e2102c211ac02f82eb01a6495c3c9800481a7001c7128287079503460628e2102da389400382cd00e238640b0802903ce1ecc0f140c5815a38941d68e2d018a38dc29d83cb075a38b40388e1901820a141448e231c520b4c11e8ab2818b02b40688e24815b0054062400d815a003471b80d1803a008c00081a6815b38941e58007001a38dc0568e2100e238640ac83ad1c5a03040008297052238a471182d3062a03441fc812d084212942a8400d815a38840388e190796034c712800702b6003469682d301f638a2069c3cb075a38b40568e2100e238640ac80c100020a141448e231c52066418a82d301fa1e5471986b323da154c096400d875a38b421180711c320564175808700be160438d9283239202b4710853b01823cc40ec800d03260f2470f80750b4d02b601480ad01a6001c09e8e2481a702b407a802902ba0a3414982871c4638a471280d307f10576056843881eb0eb4716801d004600042118e37052a02ca056c029015a0a4c32f81e2815b153c71a80f5000e02b207ace290a9e38d42a1854702ba0eb47168e37084601c470c8159010e017c175801d00460004941829d01ea02ca1fcc0711c32021c0ac82eb00be4a0c14e8315130e0fe41b3818f1c3903d614680f482bb0eb47168e37084601c470c8159010e017c17580c100560004166816d1c4a001c0d292c31c4647b418a812d094a164c8e58e2f02ba154626e8e328a9f01c41d681230aba153c14a83ca8a9f3c7400d85510bde036207dc28901f514a60388e19003a008c0008af11c5230ec1698e20847b474440f421b987638820b6c28700521f02069c2cd03cd0346353829d0d8e06641698797053e261a038c3cb00e238dc14a8e21002a0a2c71280c583e61eda038c3cb01a603445c88b8f0a5238941438e2100e2196c69681f71c6a05b42a08e2c80e3086c1e585291c4a0a1c7108061019e386c1448e29050a388c18a80d10662031404382eb0a9e4b0c11e8e2d0a76196c6968071123d086e0678e1b079614a471282891c520a147118315050e38840cc80c505d60304015923723da086c096857d0b1212948e58e2e8a53195c7108e2705ce14a20adc1ed0b0d03161e580cf1c360074011815102b63874714865b11260a4c69680c51c49153e211841f0f55153611a8cb1045d14a60009262887300a40f243cb803a008c00080b286ef32c433d833085d70004011826f19a103f6140846b0a7603f216ac2bd01a60baa0d3c28b016505ce05d811d00ed) (ReplayFast.packedGroup 6 0x2fa47d741df83be0bc23b1c52f07621d8a0d0c1a10a552d4e1c580090aba2bc679b80c102590bc62b88e4083bf18741748b5314062f9402b84f70c32180c004855d076a0ec424c8aed126a267c0ef921f114e00bc3a384d915be2e6c17880d7031e2bc48148f27027e3f6a5a9ca0317ca015c27b86190aba0ed41d8849915da24d40ef921f0e8e07045a2c3370822205a5a1c15b01891a762b685710d392cfe2508ec696633a943dd4b01957200ba57dc60511fa2772578d1491d3236f2571c35706b202ca55dc4df02e21302174c57105d12ae67708456956705dc0594a9d85720d345e18c2e8fdb2ea418144418852038c3f68440951f0cd479a4a77891626da533cb070a87150c5344a5989920cdc5de45438a862bf4306893914b21b646438a14821310ac0844a598f0215b430f4a578bd6220a333c2070ccd1fa60d287e887f3296452b8a5907f22a3a52ccaa5067a29a251ec2b902ea05c41bb830294532efc18145558f1e155232fc47f0cbd287e19c86528d3b159c57b44b18d3a12c250ec4a12015047e0c08481023d263e1d380db131d286e7d1815881b303640ee802e940307147c149fb9eb627ac7f381151e7d27ae7ad8d8a9167323c28d406780ce22ca152c0670549229e03388a69133019c44c479b80ce1e6a438c06710e1140603385008437019c10d477d80ce1df2060c067018127760338e509397019c5c941c980ce07224dec067137926de0338b449357019c7b649a580ce3a9a245c0670915267e033899e8583019c160498380ce27ea3f2c0670fc91d8e03387628e0b019c382483f80ce20fa167c067059d25ae0338c0e92cf019c5c5494380ce2ae249ec06715e10aae03382aa8167019c059402f80ce00ba47ec0672241222e07180df11f9197e266865e8c6f06e427882b312d624f2286c59d0b322692084c5510a1a10fa026c63b0c6e18e4084888b15ea2c1402682db8c0625442f28942809b18e4582863b15ea222c084804d085e2542026c06715fa18e4582863b15ea222c0848ae70802259c2ee85ef0be6165c73d80f5045626a444c804d0262086a026c63b15ea18e458284c70212260c16d83a7142a1fbc07181bb009a013c5e24983863a2ef24b3c639160a18ec57a888b021225460338f7d02622e7c20084c7054a086c4a2c2290b29172e0338f7d173e10041938ab90b290b6e08485cd0c8a32c416d8a14874308941d080f485b7038c4d485cb05b5250e0338fcd09f246145dd80d3077208ac19088a6927f13145da45a380ce168a49dc63b2261247e1d785c88f5f1ebc081438f871e0eaa48dd0ed210e14ec87d4919a0ce384c0f790a2922f13145e0490799ce3c2a481c1ef1ec123e60798f4c90ab0acc42a48e189e2069a050c0a100ed23767a98f7e91ab235482848d78c2a18ca46ac53b20b5233e0fc8dc2919b10bc46145ed8bda2cfc2b78b008bdb15a42b18afa803717c42f385ed0be6155c623801a910f410431690488fe30ed426487f09097172c16385cd0ba62872335c4fd033a14aa16cc33d110e19ac425424785b2091c0a2813f1c85232e3028aed1a3d08e611c8e6a8f971f2c1de48c9810a022c72748bd866a0ca23e8c60b0fa122ce890845a9157118c23090cc914f19042fa8899886e10d4017489598322cc429648938c7a2b0a10bc19904f2085a448c335044a09a228dc4f10372146a442c4cd15dd204e409861e91071814541487d86660ca2032c0110365011e03280471f7121e60db8cfe90ef28ac23c8a2090e3267c78f486fa2ae03da435c7cd19ea3d92433c2251eb9218e4e589c50b362d0a234c40108d1146e2b1851a90bb3ebc2f78bac81d7037407548579912184a37fc18302521bfa18cc12906311fe60b887f881d73c8c07546ff867a1bfc18c471f892a1c7a42ac60d1dd521462fc8a9c909f2774733813f1ca5212e30485670c41211e82a90b903da421a41ecf4306d920ee06e89188bab104c2ea48358226350a414c1e5189a0a1c1334803866a0cdc952880288eb0d9423a80dd1441208601180e4903f09fc165479582b60a4c3ca46d380ae149c369427f903e09fc47c481f81ba037c4f5481d99c2184a403c80701be037450f48079286038c4834803972e099a18cc33d06311ffe76c8f3b1ea11ede15a81b90f6d02e605c868a8fd71fac51d47f797e6296213fc0e301ba246a13dc27f04f641ba3f6cc8905911fae6108b148fc3048c5d247d18c1a29da3e7c3fd1f9d04e632181388f6717bc3d947cd8836398a3b7c5db0edd1f2631f85f68f8313246ad47bba3d230f2395c0b51f19199e156866683d7117c65541b3898a2e32052c63f02d2190414b81b30b6e1cac06080091a2e023c61491391a4a12a432191e1199e192c04689bd04d202940f58cb68f6f166466145cb8bfa172a3d9c4351cb109362ce824c8f57043c74a47a9866e3a723c2c2bb0f091e861ca839f08b51e6e029919082b30394074805517c503de0ac80f68f2f12dc8e547958bca20f23c9c163176d1dbe2f185f10bd23232393c29303d11ace0c081831255035624b80d5233d1a9e96c826c839f060c0e7467f89922a4a33ec4c9093519ce2bc8dac8cc3079462584fd0a55197e9478ef0835f077c0d7465d85621dda29ec4f10a79195e19e8319027e2802096c3370259111e07184468bb3131c1fe83b10831)))) (q (q (ReplayFast.packedGroup 6 0x13be1ed8cf883b307642778580988700845104c4186160e1261fc5c5147530f60478093097d30ee15c87ed06550fae14f83ea8cb310a432c4c39955228845e48b10986f175c5024c35878230446d54b55914630bc6268b5495bf2b7c44a4b55977e0be20d7c2bb035d293631d863d1499171607185c516aa187a616d0551bde07e485c42d3866a08941694c2b86ba43648768c2986b60fe41e1855e92eb25d47a38964945328a46584bfb989a2fea60fc5b7080a2e8a60dc48d087d305e89b8490842316fc10882ae982b16dc4854c118782349c6df48c38cc605bc461453f8c22075c2b1853f11cd23760db88dc927f262c93181671ee1013e49f804e981f3fa47af81111b6530364898386923b18ec31e891c98133c0458346898bf61a22602d1f11331300601383bd1e410bb660082ec89df170c46e422d89de08b2600c5ef1cc12ffe1d384e0815b198c0b780ac925b0604496416f816208bc0b74b8b86520d8c0b7c32902de45723ffc7ff171635625efc4c917790e761ce83d5005a2f7a5fac48521d924366c8890d20090da607e836897bf1414116490d87b6401a46ec5fb17bd08b6116859086d30da446e890c9253060c4944bef899a2cca5f6c3ff0b2d2fa626f84bc97a72ce45e7c4cd16552f0659e84cd165d2e867948ba11c29026e04d8e0c8fff1ffc08b81111d5915ae2df82970d0a15ac059490b9bfe30446fe890a8003084c70683db1c9600045e081411d712f0676883db1da52ed67cc810d1e4d2e762b789c497173cec6bb47e98b5e3e743f48ec096bb13f42964af1a29e37fa04dc24703de026a47bc8f721f12486490838a9413069426d8f5c8a8f28242a34a5d8b92063447e4a1d92260e22504c93311e5277626484188b4713642d147e1a10e04547b145359df61f82299c5330a6a14dc8794533a10614cc84649739d823d742bd45a3910a43da2c9c5930b2a024c2d14961a05638540888f9a919f233c6808daf03e64122467d07b119e40da495c0550779241e49581f3120d24ae77b810d1ed124866308af0922b218475242df85be07cc84883db212d244e0588188921f09445e94885910a2bd2485cc111d6923de7488df291e7125423e894a8fc31f8487148e9a1e6423429b90fc8fc337bc1ed90ec8b9f04a404f40679b3e28246cd404f8f8606341da84c91dea266402780671f96476a280cbff0a0227721e4c6210f021e0c3ab83c882131cbc08444458b9e11123ecc7c3076a3f2c0df80668eff47bc6dc474387620ee40174665904a26c2035d1890fc201aa279c6390e85007e499801e861b06f4296401f85d2007c186891514ba18943c587070f1219a43c086d902fe2e743fb8a42861b007c174860d0c3e1e0436c84f3061a095c479430d803e13cc49582e90c1a187c3bf86e30f021b641868921067a1994521430d866a0ba4306861f0f021b6430e830d003e13cc4958a43198e06c43c587070d66063c5e744f3803e0ba4306861f0f021b645c54257904a290a0d4c1b9198d007e17486390352007c12b88fb11c9095e17481a9003e18943c086d909e6244430188f717e6243c26483b5140622944898257056a2a4c48544f389e623da00fc2e9003e06a43ec86250f161c1c3c486690f021b6466c896102fe2e743fbc0dd0fee0b2a00fc7d903520ba44b989d301ba06d400f47d98fb21874186818f02fe28723fbc1f902411f660d482e913a61fdc06e861d061a063c3ec8181186e2f4452344f389e616640dc8cf68ccb1834663866503da2d720d4cbb505d21874186818f03522f04474496390b2079a474c60d0c3e1e0436c863911d2258c47dc59b11d923a641288e88353063c30e830d178206a490f81b10c1a187c3c086d90c3a0c34663818f11f627d40c08cdc835318741868be5179603a42518f1907f6075c84381e70fba22b40d4826717ab104c2964bcf86e20a6c0f68265034a3fb25e5c61d178f128442e4bc583ae27fa5e1c1f321612ed65da861d061a063c5e0c18314392ed6174860d0c3e1e0436c8bc1176a249a5e0c2e90b3218e44764bb9837206dc4b148e998d203744744bb787b637ca5dacc8713f92e9e0d880db0f852e2e6438a42947b0e7c22a49838046260a34ec359147919662ff86588bdb1a742f642d98c120b620ecc5c103b1278623f8fa687430cd41d047cf898e1f3a464c4fb17151f0604388c88cc310c43e04069860a01a21e4c5fb07910a1e14386608a0f17ec28341d98c8a076207dc60d01f510e614d843889c3131c27049b793c226da5d2c6b30b321ade0c186b6974304347cd4b9782622e4c25f85f31d9d2e4e09884c092cf259c128837893070cd40158015136e260c10e812f01652be600884be8037177c00d409b9cba391404d8fa08ea718343a94a77891229c23c9c4250f2511e61998a7685e3060c94442e985e2157423c87b505d1268602687508a1b14344d0859b15f12e4687683e11bdd11e623c857115cd11e65c8848d08f22bba5c8c2e917ca06c40ef85711c8d2e3e510874114e12e361da852e97170ec48b44afb989a2bea1ddc4f719960e5449a43b387660eea5bdc3b522d12dde0588b5e95f707941438264877713dc1dd8afa85ff03fc17f45d59e1a14bc5b985d4827b313409e42a183ca380415041a18be206825bacdef1e32045c8054b71a43e46942974b65876a) (ReplayFast.packedGroup 6 0x260495b81e2839b15742f485e1039a07d42ab89150e290d6e2a18019226e0d6c53386930aee29a400c9137005a079c37b863f03ae2bdc57f880b141d20ee52481d7153d0d6e320864310762bcc1ad8994907715e45b886928a8719043218543132a27a432182e91342292441d8854934304a43208af4932b17a447e86a4874b191c1d2858085a713e4169801c858f1b6439782c6926b0ccc49a484581ba060479245d3899203a2163c2c70ba6211249ac2b917f630ea3e5c61909ee23243da9169077224d47bb87ca92ff13fc7ce886113ed254650a8979154924ee0df81bd005d24b61838617061d07de6f3907f03ee436a485c2c106610d8619c83610661240e481890b1c1207d46df490b83fe07cc84d4903a19e37740fb907691fb487c8d2852c91c7018c045841b245d23765dc89fd036a2652459c05700a2344a455cded1be212a46c04867966e075c53e411597de2ca2089c113022a367a41ec3d5121520d641e83d907ce365a3d5c47f146d1d0e2b987e881eb2eac2f880f48a0b22cc7074097866a13e4433822513e214144db82c1052e025a388c5ff195d01663a180588d1b15141e943c78d1a1c442358421078e15621e0d0d311563de422f8f7282b7056c1e087ab03da30442318d628f5736ac2318d6087830f040fc81f31b0d129e74c84a7106a1eac08c8d5e906b129c41a8d469123419c86981ed2145056e0ad84631eaa240c6b3483da02e0f846ca47d18c860d7403c83ef0d4630a446047cf81061f3c3e8810f0236359c0fa8d628fa3241c6e181f51bc11f3e5d0810f023635da3d7c1a5115a099a3cccbe7196105be0b781370cc5056e6089044820f02cc083816902b51dde24183d48ebf01740318dea8e9724e44ad83c3129914a60c1892c87ff17941ff42c38a5217d213cd08308424222110c06104f106be11081ae84f3066413c82c28d8f3134743832880b3016429646678ca2098c20c465f9e1a00bc0df8762861b13f4186465d8bde27b447e465782da329a31ec641098e17da2edc4c708023e2a2ebc619140615cc5f283bb00ae3dda2e7c76f227645a202cc0591395169e26f84ba8b1b10b449d414da2f205322c3d1291e1d15b61a68b550c322a722a8c1b91a89145e0dc8be08a1f185c3008b4305f113be0db81b911c5120e0b687a088f31ebc8ba810280d30ae41a68069185d10ae0b6866087ff17bc2f98e3c86df2184954841886b704a4551431b98122d2218cc13f095d0ade1808c188537132428283af07fe096420c422d97c2290a10bc4ef1a090746016875e8213167446e40218ada0082069c6c7042d008601082b70212034c00f860509920cd45de41098a16034c01081d105360adc00f85fb1dfa042418c81830636183442482b314321884287833d0f021ddc55a86eb085a08b218dc18314fe295432f812906b620f218ccad714c22a6409489bf06b61e6214dc01f18a218843c5870706320cd41128c950a0a28140c1836f06e20b0414d809d11210c6662886210f021bac5028a3313e60c644f242b783a2034c010801f0a160adc19a8225047a32542828b190c421e043c58707063611e442a88490bae06c4146825b013a0b0218dc0d3003e08f458c82250bf628cc5028a21147e18ec215836f09e2197215bc1d101a61f4431087810dd61cbc15b8b8108f20c6c2e288550cae2aa215bc0d30fa218843c4874f141a281443b918883a3034c00f8401056e10bc0e881b2879305c426f42b781a6007c010861d08023e7415b87cf15da12641ea830918550c6e5688c37142108b61ad85a7155d025e1128b8a8043034c00f831b0792311c26486210f021d5c2ce8021012e10bc4a8822c87930c6c3108781079226c461089708793187457685fb0b3a310c41189a0863718344bf8c50804318843c0802115b218ec51940d38ada0c6c62880d30b3218e42c0431b81a616647db40d38c7a034c18d8a430c0e2a2c3a585fb15823bfc31088490f02161c2878551165a0bec2168b3a8637034c3028a590c790426264858d07922ffc77e40d38c7a034c084848306361e02241c4830c490c6e31e80d30212173a15bc4c7012e0e82084cc61055a042419b8c61056e11e4306831a88f329dc2e28a70863718843c086d9063617147a38a7686371bac36c8dcb187206c433342b7898e100468185dd0bb612ec3418e7b02e2086a069c63d14860cdc63082ad18a2279451084890c421e0406989f3021308944488505013a11e2069c6eb0bf6315415b81091466340c2ee85db1efa034c0918207063508b6264842f080213847c583a7005208b428b463d8c7a25fc68788488c7b294462889710c7a16742c04a5194a2288424486250f0229744b8864515b129762448a5c94a300844c7cc21136125fe010897e8b9f1b640d48337184229b430382fb110629442e78a7a8b970c2c09643a1880203d41d085ef0b9521461d48c1a8b1b23b41e4898f10a1096e5b5858d04b50cee19d8a8e8b871e242498ae8879317e41e485c30b8231b252ec87918b118f6302863b0c7a28cc79e89f290a321442e085cd1dd50b6e7e682da8a7f13c429f453d8ac614f2281c3b514b906be28181ae97bf18145ef45058a0a2fb248fc431123d036633080d885b718fc16d479385061e4a31bc5ff0c6d232e30088ca988f25fc4b88f4111e9286e2628a1b1799)) (q (ReplayFast.packedGroup 6 0xe41a8437ba37205ca01cc039082642021adc0bd210a0e440368eef00860eac385870907ea129409f8bbf1f7500e605e90850116059c843807120fe0554141803904870bac6dc403980ba0f9405d91b9007101c60b39087017a42140368eef04f24204021843d072201c46dc83e5161a00e2038c06d1dde4224038908d048605a2038c06d04f242240bb896b02f601c449e808f011a160a038c0bd210a41bc2c4908120ea487c8188bf900e21b22175c19b23de39d213cc06d04f23bba0b3c167211109e6209816882cf059c05bc0b701761dfc73a4167817a42140b3908308360e4c175806d1dde018c045835b258609bc1a8808d04f10d4603681691ddd0bae67880bd210a13541fa426b84d626f213cc0b304d705c41bd416780da059a11dcabb09b1059e8a783d309b2131c3d08d23093102f60368eef017a3fb4204816882c3059c1af40bd82c202f20ffc4a5239505860368eef07e602140368eef007a07fc7b180c31a7a42240b089ab04de2184841827908d6301c05a865b1b71072e2ac846b0d2e1c6c0e541ff819e4b4a0f5c46700ed066e036826a82d3051473a416788d60d420a7c06d1dde05ac0b8837b1fd900e601c81728243469484040f1a11a09dc83a406d80da03a205ec4091ce901b603680bd21064aa46408c850b9217942f9878e81cb2f040108114817b01b448f9087017a42045f180e4817b02f47f6806d210e03c427180d3211103c62029085017a3fb403690871ec603c41ef91a51b7103c6231803d09c63d9443590890e2e129426e915502e203dc7dd40bd80da02f4843803d234a36e41ef8938817b421c01e908117c644e417592d121123eec7b1846110de07aa036c43b007a321491f84531b72420401c806d0236420c3ed838f0e1e19dc39580771cea02f40789074823710ac8a7406da10248fc6dc8fed00da0f9c3ed908b094215dc1e940e5a29e420c1eb8aef08c6117c7b1915b211101b605d8039007a01dc338870d071e0eac841838d229d00f60368fed0cb636e408d865b1b7201b47f6818902ce3d8c0868eef02d2063c48981211cea3204642812d03360e04426907501ca1dec01e823b2062309c83740e580da3fb40c4816920fe32040c78c850cb636e40b38f63021a3bbc0cd838120ea09d489e9089029e048473a80b500ba021433c872103fe109484585b72119033607480e5019a1152090c06d1fda06248f78db900ba104c840806d1fda32140a7816502d605a40b38fbb211241fc7b18087021a3bbc0789075081202f413a90850722107445c83ca8237421c3f0811b25a23bba08bc699024101b60368db9022e3d8c085923f1ddd045e5d4811706bf3eec09f8eee822f01b43b38db880db01b40bd85ab022e39d45d4835e822f01b40bd81171dde2de42d543f382863eea1bdc13f1f7500361f283e907be4204845800d21050d7e0a08fba86b705440a98fbb06a32ea47b1426b828a3bba110c66b17b1034e0ba84de8173185431740a5911624c406e8a0680f30604494403f8bd227c401f852b22d2104c89b840500f22cc48ff8232807f1924320863f0c8608dc0528d3f01a606f4128852704b23a4c7c9841908ca0fbc8b1921f118248ac39186a50e2a1ad43b68423007e0fcc05c40d38c8618fc0528d3f0c9617a429691a5082609b42028ea4814b17a432580a517aa09aa052c64b06a2149c320823718460884204921f227201e439186a50df21cf43b580a50fea0e441e5835f0dee1ca42c480d2844308dc6118409243e01e435286f90e2a1b9439e85b702a202fc3b687f50b12107c11086f686a316f41344315885e176a155c5fd10950a5e1a880b284bf0874134414d81ba321c0c0814c84571ccc222415b82b6233a0fac485232907360c084ec8273005c2c240078946001a060c0e908ea3c62040cc2f114608a4505834d066601a431f809f0182163c1bd89ab039a077c441808101d2070c31f81f5027211d476f41f598ee3fac7748653028a103c73941cd914608a46178333069a03042c781cd057200cc155813106f6282c04f81c300d218fc03e81f502722f0483641f598be074a0e6c9ab070d04e6188857d059a04e40ccc283084a16a461241398c7e31bc0e940c18666228c11582b91f3a1b1c1a680c10bc624d406840c18b220ccc4518229185e0d344d585bb070d027e50584f9013e16442db8e38813f18fc1998ac480fb01f44bd81b912dd020643c8aed187e2c5203ec97b138900de015802d02dd000e00c802b004e00b4321863f0c8200dc89b807d013e1bdc03081cd00f21cf4752835d1d263aa4045871506ce1be46328139033207448d4823700060a5c4a180c116ce1dac9079249083a4842001c2370df21db42df80030a4e1b243918071810201c20e6c6f700c2192c32085e90bc218fc3218019005600b41f79163134a230439183d908121a4c35a85bd0b6e021438a87bb0eda156c92786a30a76157c3c9838722721daa04fc641257a079c605898103c61be429886a300f21c54058829501120fbc927876d1182018c26e87930ed501f600c913704660d6c2ae8019226e190c01685430dee01f40e6883a80fb006489b802d06b615742a186f70c8217a42f0863f0c8607d4945825f1d4a01f435186f922c623041fc83150aae14dc156809f041e268a0fac35b003244dc0fa87148a87) (q (ReplayFast.packedGroup 6 0x59c166900d202240248018ff70b1206620b0c2cd20b641346b7819920ad053e05a815f098e02cc0a18ec3029e2b8c0b087ec82cf060c46e416183b60a820afc48b10f9053e05a8121098e028c0a1801f029e1b042f6414f829e0c1c82c414f8d8201f20a1c5e50b4d04a632985df06510486263840105da152c2ca8131043503e60098837180103c60988d531725037e48f8b00817f193c2ef915c816b037c190864f016a100400880bf01e210041d18405098e190422a89171fa215dc31382c281e3037c199831d0c9e02d42008011074602fc051867b0c8203e4058817502d63aac1178c49002e190489b81210af61e1407841218c2e189c31487a306d103e605a840101ef137c00840f186122d3a06fc641098e02d420080a301be194c2ef8663044e004476780910165037e25b8010817f028c05a840107fa004405d82270cf6024405980bf164e16ec1a040bf8176089c0d582150b7e3b3c19982ae817708bc4cb8d4a816b028c2638641016a194c4268321063a0c9425f86830bca10bc21a80bf08324a7c20683bd002e02ec2db8291045e0834576849902f902fe26380a3016a19043298325097e1a0c21a914f086e10bc18e8321109a48cc63891db002e014494f80bb0b6e0a444de822f02ea083424c8c15094e24e205dc6830bde131c25f8e7b1d06153205ac5dd098e12ec5c984de814702d42638335172e137c05140b785ea031205ac0a3066a131c32084b70ca60cd42ef8ecf196225ac8ae40a3898e30f41d08011098e190419a8c330975028606f80dd13ad01ee094918903062aac26784d106da0dc419f824507a101de17489e080e3075c006406d80da0f0c49b817f159501b64a5817f15a5018e75582ce80bf17bc292845a80bb37d40f990be808b1bf46fa40438fba22b413240418bc61b0201ec03f168900e60db8968806b23bc0da89008057146411640279dba3c0c0fc8d4c801f2d24546800e80333dbc474400f9f2a436a006c019001a453c1cf83d3001e420432d8db900da0f9c1f2908b210e031c0214019807a24e2007d2a9001b00347f69147210600347f68f63004e006405e90852106003c3478cf10f9a1294015908909523eec0068fed02ca2a5c09b402ba10602f4842839308363d8c01c83cd001e1a3c67883f709ea15f43e684a50d2a0a742988019001a3fb40b58035137a41bc02e8e8520fe01047dd81370ff200540158333136d01061b385a1017a42140368eef18fe320c2558987028618441688e750d0201145a991da806b420c05e90850726106c7b18039079a003c3478cf107ee13d43e68695053a00640368eef0186018c0458c7f190642343e385a50a7215fc90f9031008219540cb803500f63eea02ec00d253e3fb201ac063017a4214045806d1dde030c1c980410caa06440068fed02d6106c67883f70afa1f34252803520fe057c0c58367068e0c4454b8f08806b0c9c749400f817a42148418f630726106c00c806d1dde030c031800d1fda022c01e80f90ab203dc57582cd21123eec83f921f2062010401a83f70e4a003c0ca883f20dd00d60478943017a00d201cc06d1dde030c05e90850726106c01e87130e2e33c48aa83f701f2156407b8aeb059a42247dd907f011e250c01ac6c30f8d00667b19083017a42140368eef007a36e401a805f007200647b2403980be01746dc8f63017a4214841841b07c2422c0368eef018600347f680bd210a022c01e8c81190a104c20880391cea02d46038c3102be3eec83f83751059017e7b19083001a3fb4013c46b004d01760368eef1ec6030c05e90852106106c0068fed007a42043ed81cb004f44f484440198e2e1c6c8aa867701423a8a006c06d1dde05a413c8019210600348f787da80330064038400d804e00340ab80bd210a02dc471922d00ba3d9200cc0bd1902453c1cf80190056105402f407180da0d7a02fc4c31526476a021c5770931009e01380431b72017475f908280bb00340368160808709e4840804307ce0172021c279017e01b4840800d0086420c8a786610935010e01e806d1dde010c05180770cde02f4842841d077e0d241e38f6300e241d42dd853300b9009e051806d1dde09e48408043017a421401e805f1ec602ec6dc802721061f6c0f5402784de453c1e98aef004e0f9c5b3908b20fe1514141908c817f003427190868177017c7b1807120ea02ec837827d0b76423205dc05f1ec601c483a806d1dde05147e28e7480e309d4138827720fe41bc84680910d09017e0368eef1e5e090c8aa8675014609e4840803d2636017684580398b7a16dc078400d817a4214006841b210600e495490808073059c05e9085001a106c841841f211a00e4843806d1dde0bac6dc803502e619c4386843d07220eaa01cd087255242041f1805e801b00e48468167210e01740068db9024200e48468167210e01741eb83e32106017e346908a80bb00e4846807120fe05540b39087211202f4842808b00da3bbc02f8db9006a02ec02e827b029e26f202fc039211a01c483f908900da3bbc05f805f02e209ac13d405f82ce421c0368eef00be018c7b190832552420421e835a817f02fc1a84171a11200e4846807120fe055405e9085011601b477792830daa066c73a808d008a04fc8ed8fbb046e05c4059828b05ae41d21a8c5bb20e9017602e837a8073) (ReplayFast.packedGroup 6 0x1152096c6350af20b4457e88d72276469415f82d7025a29e41c542d783860b5c4a38d5713650b5e0e183c317ea00d482842d1857e13c41d3820f0c6a15740d342c3a47e116215fc6350af20afc16181b911ae0b4416b848112b50b5e46b8b2a85a34154180820f25423c62161c8d716810afe46b8a3e84ff038c58b420f84fe083c46b83fa84ff18cc06d82c2841f18cc06d85e5163e0d9415f86330bce235c31a919303ae003426d87dd0e4e21d40f388ad059e21f400b8029066e09fc8ed8593136208241078b1a859f1c9c4568384859b235c8c981d7001a21d40f388ad002e44dc61642bf81b618cc2f28b1f057d0b0e2f28b1e857f464c0508909232602847de42af90ea0f5415682df1ae6384c2358e048557120c8a742a98af616bc4b942a5861e2d3a14ec1b5136507f62158c0483e307f40f881ef1ba907f683981fd1b690a6632386890dc2285a145c8c903a10a0e317892d0c6909f618c8f7a84f718343c182e90c4109e600284c90856013c1da8c0484eb033422e427181c608ae0dc82cb034e08ac36f426b880a38e2132c40104762e7a12fc75703721742121c3b5167d08f627c8b7a828720d40a1422d8bc62dea005c6730af2002a113c5790ce6126c005cb8d0fe2002c110c6872541087667789788437215c63441698b5e05a210ac4db0441084630587aa841721d43d7415f831a057a0f5c0230ad507862f988c2815f037405741cb87a643b20d5c52f076a27520cdc5f907490666583819798422b9a0cacc21153504de180813683230ab41a68c2f1146339410e89aa82fb22f40bbc251042a16fa055c35d066a0eb476d80aa807b3f3404b400b9e6e24841568c61066e180c01f88c91106197c01e830b01d217dc5a69169082a17bc2f885e304d215ac1488983001505d631f8b45169905ce09687270019006611e801882e33f2c0b5c3b50cba12842e4416989fe15dc1084167866a0aa412f41619192197a0afc4c90fb105661ed8cfc829f082c2214143a04240641ed8d9e82670ad452941318ed211c2094c005239504865b2885d076a148c22e88c7019903de2d7897e817315d405c40f181020082068c1c513160e1a060c0e3055502f60bf869e816b02941fd83c311fd02ae4b385be81473acc2954093857228a2036c0ab0b6901960f48c4d16b101662db8044808f2f0c6f340199d6e1e9a002c0a3098e190400c81c30d0e180c40b82db109a011c61e801100ca2be425d802702620c8c18f85e50a4e00142f2805913aa26ba02cc9c309322bb418480c0808f00640518641098e070c40b8047004e149c301884d00ae4b1411d84b500b1011e26386410032028c0e188170c06213416d91a901261e5c02385730af201b426f8b77016901b600f887506122d2403681d70179011e0238059a31e0d82023c19f0175009e8ee84188033011c16d84c7008e180c42680a300b200640998be5003e023c3b1857916920c2403681d7001a079c42c802680db007c52f8a8913c625f42ff829f030613cc40c4027861222b40f384fd175a225440380268033131c0238603109a016400f8be50c822be403683091692006407b85ef0bc613ec0688f6707aa03c400640f797ca131c301884d003e01b45a483090a5614b41d883b907aa16dc078800d0fba07a439380ab121503c60f788d48033011c02c84c70c06213457c806d061203c494f801881e32f942638603109a007c0368b49085e0ed45d6865b0d0621845ae80d103ce0112036c579159e14bc2f784050d0500662638af9008e180c4268059061201b40788047098e180c42680590612006447e40f19b2236040a08d3680332f9426385d907aa180c426801f169219042f785e301a23d9c00680190b7a2bb424c884680db011c5f284c70c06213400f806d169103463cf869080db028c02392331b22131c301884d17ca0f4c0368dea80b3016426380470c0621340788f210a5a14bc5718b3501a103c615c84c70c82011c40b840507620ee40788e610d060c9409989c9005d03c62638641008e205c20283b1077203c42f2869d09bd03c661e8bd7097e12ec01783251971016626380470c822f940518c4d01e203dc04781310266048425d81b30bde225429680b3082646940ed80588243131c073823a81f3060c4c840f7898e12fc5ac817706ae0a92078cc4d0c0609cc008879707462d641ab80b6817f21e44e381b5147502d65718b58808f011c05a812101ee03c2023c0b50242190407884c700220ff43cb80bf02ee2d641d180b10662179c3a482bf0be2028c07c884d1d5605ac2048307017a04a42c18167008e35a2094cfdf03da3ff2078c0b501f2131c09480b1026203c455984be81f3131c07c4129816a048405184c70166050c094833303160ccc32785b30c823b0c191831f029e078430c82990b7a15520a7c14f0aca18543c7414f803e0c2403e85291fbd04a605a81210c82131c0518abd0ca62fc4094834f0612007c03e8c5a828719042638ec30286177c19186528287131c05180b50c8202cc0a18ec302be053c2db85bd0af6180455e831f053205640f38f67002e10bc8ed82f7083105662638ec30c822af418f85b70aba028c05a8121031604cc188816105fa18b432d8159094e2f3401a81690d662f8435b403589de00d20b4cfe51d8a3f747f585890d79058617384df02c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b44368335020221fc5ad8fa90d5a227439880e30eaa22c2096c12d16b61aa49298a91105d04b60808087100a2a4437786af015e1ec208cc10110f6021c5ad86a922fa046409888be8233040443d8b5b0d52494c0968118826312bc4574121810e02145bf89f90295044e2cd8085011206dc37986cb04950406080811302421f4a096ca91104d04860c08101022622fc045815d115d044e0438113024204b409887b90f7e12bc3a286f11522181c3d64131825a022c0989119116104c604387450d6202ba096c087011624244088809085a133425781310e7e1ff439c830503ea348c4694121808611cc5cc89f9008611cc0718b98822722843e28815010e0484089885a824320543e28069023e2102080c8df0202131c6834101820204841068043080206cc24d41218c7a15dc469839d080204842db8e7b23b617bc00a85da8243022c04280891cfa23442db82191cf1040604580850112048440088650202217c3398833029a1eb2090c121025a022c044815b170e290a0adc08701122dba096c2270085048646d859b0c7a1fea08cc00510d1044e5be80ae81eb26fc88c812307de03d2087c1b70042077c2ce81d882170d3c4898ce482130d4c50e40f380262082073c90924fe248a06fc2511d26303411a40d1a43e1a4a066c317038d032e0c0890881732bcc49c8a13108a2a8a05ac8071d9902b64b08113023102962788563021102668d28ec68107060401a405381ce2ae412984568087196c8c980831f12010c4848053227a129a029c5d3019a010c48491930106014c05281c31f1244f404c40a5824203a2041c083098e19040218a1b01d22af4066812d121212041bf84751939020e066812d0086242424080532326020c94a80e902721dc442e923f01320e0c48981e3119d026624089fb101e060447c4083819a010c48484812326020c7c08099141a3c9c7cc810b20510266066812d121212048c983831226487c89b8a0d19762242041c0cd025a010c484848100a6464c0418099094e247c7638383229e0ed450683c10386384c050c1f920cd020e082926300521a1c0588a0d03c62462029c043232618f402984c90106196c49f809981d203344848481232628345da80a0810718f426c4053819a010c48484810c7a17dc50684d91a39010e021809900a603348c987a3010602b445b80b51dc60fec05283c307a6417a05ac1b507e23c2c0fc81ed1aaa258c77b40ad916e026402180530f46020c8c9812d115a196c3a3837d157a131c26c80ca810704b43d191930c0246a40e18687243e02e4082874701060e0c1e284a7127215e4208883c810746a40e180b907aa464c43a921f0d0e04142bc8082808702640299193066e010c90f80ad0c5e0a2c30a83d510ea0ab406880839206020c3e780b4815b15e402180530132487c45b80ac814313647098d551ae636f407980a0815b03348c98301020a074439687a30c7a043c43a84d9055e24e405289071aa9010e02191ef0f51010e31e809900a6136419b9193015a02e43d180430197033448c8dbd17a622141e1807507a63812056c0ad111a06e43d180a520ce36bc03a8dbc815b02b40dc81150f463c9a056c0cd1dca3b8c2408dbc813303a4029c099027202b4281805310b902b604c8139019a464c94a84c9053a247c3c680df015a300c2fb89fb036a203c48289a8815b02643c680cd127202b401a833708fa0712056c4c9053a04e437a80cb0bee02b206fc0cd025a464c1c1891303c6453c0ad40cb906e10bc06540ad825a04e40669193252a132414e891f015a11ec06585e50c5e453c45b85bd03ce056a065c12d09920a7437a80cd23264a5430085c901be032c0e583c502b622dc0f341cb8c0244ec30a85410c5d02b609c84c906662f7c05681e115722ac204cc6070992117422b89570aba17ac2fb83b5074e03348c9812d188a109c5e6829d03960dfc2538923123a00d44bc86dd0dae1d6c8be826d01323d244a740998c6e026445b88f084db244404c88e48397132452b8456838b220c91f8746823b0dfc55e41199aee04747a84051877a014413640cd916e0332050c0a11f81043e15681c2819b253457780cd232601d415b82bf03ae196c06d9193021e079c0f48029020a072a087cdc30232043c6c681c51ac50afe06e89d8856f2bbc03a80cd025a464c32d82b70272079c15f81d713b212540c081731b361a641c186d91136233a15fcaef092a370a15bc075092a35520e5c913094d05ce0c0871e819b04b48c98a7515de252403a81cb144a321c36e875b01ba18042648777053a0adc94a82bf019a115402985eb10ba17dc0b986530b6227aa15fc4c9144a252406e83a7076a2c8c3c6856f0372147c37a85f713690ade2648a251d8e355435c8d51074e0ed41ee85f71646381c4da429da34a48fc22e41cb944a252406e8aef01d22c24247865b1aa900e60b98039144505ce0dc829c825b04b451586350af204b415f88d7232628544f28a3b0786075c29f817312e104b609686330bca235c31a91930af2072c3d1845908aa0b0c3c68651059e083e2de8b4e8397072c31a8579025a083c46b81b9059a168c78c905517c60ada166cf19247e0f4c29a41cb8c6a15e457e82bf11ae464c1668a7312220f0c24281ca859b04b415f86330bca235c8c981d7059a00343d182cf0ca2) (ReplayFast.packedGroup 6 0x28419a808b0a5a178c2b9830d15f631ec0028ae3012504d619a91431356062c3cc83590655028609a8b5d0117022c05085790ae616f48d2826709422bb462688ce826b022c2bc857301be20a40e3801d0a5a3c1c2f784fb0ca226642de8267046a02c45f48135002a44dc15241c78b7a148404588fd0af2028457684a10ae620a446740a18af22f1a045c5790ae6104c29685ef0ede022c2098415081214b42f791ef0af2037c2de84a1047612ec050830f0a69028657688851c26028486941919692075c0c18a5e80db3f34036417582021e2c38387890e9e1e0439786d90d5605cc0908dcb02fe28144f9882b091201ee03d843e81bf05d40e5830d0b6e07640c882ad066e180c01f81d30f3a2e8c3d480df04d105d60ec81911e6e3c341568337038e17540ba80de83b3071c0ec8f3705220ab419b8c610c06175412c84d70ca610440598a03169a377a0ecc03f0af2172c30183370ca616dc0ec8407174507660e3828f03b2318414b91e483b3072c19b86030f5214b42f4879c8397149c20987a8838f0cdc15682690c0600fc3ce40eb926623b2035c0dd01d649fc09086df098a10bc357874f00d507165438add0362331c36c8701157e0cf48c541b78936010a0b4c1df02d106be31d877483370c1c60e415d8376051a098cbc513a503462e289ac810b0344321860309ee186415c85f5010a175c196819b0cb902162eb893301a2180c27b86190572021430e89f1065a066c4538499032e04c40ae419b837a06ba0aecbf3161d04c626c864302ba04c426684751e4d034665080d1010a04043c086d902ff25e440f40d18bae021408087810db213dc5d681b1031a180c30c81bd0cba0344324895d0be9034627b8bad037a06c404281010f021b640ef865d02fe15cc068417f89ee180c30c83b30bea17cc158834308b5021677985731062187424c8aed09ee180c0ef87cb21f234840b0808505aa196c5d0890882e704043c085f90ea218ec090410183be04020b4c19b0b821734923415d8c062b7a01bc0370625056e685895e829f439c5db90f081fb03f44af81df126643e20a6c6031505052e0718857059105265228b2f08822c720a3c59d0a31026691f8098826f196c6d9412980ea15bc1f6825f0e39048657a812902422cf42b886250f021e2c3ab86d90e0e04c4599814714fe28cc0dc89790a9e220455a89c116760ae4078822517562b5c1bc813704b5051e0908b3d0ae204a431287810db228cc64389528263048459e8571025228cc09885c5178e2c42098c121167a04a40d88953146604c459c8609028d04c6519895300ea048459e8571025218943c486690f0e19b43c086d917ca06c410281810fed048609881211466254c09481491622038459084291f0e06c451683a7029d052609881210aea1ed2090cb33026203dc0904131826201d44a9413182622ccc51981b91466254c0a489c102622ccc59c85690fc61b743ad851b11020ea459d8b110c7e13242fb8b2107a6196c56b83c302fe063c6cb414982622ccc59c8569036e239c3ae86bf0dc222a453f8205053e2b5c0348a331c7e2ad2098c95300ea15e45b88b390ad22c842e78dd2825b0384163412992a612145904121967628cc57a856f0a2d046660c86050f35044e1048439047e4102085cf8b0bde165a065c01d183e2dca05dc56315c902d61878088811712847d7408981d2063c29480b4810b2d940744037817600dc3c08084810f0b4c0d882cb01b6057a01bc6ab16b600dc05d8085a24a222201bc87f0f0200dc04586eb010e0bec06587650dd61b3404280890de6044a043c7650dd61aac08586f3010e04644298a91101904663558120810f02ec043808501e2290c5bf88968217001408540cb8c0e042a045c7810eca1ba437580cb0116042c37981290231042e40d8a9110bd022e37486eb010e022c096810b152204c2094cbdf0eca1bcc37586cd010a022419b811382260934417410b8dd21bac4298a910259032e05d80870116190c19980cb0de603c445d86c51106225a065c3330c86021c04588b50d8a220c4474037819600dc00283330c86220c3c0810b0dd21b64355812d02922c2c301884d082a1ea2085c603109a0ccc37486d90d5602ec30e810b09f200145ef812d0292331c0d8852d16e6105c205859104621f0436183330b723102085c603109a02ec08581290cf60ba419986430dd21aac0458085000a220c09684151d1e39e42b988d303ae0526043808516fe20e2094c08b010a022420a8e7c821709cc0944037869a30bc45182b9013e0ccc3218603017618740458085109a064433d810b000a220c5df8037060604a42f187a3094614b420b8e8c8217228c487810b16bd032e43687810dd62a443558087010a032c0a441318d8a216a096c0870116203436288148233290c5488864822702ec3f980f10fbe2a443eb41019266189205dc10101761ec408980dd1009044e05d81010f62021c042814b0d5a1a6c0b98872817704b405d87d7017604b45ad81830d5a1a6c3d280dd0e3e1f9a05dc131036204640968089022615e45ed8be5159e14bc27e91a501760a840f84113826206d4042811311a6093c40d4113825a046408081691486206c14f811282630a7c042808904922f74367412d820204b4043808b010a231443f8183096210b4458412d905e)) (q (ReplayFast.packedGroup 6 0x51c4d44113801601da07ec00b15f9035e06e8710810f06340b84077960e01dc06b80870bf2013408981010f0203f43a84113960e01dc57e82e9009a29a430685810c421e0436c81130b36095a089c96512ea331c6348ba7133903f6582859b1351035e0438afd00c2035c067c4a116c9021e03b8b070bf2013401081010f061dd42cc8b0480ef01dc57e8b0700422c1c0808087159a1e243a789331da9021e31f8087066e28544418198810f2c1c03b8afd01e204043c086d90aa2254203bc0cf010e285411b8b0702021e0436c8e3f01fa1a1c03b8005062a065203bcb0702021e0436c8e3f154a2c1c04f81010f121d3c577888508fe01dc8c48ac681fb13e45d68198810f28544d48b07019e04043c086d909f2018429581b112a2033c58381010f021b640438196819f13e45838a69019e035c5d681b101fa0d9c50a82b304f6331c38186d70dc226a4371878b007a0fe41b540fd819e03f44fa80df12c903f658384f901ae2eb40d880cf14d2212407e80df159903f62ae87e9007d035e0cc8a14819f033c5838a690c1a157431087810db2209450a40cf960e033c5348a1509f214ac0d88aed0e81033e53484f9175a06c45bd855d1092285201ec0df007a003a05cc6450c7205a452140b5893e3b22055c209022608e473f40a18b362504521409789921f0c1da81fc812718343048a6b0ea62994036c48d0b890146396805080bf1264465404185d20fc447d86bc807f159c2b889a280170104005803e808306dc01fc04100be00fc2bc806d0bae0a1a036c5790082185c01f81a100be3aac03686870206304c181406d8af206ac020c57900da01048b4406d8af20ed40cd405f8af2017c021828280bf19f42bc803f119216fc049862b012e02840368ce90a5e45a434385ef0bd2046402f849a814300fc2bc87ca812f024c1138306812715e4318822d183900fe01f809300c2178c4e1409380c2037c1418b7b0935022e307865881130cd4144403f811613e4044803e811701845bd403f80c23c5c01f818d05120ed40af852f099205841318fa31331003e03d80611e1a037c00f8309001e34fc0f382151816280c54684052156437486b85891695003e06f807b0612007c030860306ba2a3400784f700c2037c18488fd03ed003e1ae8a8d19aa003c30d82a706ba0f5400740898112180c68184d88113018432880890a5614bc2f780848113018412e85bf011213dc6f2408980c219448b48405047601846bd81bf1e1a226426c4085880a08ea03dc06101be01ec2959169010a02241dd85e70c2a186418483351db6259c8d28372811301ec030852b01120a2c19a8061014614ac0bb89b68113037c044806100f6028c8b4852b0516022c1b1841302cd022e05482c101550226030807b22d2190c06f8603057202240498f1707320e6c5ab82ef05ca126447e808a81270d6415c832d00c2028c295864301be180c49d8093065e035c06780c916ae21c405082e91266128487c409380c205dc295408b831e03f2044c2b900c201ec0be852a810b018419a8f0d010a079c15c86c6810b01840519169066a3c340428c0b034a0ca44db839500350216030852b22d2190c78680df0c060cb415c8619010a2e6c1d9877d01ae0ddc8ff8d23011101ee27b83350be20eb476d80610c062a4c2df8967082214ba030c57901be022c29380611fa201c623a830f01d2001a030c07101be15e404581b100c201ec0ba81bd031a05aa03dc06100e204043c086d9007e022c0d8857901be0cd400282b91266487c09a807b029a126203dc4d900f6283416580db061e2dd46de407b861e43da038c061007e022c0de85790ae601c419a8005057205343638aed093213645e0921f1c26428c0f98d2a80e315e45228579158615e406f8ae10af2022c0d889790dbe1d3c15a8527037a06fc0c1807b1fa201c40a4407b80e22f04273407188e6140c57640618af2037c04581b10ae621d4184800d0126018400f8b490322025c0eb8a5f14a60ad454686da80c3024c06f808b0a4e06c42b9855d177601c4030807b016a277c51786ff13dd02d606f8573038a022a03dca5b152a27fc564860d0926204a030c0710116037c049857310ea15e4184800d0362157428582370c1218843c086d900c204c405a82c480c3037c04581bf037a024c03885790362157430486210f0202e43c587070f121d3c2938bbb0ae621d4184800d00c2075c03d84c9094209d203dca4d0db21cbc35585f90ea201ec52585c513a101ee4bc89d700f6276a05cc4730912124c2818ad114c60b6454d40b58c1215f42e682b3056a29240ea8a470b02124c0c1859f0dda2e1437d8163069501c604585271776037c049857310ea15e4184800d03622d244338097016a01c41598132816b037c2b98579011621d4184800d0322149c5dd80930a460a6c0c788fd01720f54486409381be00f404982b1000a0cd4045857310ea15e406f8309001a00fc0d8801f1692219c04b814d00e301c4243814b14dd025e0eb89e281270cd42bc80df007e180c76d8097003e024a050d21f0316056a049ca830169022e05083350ae6022c1868afb05a615e406f8093003e0c245a481c708e621740388486838f037c2b9857901260284169833501160c3457d83090a5a17c427d85ef007e007c5a48603075a1524250891a8127) (q (ReplayFast.packedGroup 6 0x4043c0875703be142c05f888082af17ac0af4155897604820a9c7bd02410546010810f02021e243a7899b11ea125c5ca41299bae24cc8c4899a80e711f413e406f825200ec2b783a704be1aec0b391a5037201cc037816f02a901ce0a981511ead01be0dc850b007615bc1d391a51b4e4aa482883df20aa104c735807300de1d7c09481450a3e3b7434584531256106c1cb905282ab16dc82d415182ae05540a89057209a3ed40478bf705e624f45a7416f84ee0a041004129807615bc1d3825f0f0202dc8d281b902de04a403a84731b1605c4479416fa55200ec2b783a704be1e0405b8167234a06e44af816f1b163f7c7f1862d07be3f9a0b7c1670372469437a816f007615bc1d3825f0f0202dc4af81718086063a0b7d1a50942126c225818902d7189c31680b10b7a348c0b4c0c5169d059e0dc91a50dea00ec2b790591b6601d40b3906902d23fa424d84051106090483581b31b7905a60dc803b0ade059c834850b082639c402d81451dcd059e8d2803b0ade06e49548f9082c7439487084a91f8d058600581c2816f04040074031806202da0afc03107fd056e0188478818b00c40624159806214020a7c0310b5905360188f66829700c43f2414980621e120a3c0310e0904d601883c4826700c48d0413180621d2208cc0310735044e01881a281fb00c432940fb806217d2076c2dd0805039e0188a1e81cb11b4081843308b5025601d82ab029d024e5108bc9155100f62638120801f00f4052861d001e0ba4072803b092602545f2857314061a1c02b83a70382067407380930c49039e00284c70f6610147c54095814a187401e800f05d2039401d84930bf22c6430f8781012a028652184f312e1025624982e91632187c5f987810bf2028404a8a20814329b42798976812b1e0436c866481271e0439786d90f06124c2fc8121087e06bc4d8859b0142290c1598a6c807b029430e84f90126037c030803d22d21d0c184835d012a44ec86d8c2921e1024e07680a501ce15cc07d801d23520f540728bbb024206c401d84930aba024c30f87870cda1e0436c8783141217e40d780fd184228fc4b889e503ae080c10083db048a477473b40ed814a039c2b980fb01ca2eec01d84930aba024c30f87810e5e03b207eca21198e29c207dc0a5183e039a076c121087e03b44d881b51441039e07380a481db10fc5c740e784d62d32072c0a501ce03b42b980e509f22eb48d483d50a4e187490f803b0616128429a40e7814a039407685731632157400f83b50c0e013c06d91f113ba2d8c239861f0f021e2436c874f039a039a076c031014a3c5c0728b8d18fa1a1c11e80ed0bde17a42f1879b009d03b65bd80a481cb029430e800f00c208f203fc59b12e100ce019807e81af00c418b8a4e817700c442640a58042029446c8021150a03ec4ac40a5804228ea04ac03b0ad200ec2b88b48811723dc5c883dd07d237aa044c3d5227628f203bc495007501ae1d4803a80d300c4549405f80f609e2028c0210b860402026c19f0d0e05ba018c65b162600c41308b82806300c4028803b04c20132028c0510c9a177404240518c9a180c30086050bba022401d808b04c200c402683a7080a104c25d8aed1a0a34445d7842107c20e4c03481151782043c080877b0f0219e43ab870910860fda026c21707ca0f7c67940318062098401d80892552013458986a103e6325a026c07700d500c6130803b011200c4301864f0c0a33241ef83e900be330466683950da6315c028804c81171804302826115da346a044c6010c0a2c4c24e8b8280bf00c45b683e5197d013601d849312d900c602f804d0076180c300803105d22e72026c603046e070c026407787d20f9467e406b99f20f9c68f404d80d608dc01d86030c0216f403b80890b760ba42c5807d25523afc0264089846e16f430180bf18e501de2de803b0c0618041e985ed1a122ecc8f7841302b22e22035c2370c06180403585bd00ee16ec2c585ed00bd01de142914f10c20f4c0168f9d045d01ae04a803b0c9a01ac1b7807701120f848d28b69047e2d8202fc6010c0a16f402f406b812a00ec326806b06de01dc1ec8089811208fc07640898b7a31ca03bcc67047e32b2035cc63047e32a2034c6030c020392026cb6107ce318a01dca1500762c0c02680a500ee01a46d68acc80d315dc03b404d80d602ec01d807700d22a7c321811315fa01342ce8089134501360898afd009a24e40dc80d680d301dc005806b011602ec03b860115fa03dc49c80fd00d2166433f8aa081fb013406b408b80ee06c47c3808a80d702ec01d807712722c0c45b847300d502ee05d803b160502ee39a8076814b285449c8aef023e29a2045c1b915f901a603b800b01ee143201dc07701fa28542ff803b160a01342cc80bb0ef100ee0528069159a046404582b91756048c01d828d04b6025438086ab155500ee04580a5066a0464112803b17e201a40898301000a269a045ca15154a0ad40898afd09e201342828e0f074e1b5c3708aef0116141c573842d09c2048208cca1514d218440348acd02262bf405281a90dba1b5c3b086e30a7a3ce439d85a106762a92034c069014902ee3ad80ba80d3285403b804308e60cdc31e8f7502422b9c071881d04362a940348a68814b044c57e811912ca01340524119809a044c57e81b90ac6) (ReplayFast.packedGroup 6 0x50a06cc1290aba047c30a862f08e6036409180df14622ca206cc129023e157430a84d50c5e469420292a91a46114c4ab83b70ee6059c18380090aba03b40a4815901fe03620b3c129023e4aa4004815f8aca02ca0a8ce0d01ea084a0a1c0af02a904ee2fd829882530ed4090c0df0001047e09083b50bd903ae07580df1656002c4aa811f1469048607580df00162d0208ac005015e115a087c0eb01be2a02085c4cd00810406003918880770f6c01d40f987be00ea07ac3e1007503c61f2803a80eb01d401d40eb8ad200ea06fc56f007503761ec803a81ab0f9c01d40d1891e00ea067c3d7007503361f1803a8197121401d40c3878600ea05fc4a50dcd02e625e8120816f130409040b588020482057c4c50241029632081208147005c45940318e4e0a4c0184037910e414476e8f571fbe415c21080c308d600da050c0e9031e1adc4468ed6813f401c316901c813b050c01d409782260332049c1c3169d01c65928071011701b4028c03b0102128c576865b00a203a403a8d5480db0bec26c806d066e220c32d876a800300045a340818002257a03fc0010a5101f60008b4880f7000403e407380020c6a036c00117810186000886280af000444940518002201a027c00117d5013600089ce80970004570404980022b0a020c001165d00fe0008a44803f00044dc401980022d2a007c5610075001e23e803a800b10bc09040018092000403080490002037c01d8571000a012411e84930c3a02d2000c001000e006451d4007800a032c00c89710032003c002800705d2134c3c58707003e02041788a04803f0ba400c8005000e134c3c086e91d0210040788120803300640e1801f007e06d4000861d01d222341658edd0dc20c2c3c58100807f263c00fc019000202dc3c086d9003e00fc4c4927f12f2037401a403f8c3a001c2bd85ed00760004303865b061e064c477401f8032070c05b87810db21874003857b0bda00040da8e3f20b20b2c00f8607061d007e06d866100760f5455b906307862ab200cc019036a003c08087810db2007c1658979007605fc3c4874f0f021ba40258aaf00e6048200fc019036a003c08087810db20b2c06d801f0c3a090c0da81010f021b6416285c70596077c07183eb15a1007e002809f001d006600c800509f2003c08080810f021b64374898f175a13241da8e81177622946eb83ef095a048200cc019000a001c26987890e9e007c1da8bbb0251007e00384d30f121d3c30e847717e603e42764019807e001e00c8007014900660028f9d0b5e11a409083ef03be001c00082111651001e00284ff17ca15cc76080a300324b12002c00700a2001400f8121001e04043c086e90db2001c024804f012e036c0d882cb01e10016002804901be003c003800500920ae44518333185e0d342b68bfd177e0c0c2f1804d1759007e00280df0091001e0078005009204043c086d9000e007c0da80b90596037c01d84930081007e0038049000a037c08087810db20ba430e803b08ee034431c80570116007a02bc049000a037c08087810d5630bc0918c21015e23aa00fc5f900da1d42003c0050092037c08087810bf20282002c04900ae001403f861d003e021c08087890e9e28840038a04800b012402b80050c3a01ec03080cf000a024c6108aa88127007c08087890e9e1e0436c803b09263cb476a8ad080f7007c08087810db200ec03d806d1c7e1e0436c808b9e5a26c2036c2e900da26142cd8aa680f7007c08087810db2013c06d82cb03622f2a002c0570092022c03d801f02021e04397800500760484246861301c601fe03f8a428117012403d801f02021e2c383805f15a2060c94489b080af007c08087810bf205cc3a880051dfd0146024804b885e3d2c7d7404985d20124000895901aa125c26586250f021aac51d80af02461ef408a404980021faa010c9170241001e2448ed4800317e401081df02021e04397803b0002001c024800509260484428804b0b322c6a025c8230da21d42024c007164a02fa003c00700023bfa003c001004204043c08007148216645604007804204043c086d91c1e012a000c50b0096001c18081d10042077c0808781036238441d380bf00ae01243338263243e03ac200813b0001012605f80210a16012c003830102021e040ef81b11c220e9c02b81d1007618742498049062a487c049849915e1012605f80210a16001c18080570276022c12c825125b201242858007036207440758001807600840ef804b02021e0470883a71d3e036c028817b0001022e01d80210a16012c00381010f02077c0d88e11074e074430e8ec10552487c250883c80af0cd415c8005044a2d445d5400780ae001c30e8057061e00ec215865b013a03ac2de84a1011503ae1ea88611f39027625085471859024e01d802102021e0439786eb0a161874154857b040e3e74200812110a2024a02bc63f017e0cdc3d4841501f9001e23a80e90c3a0c3c003404b81d600840ef80bf0a16187441880f5098e1004002810f1f3a054400a809d02161fbc2bd8c4d00ae012c1db861d10ee12647824151898e226413240f5804203ac05f812102021e043748a2b01ea03c2087c223054503ae01081df1486166431c80ea81e327cc7a48a2a817f057c0a8802102021e0436c850b021e2734078898d017e25e44b8415f8042)))) (q (q (ReplayFast.packedGroup 6 0x70c01a805e8057007c0e18cd7006a00aa02fcc35119e03e40678da8806f009c02f4001806e0002001c003014103fe0b5800080f3000c03c406780ce0002031c00300c503de07b800081eb000c49240ed80061f42075ccfb0001039e287800081c3000c5d240dd80061ada06bc00309d1033600187908177000c75540b592ae0002053cb570001029631a80008147000c19c409f8c5e0002049c6290001022e30b800081131854000408780062b42041c00306b901fe001818680fb000c493407b80062812039c633000101b60018ada8083144c020406180060c1a02bc00315a9011e001818e8017000430a800100060d742ae8629001a011c28a855f11c2002a028c003000202bc002801f00da115408a92a900ae1e340c78791000e0184028406d8006063c3c8805700da00840b6914f00e30004239809d0aba18b404f806700764012036c0010006015c3c8818f08e6001405780a52552014430a809700c315dc00180091b3e3fa403a81f9039e24ba028c0510012367c030902080a30144000406180ea1d2a028c09f0aba01443a5405f89920222003c077000e253202bd1a5247e0082028c07500cd002e0008003140a060c0058a3b1456242402b84c900a1015e0008481030617ec07b89e7148616641a240518006000451589090902063c0058a3b147e158c0618777013e4082027c003161e2b440c1800701d2063c24d84751dad010e1e9801a806701ac1154031909e28e200dd051209e00ec6d34003800206dc00d804f0005006e0008051008600c4316830500064aa400d803300ae02c40af4057800200c40218003060a18b402892a9003600cc8d280090d2618ac225813100ae02ca028c00300a2013e209804e80af000400180a9008600c48d2862d0c56113c22580090d262af402b837d03f5015e3438113039101460008031060a010c00191a50c5a18ac227844b076a070c0048693026a05340fd40318006104c018804f8002010c001844f0f920cdc00582ad0d4e02ec0514031806201366918000806300040018043234a08cc004844b0016070c02686270b7a013c1c48031169d013e000804300064694225891302d1013600080430386000c2298dad014e37cc82c803501060434500900e8007196c000804d0086000c31682330aee013c489800b0b7a13242fb80c703863c8408381e9169d013e0008043000618b41c580510002013c02180030c5a0e2c026802109aa002c2de835518ba0394685803519ae415a027c0010086000c31685770b7a0e24393804e80a30584000404d8002010c02689130006114422680f3027218b411985f701661dc40b5404d8002000c2bb8139009a079c027c001008618b400585bd0716024a026c0010086000c31680f30b7a04241aa80b28007196c00080431b5a000c2f186150c562484026865122d20b3c0e18490809b012c04a40038002010c318805106fe19446d6804f055602741be83370006002c2df81c3010601341a082950262078c002844d002e135466b91db1dca0514737404d809a303a028c0011b5a000c441404fa52a311422d404d81ae035406e8daa800718fc052889f000613540ff87728097000400580eb021d00f601e81628093038409681168083144425c403f8aee000201ec8ab007603d2015d06120ce03e432d8db0804f22dc000401f8016000200cc21d09c9000600c8001010e014200cc019000201441da8027015e029401e805f01cd00660008051007a3bcc26a810b00fe0f4c03987d4800300f402580490032042c31d8001003e013401f8019021618ec01580010bf616743ba917715b21cdc0dd815d02760b14066846e803f17ec00f859d0306463200cc04100a200645928005099203fc0304041807a014400c8b25007e001426480010082013403d807f000e1d6428e804f0e9a3d3c04540198082001c01e804b00ae00042fd806d144e0062036c11100a100ae2a3802b0c76013c0768072805704840248001007e057400f80c300fa01b4030807b005501b600f8f9d07de264c05a40498002037c01e8051000200fc024804b0082383c3db86df00321d3c088810b020101260388048807b046401e80511de600042ce81ad00da00647ce83ef016a0104085858c80db0144036803d1de601ec00080df17c10466028806d00990446264800501ff02d411d808b816a020201ec08b007a088407f403d807a2f1c02840ff80a200f43e18051007a03fc2938b3e81ff00f43f88050810300140a1403d80a201b40e1807b010215ec2f68075026d009e05a84f9007a009c29640f5a1de3f2425490ea81db02d47ce40d98232195a06bcfe11b5204447ac40c9800e28c205bc0c91f1d029e78d80a71e2644ec78a80f5234a3532053c0dd07a63c52004c12900160024053844b089e0212053c129116e047a004d2a90aba04a408f91a50012054c05b80a70992063c08e8124816f10143b940a78992036400484130252047c30a80b7008617dc225845301ae020c123400982520edc2ae811f0c2a002444f80a681b304a41db855d023e18548d280090dca0364053c0b7008604946d6844b089e006c0a38301080a02ec09a80a7016204c41a040d9a34a054c20280d901da03d480d84a91f5503b66bc84a91b3103666ce80f5203d02de2ae8129023e18543178957089e101406c80b70792) (ReplayFast.packedGroup 5 0x27407a84cd2222442401d8e168053196c004809d01be037200cc0af000a006c55c80290229001e02380070032196c066811b00e10066023800700a2135400d8473234a104c004801901ea133474b81410191006626a8067205a01d466b4007808e005404584c9013e0a742de80070032001408a845515720214014c25302a5006626a801900ea366c7098185099a015a00cc4d51246242466b8e1321a607e400c400185ce0002011c2e100010086049800080374994000401785c6000200ac0610001002e6c58fe701e23f82000c04d0002022c005849b0cb608cc00b801b0896005405480b1018a0ebc1db802f133e0bfa00ac0150002006c005849b0896022c32d82330a16113c04b802301fa016c03f8d0b080a0082011c06f1211008600080eb0b6e022c081815b00461654059821f0452028a00dc00b07a6196c24d801b1752034c0a9803d0042101c07240218002196c00583d30036034c5d4849b02a600f4014823301d60054285808b080e025c07f401b8002196c119801b1d06463c073401b8002196c119808b0052053c15c800b01d6126c00a850b003602bc01080b9012e03fc077401b8052005c00080eb0b7a16dc00583d30cb608cc24d80150116006c0628ddb008a2f3a00dc0010466022c0a782b9057a142c00580b1122602fc0388883099200f404b8409003600b4414880305f100b60c084ee8053005c000800b07a6196c24d85ef086200140ab84d503ca04f40218794802f000407585b700160f4c32d82330936022c00b8029005a0aec1e78133189a076c224844b000a164c07e84d50086039c0188001063e161a021cba9006307fc01e4015803e2564594806d030a002c24d8075002a00c42668050802b44f400a40318cb601d46f840158cb63642006c151006100060008f81009a007c0828f850602083c00f8001020a0c0400a804d1f0a305a000c65b009a002c02e8047003e000409c816d08a611443c681e707aa01c4021800d009601e40f780590129000600f804d00ba03b40238d0b000206c40e18bd11212248c06b808302563c4409f9002800300045a785bd0921000600580471a16242400f804d08e6028445681e90c4621d41378e8312b212cc0dc800080bb126c005c10100150116006805d008a14ec662400b8cb6033c01383d300be01cc2f28411080a08ec0aa800b099a37c407c90ee8017009c05280cf07a6017c20880730bca1e8c22b80db08260e9c045801f015621d40e18069001502ae5a78c4d041602ac4dd40cf804e033c080c5bd0149033e039808b0cb63a2443a8c2c814309540f3405f80be37ac07890de80bf033c07c8de8806b)) (q (ReplayFast.packedGroup 4 0x154c023800500022ea405b845b005e00242098cd71d2e40b40a28f2a80170f4c009805109aa011c0008ba90016003c004902d19ae00c4056401387a6014426a80470002002c0078405001240b481284a91f61003e02884d5003e000407a807901ba1334061800f2221002e00f8051008e0004016809d00f2003c06e4005808e00042f2809f0892001405a865b0556007c014802c8003000400d80368003011c0128139000e005415c803b0036004c00b8001175211b48b092df066232c4058805500c632cc00e8035119e032c07a80390015004e01e80250272137c00985ef086623349508015003216f400382b90076006c264802700d200ac03b88cf004604f41bb4013802a04e401080070572190c00d80d90026132405384550a42101401380b30b6e2514284403d804a04e400380150572008400d80b106b20c0c01381e4804b00ec00d84c9000e045401e804302ca2ea402984a70049010e023801b099211740038015057200f41ac8cb10e32049c01d80430002026a021c007002a0d6405882b9004205e4181869d01ee019201ec01b0992115c21981150076001c081807f094e1354012c0690055004e00380150076023c012809100260234054832d16b20704079807f0046026a01dc01b013100c600d8453005f00243ff402d89aa) (q (ReplayFast.packedGroup 3 0x407480e11db1002e0008009010e01b403580df04e1001e000800b010e001c004801f00fa034403a80dd0091002e000801f009e001c5d88008800f001c00480e30012158c278806b034d0026004801f14750026000807b144201ac004890901a211d405e400980ea2422003c001009d001606f8032800300040048007099201a405d4001801202a400780010016022400280070c8603dc21581dd018e052c16085bf025e03ec0f5869080131324002800f08b6104c0058001234a0aac00384df01ee0044040804700120032007d23f0002002c044809f08a6011c22882ab019a0272005c00b000a48fc8d280c68013) (ReplayFast.packedGroup 2 0xf800101d200140278009000e002c00680030306011c00d80e31db213ac22380d50cb6351a006c47301a2009c4aa4005801a0004003804f001209fc002400d8002013c013847301ee00fc023800900d6003407180410181003600480e30182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34770 : (runProg 6 (evenMask 217) (s34770,get4 s34770 0) p34770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h48 h63 h64 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s34770 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4259 u90 90),Z7438,(R u1 Z4 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5348 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 Z1905 102),Z6212,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6861,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4478 u100 100) u107 107),(R Z7589 u28 28),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2249 48),(R Z6410 u28 28),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3382,Z6985,Z3382,Z3382⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4793 u76 76) u90 90),Z7799,(R Z540 u76 76)⟩,⟨Z1392,(R Z5700 u100 100),Z1392,Z1392⟩,⟨(R u121 Z2547 121),Z6628,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7116,Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u14 Z771 14) 48),Z5222,(R u48 (R u14 Z771 14) 48),(R u48 (R u14 Z771 14) 48)⟩,⟨Z1646,Z6008,Z1646,Z1646⟩,⟨Z2723,(R Z6769 u28 28),Z2723,Z2723⟩,⟨Z3859,(R Z7254 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4296 u90 90),Z7472,(R u65 Z27 65)⟩,⟨Z1054,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6272,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6888,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4591 u107 107),Z7622,(R u7 Z304 7)⟩,⟨(R u20 Z1194 20),(R Z5528 u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6448,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3443,Z7042,Z3443,Z3443⟩⟩,⟨⟨(R Z572 u28 28),(R Z4822 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1478,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1478,Z1478⟩,⟨Z2589,Z6696,Z2589,Z2589⟩,⟨Z3661,Z7154,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R Z5252 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z6062 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z6793,Z2825,Z2825⟩,⟨(R Z3895 u76 76),Z7294,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4339,(R Z7512 u28 28),(R u1 Z43 1)⟩,⟨Z1086,(R Z5413 u90 90),Z1086,Z1086⟩,⟨(R Z2159 u46 46),Z6326,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6915,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4645 u63 63) u127 127),Z7699,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,Z6506,Z2346,Z2346⟩,⟨Z3519,Z7066,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z654 14),(R Z4864 u76 76),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1564,(R (R Z5856 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2642,Z6728,Z2642,Z2642⟩,⟨Z3738,Z7190,Z3738,Z3738⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5291 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1770,Z6112,Z1770,Z1770⟩,⟨(R u57 Z2938 57),Z6812,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7333 u28 28),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4402,Z7549,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R (R Z5442 u63 63) u127 127),Z1116,Z1116⟩,⟨Z2196,Z6368,Z2196,Z2196⟩,⟨Z3328,Z6939,Z3328,Z3328⟩⟩,⟨⟨Z456,(R (R Z4732 u63 63) u127 127),(R Z7742 u28 28),Z456⟩,⟨Z1372,(R (R Z5652 u63 63) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6564 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3570,Z7089,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R Z5193 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u127 127),Z5974,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2669,Z6750,Z2669,Z2669⟩,⟨Z3789,Z7216,Z3789,Z3789⟩⟩,⟨⟨Z961,(R Z5323 u90 90),Z961,Z961⟩,⟨Z1828,Z6158,Z1828,Z1828⟩,⟨(R u121 Z2954 121),Z6835,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4200,Z7403,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4267 u90 90) u100 100),(R Z7447 u28 28),(R u1 Z15 1)⟩,⟨Z1025,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6232,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u57 Z3020 57),Z6867,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4511 u63 63) u100 100) u127 127),(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z5504,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2254 48),Z6420,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3388,Z7003,Z3388,Z3388⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),Z7815,(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5756 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2556,Z6646,Z2556,Z2556⟩,⟨Z3620,Z7122,Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),Z5229,(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R Z1657 u128 128),Z6022,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2735,Z6776,Z2735,Z2735⟩,⟨Z3863,Z7265,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4308 u90 90),Z7483,(R u65 Z31 65)⟩,⟨Z1064,(R (R Z5388 u90 90) u107 107),Z1064,Z1064⟩,⟨(R u57 Z2086 57),Z6288,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3106,Z6892,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z324 71),(R Z4602 u107 107),Z7637,(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R (R Z5550 u63 63) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,Z6462,Z2310,Z2310⟩,⟨Z3451,Z7047,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z609 14),(R Z4833 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1495,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1495,Z1495⟩,⟨(R Z2607 u118 118),Z6710,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3668,Z7168,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z6074,Z1726,Z1726⟩,⟨(R (R Z2849 u56 56) u63 63),Z6798,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7299,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4356,Z7518,(R u65 Z64 65)⟩,⟨(R Z1097 u30 30),(R Z5419 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2163,Z6340,Z2163,Z2163⟩,⟨(R u126 Z3198 126),(R Z6922 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4692 u63 63) u127 127),Z7712,(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5593 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6518,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3525,Z7070,Z3525,Z3525⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z4871 u76 76) u107 107),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R Z1578 u63 63),(R (R Z5868 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2647,Z6735,Z2647,Z2647⟩,⟨Z3756,Z7195,Z3756,Z3756⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5306 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1788,Z6118,Z1788,Z1788⟩,⟨(R u57 Z2942 57),Z6817,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4028 u76 76),(R Z7355 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4415,Z7562,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2206,Z6376,Z2206,Z2206⟩,⟨Z3337,Z6948,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4771 u76 76),(R Z7747 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1376,(R (R Z5674 u100 100) u107 107),Z1376,Z1376⟩,⟨(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),Z6580,(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64)⟩,⟨Z3589,Z7094,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5199 u90 90) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,Z5982,Z1614,Z1614⟩,⟨(R u20 Z2676 20),(R Z6754 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3817,Z7223,Z3817,Z3817⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5328 u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1838,Z6172,Z1838,Z1838⟩,⟨(R u121 Z2958 121),(R Z6840 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4214,Z7409,Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4279 u90 90) u107 107),(R Z7452 u28 28),(R u65 Z19 65)⟩,⟨Z1038,(R (R Z5359 u90 90) u100 100),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6248,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u57 Z3033 57),Z6873,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4568,Z7608,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z5513,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,Z6426,Z2258,Z2258⟩,⟨Z3425,Z7026,Z3425,Z3425⟩⟩,⟨⟨Z551,(R Z4807 u76 76),Z7830,Z551⟩,⟨Z1447,(R (R Z5767 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2572,Z6658,Z2572,Z2572⟩,⟨Z3642,(R Z7128 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z811,Z5237,Z811,Z811⟩,⟨(R u1 Z1666 1),Z6032,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2766 u118 118),(R Z6783 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3873,Z7279,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7491 u28 28),Z35⟩,⟨Z1073,(R Z5395 u90 90),Z1073,Z1073⟩,⟨(R u121 Z2117 121),Z6304,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u128 128),Z6897,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7688 u28 28),(R u71 Z330 71)⟩,⟨Z1235,Z5561,Z1235,Z1235⟩,⟨(R Z2320 u46 46),Z6472,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩,⟨⟨Z641,(R (R Z4839 u76 76) u100 100),Z641,Z641⟩,⟨Z1499,Z5826,Z1499,Z1499⟩,⟨Z2613,Z6715,Z2613,Z2613⟩,⟨Z3710,Z7175,Z3710,Z3710⟩⟩,⟨⟨Z864,(R (R Z5276 u63 63) u127 127),Z864,Z864⟩,⟨(R u102 Z1744 102),Z6092,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2855 120),Z6803,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z3999 u76 76),Z7305,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4376 u100 100),(R Z7524 u28 28),(R u65 Z68 65)⟩,⟨Z1103,Z5427,Z1103,Z1103⟩,⟨Z2175,Z6352,Z2175,Z2175⟩,⟨(R u126 Z3209 126),Z6928,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4706 u63 63) u127 127),Z7721,(R u65 Z427 65)⟩,⟨Z1353,(R (R Z5616 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u48 Z2405 48),Z6532,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3534,Z7074,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R Z4879 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,Z5930,Z1582,Z1582⟩,⟨Z2660,Z6741,Z2660,Z2660⟩,⟨Z3763,Z7200,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z919 20),(R Z5313 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6132 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2946 57),Z6822,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4042 u76 76),Z7367,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4422 u100 100),Z7572,(R u20 Z158 20)⟩,⟨(R u7 Z1132 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z6392,Z2212,Z2212⟩,⟨Z3352,Z6957,Z3352,Z3352⟩⟩,⟨⟨Z493,(R Z4779 u76 76),(R Z7752 u28 28),Z493⟩,⟨Z1381,(R Z5683 u100 100),Z1381,Z1381⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7099,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5990 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2686 20),Z6758,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3825,Z7240,Z3825,Z3825⟩⟩,⟨⟨(R u20 Z974 20),(R Z5336 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1885,Z6188,Z1885,Z1885⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4238,Z7417,Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4290 u90 90),Z7466,(R u65 Z23 65)⟩,⟨Z1047,(R Z5376 u90 90),Z1047,Z1047⟩,⟨(R (R u102 Z1975 102) u118 118),Z6260,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3059 121),Z6884,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z264 14),Z4576,Z7615,(R u14 Z264 14)⟩,⟨Z1177,(R (R Z5520 u63 63) u127 127),Z1177,Z1177⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6440,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3433,Z7037,Z3433,Z3433⟩⟩,⟨⟨Z559,(R (R Z4814 u76 76) u100 100),Z559,Z559⟩,⟨(R Z1470 u30 30),Z5784,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2582,Z6672,Z2582,Z2582⟩,⟨Z3649,(R Z7133 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),Z5243,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6048,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2777 62),Z6787,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3877,Z7287,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4331,Z7499,(R u1 Z39 1)⟩,⟨Z1077,(R Z5406 u90 90),Z1077,Z1077⟩,⟨(R Z2131 u107 107),Z6316,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6902,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4632,(R Z7693 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z5573,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,Z6492,Z2339,Z2339⟩,⟨Z3505,Z7060,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R (R Z4848 u63 63) u76 76) u100 100) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5831 u63 63) u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2630,Z6722,Z2630,Z2630⟩,⟨Z3719,Z7182,Z3719,Z3719⟩⟩,⟨⟨(R u20 Z879 20),(R Z5283 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u102 Z1757 102),Z6102,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2911 120),(R Z6808 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R Z4011 u76 76),Z7314,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨Z87,Z4390,(R Z7529 u28 28),Z87⟩,⟨Z1108,Z5433,Z1108,Z1108⟩,⟨Z2186,Z6360,Z2186,Z2186⟩,⟨Z3321,Z6934,Z3321,Z3321⟩⟩,⟨⟨Z436,(R (R Z4718 u63 63) u127 127),(R Z7737 u28 28),Z436⟩,⟨(R Z1363 u28 28),Z5639,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R Z6548 u28 28),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3564,Z7080,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,Z5962,Z1591,Z1591⟩,⟨Z2664,Z6746,Z2664,Z2664⟩,⟨Z3778,Z7207,Z3778,Z3778⟩⟩,⟨⟨Z943,(R (R Z5318 u90 90) u107 107),Z943,Z943⟩,⟨Z1821,Z6142,Z1821,Z1821⟩,⟨(R u121 Z2950 121),Z6830,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4192 u90 90),Z7387,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4452,Z7582,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5483,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z6400,Z2245,Z2245⟩,⟨Z3372,Z6965,Z3372,Z3372⟩⟩,⟨⟨Z517,(R (R Z4785 u76 76) u90 90),(R Z7764 u28 28),Z517⟩,⟨Z1388,(R Z5694 u100 100),Z1388,Z1388⟩,⟨(R u121 Z2538 121),Z6614,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3611,Z7105,Z3611,Z3611⟩⟩,⟨⟨Z754,Z5214,Z754,Z754⟩,⟨Z1638,Z6000,Z1638,Z1638⟩,⟨(R u120 Z2703 120),Z6764,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3839,Z7245,Z3839,Z3839⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5343 u90 90) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1895 u38 38),Z6200,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6850,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4250 u63 63) u127 127),Z7427,(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4260 u90 90),(R Z7444 u28 28),(R u1 Z7 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5350 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1923 u103 103),Z6220,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6863,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z194,(R Z4484 u100 100),(R Z7590 u28 28),Z194⟩,⟨(R u7 Z1149 7),Z5495,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,(R Z6411 u28 28),Z2250,Z2250⟩,⟨Z3384,Z6986,Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4794 u76 76) u90 90),Z7801,(R (R Z541 u76 76) u107 107)⟩,⟨Z1393,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z6632,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z7118 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u14 Z774 14) 48),(R Z5223 u100 100),(R u48 (R u14 Z774 14) 48),(R u48 (R u14 Z774 14) 48)⟩,⟨Z1649,Z6014,Z1649,Z1649⟩,⟨Z2729,Z6770,Z2729,Z2729⟩,⟨Z3860,(R Z7255 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4300 u90 90),Z7476,(R u65 Z28 65)⟩,⟨Z1056,(R (R Z5384 u90 90) u107 107),Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z6280,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6889,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4592 u107 107),Z7627,(R u7 Z305 7)⟩,⟨(R u20 Z1199 20),(R Z5530 u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6452,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3445,(R Z7043 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R (R Z4825 u63 63) u76 76) u127 127),Z599,Z599⟩,⟨Z1479,(R Z5802 u107 107),Z1479,Z1479⟩,⟨Z2590,Z6700,Z2590,Z2590⟩,⟨Z3663,Z7156,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z5253 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z6064 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2837,Z6794,Z2837,Z2837⟩,⟨Z3942,Z7295,Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,Z7513,(R u1 Z44 1)⟩,⟨Z1088,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1088,Z1088⟩,⟨Z2160,Z6328,Z2160,Z2160⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6918,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4646 u63 63) u127 127),Z7705,(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R (R Z5586 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,Z6508,Z2347,Z2347⟩,⟨Z3521,Z7067,Z3521,Z3521⟩⟩,⟨⟨(R u14 Z657 14),(R Z4866 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1565,Z5858,Z1565,Z1565⟩,⟨Z2643,Z6731,Z2643,Z2643⟩,⟨Z3739,Z7191,Z3739,Z3739⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5299,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1773,Z6114,Z1773,Z1773⟩,⟨(R u57 Z2939 57),Z6814,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4018 u76 76),Z7337,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4404,Z7550,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R Z5444 u100 100),Z1119,Z1119⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨Z3331,Z6940,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4768 u76 76) u90 90),(R Z7744 u28 28),(R u14 Z459 14)⟩,⟨Z1373,(R (R Z5663 u100 100) u107 107),Z1373,Z1373⟩,⟨(R u48 Z2461 48),(R Z6568 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3572,Z7091,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R Z5195 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u127 127),Z5976,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u20 Z2670 20),Z6751,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3801,(R Z7217 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z964 u84 84),(R Z5325 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1832,Z6160,Z1832,Z1832⟩,⟨(R u121 Z2955 121),Z6836,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4201,Z7404,Z4201,Z4201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4268 u90 90) u100 100),(R Z7449 u28 28),(R u1 Z16 1)⟩,⟨Z1028,(R (R Z5355 u90 90) u100 100),Z1028,Z1028⟩,⟨(R u102 Z1955 102),Z6236,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3021 57),Z6868,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4512 u63 63) u100 100) u127 127),(R Z7595 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5505 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2255 48),Z6422,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩,⟨⟨Z547,(R Z4799 u76 76),Z7822,Z547⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5757 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2560,Z6648,Z2560,Z2560⟩,⟨Z3632,Z7124,Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),Z5231,(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨(R Z1658 u128 128),Z6024,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2740,Z6779,Z2740,Z2740⟩,⟨Z3864,Z7266,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4309 u63 63) u90 90) u127 127),Z7484,(R u65 Z32 65)⟩,⟨Z1067,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1067,Z1067⟩,⟨(R u57 Z2089 57),Z6292,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,Z6893,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z325 71),(R Z4608 u107 107),(R Z7643 u28 28),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),(R Z5551 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2313,Z6464,Z2313,Z2313⟩,⟨Z3452,Z7049,Z3452,Z3452⟩⟩,⟨⟨Z615,(R Z4834 u76 76),Z615,Z615⟩,⟨Z1496,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1496,Z1496⟩,⟨(R Z2608 u118 118),Z6712,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3670,Z7170,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R Z5268 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u38 38),Z6076,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6799,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨(R Z3992 u76 76),Z7300,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,Z7520,(R u65 Z65 65)⟩,⟨Z1099,Z5421,Z1099,Z1099⟩,⟨Z2164,Z6344,Z2164,Z2164⟩,⟨(R u126 Z3199 126),Z6924,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4696,Z7714,(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5596 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3527,Z7071,Z3527,Z3527⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4874 u76 76) u107 107),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R (R Z5871 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2649,Z6737,Z2649,Z2649⟩,⟨Z3759,Z7196,Z3759,Z3759⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5308,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1790,Z6120,Z1790,Z1790⟩,⟨(R u57 Z2943 57),Z6818,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4030 u76 76),(R Z7356 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4416,Z7564,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u118 118),Z5468,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2207,Z6378,Z2207,Z2207⟩,⟨Z3339,(R Z6949 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4774 u76 76),(R Z7748 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1377,(R (R Z5676 u100 100) u107 107),Z1377,Z1377⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6592,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3591,Z7095,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z740 71),(R Z5202 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5984,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2680,Z6755,Z2680,Z2680⟩,⟨Z3820,Z7224,Z3820,Z3820⟩⟩,⟨⟨Z969,(R Z5330 u90 90),Z969,Z969⟩,⟨(R Z1839 u40 40),Z6176,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2959 121),(R Z6841 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4216,Z7410,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4280 u90 90) u107 107),Z7454,(R u65 Z20 65)⟩,⟨Z1041,(R (R Z5361 u90 90) u100 100),Z1041,Z1041⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6252,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z3034 57),Z6878,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,Z7610,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z5515,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2259 48),Z6427,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3427,Z7031,Z3427,Z3427⟩⟩,⟨⟨Z553,(R Z4808 u76 76),Z7849,Z553⟩,⟨Z1459,Z5777,Z1459,Z1459⟩,⟨Z2573,Z6664,Z2573,Z2573⟩,⟨Z3644,(R Z7129 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z5238 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z6036,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2767 u118 118),Z6784,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3874,Z7280,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4315,Z7494,(R u1 Z36 1)⟩,⟨Z1074,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1074,Z1074⟩,⟨(R u121 Z2119 121),Z6308,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),Z6898,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R Z4620 u63 63) u107 107) u127 127),(R Z7689 u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u57 Z1239 57),Z5562,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z6484,Z2332,Z2332⟩,⟨Z3500,Z7056,Z3500,Z3500⟩⟩,⟨⟨Z644,(R (R (R Z4840 u76 76) u100 100) u107 107),Z644,Z644⟩,⟨(R u126 Z1530 126),(R (R Z5827 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2619,Z6716,Z2619,Z2619⟩,⟨Z3713,(R Z7178 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z868 20),(R Z5279 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1746,Z6094,Z1746,Z1746⟩,⟨(R u120 Z2858 120),Z6804,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4000 u76 76),Z7309,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4383,(R Z7525 u28 28),(R u65 Z69 65)⟩,⟨Z1104,Z5429,Z1104,Z1104⟩,⟨Z2177,Z6354,Z2177,Z2177⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6930,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4707 u63 63) u127 127),Z7727,(R u65 Z428 65)⟩,⟨Z1358,(R Z5623 u107 107),Z1358,Z1358⟩,⟨(R u48 Z2406 48),(R Z6534 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3546,Z7075,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,Z5956,Z1584,Z1584⟩,⟨Z2661,Z6742,Z2661,Z2661⟩,⟨Z3764,Z7202,Z3764,Z3764⟩⟩,⟨⟨(R u20 Z922 20),(R Z5314 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6134,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4043 u76 76),Z7377,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4423 u100 100),Z7576,(R u20 Z160 20)⟩,⟨(R u7 Z1135 7),(R Z5475 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z6394,Z2242,Z2242⟩,⟨Z3353,Z6958,Z3353,Z3353⟩⟩,⟨⟨Z503,(R Z4780 u76 76),(R Z7753 u28 28),Z503⟩,⟨Z1384,(R Z5685 u100 100),Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,Z7100,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z748 71),Z5209,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,(R Z5992 u28 28),Z1634,Z1634⟩,⟨(R u120 Z2693 120),Z6760,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3830,Z7241,Z3830,Z3830⟩⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1888,Z6192,Z1888,Z1888⟩,⟨(R u121 Z2963 121),(R Z6846 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4239,Z7419,Z4239,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4291 u90 90),Z7468,(R u65 Z24 65)⟩,⟨Z1049,(R Z5377 u90 90),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6264,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6885,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4586 u63 63) u127 127),Z7616,(R Z270 u38 38)⟩,⟨Z1182,(R Z5522 u100 100),Z1182,Z1182⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6442,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3434,Z7038,Z3434,Z3434⟩⟩,⟨⟨Z561,(R Z4816 u76 76),Z561,Z561⟩,⟨(R Z1472 u30 30),(R (R Z5785 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2584,Z6690,Z2584,Z2584⟩,⟨Z3651,(R Z7135 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5246 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1695 65),Z6052,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2781 62),Z6789,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3878,Z7288,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4332,Z7501,(R u1 Z40 1)⟩,⟨Z1079,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1079,Z1079⟩,⟨Z2136,Z6320,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6903,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4635,(R Z7694 u28 28),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,(R Z6496 u28 28),Z2342,Z2342⟩,⟨Z3509,Z7061,Z3509,Z3509⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4859 u76 76) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1553,(R (R Z5834 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2632,Z6724,Z2632,Z2632⟩,⟨Z3733,Z7185,Z3733,Z3733⟩⟩,⟨⟨Z882,(R (R (R Z5284 u63 63) u107 107) u127 127),Z882,Z882⟩,⟨Z1758,Z6104,Z1758,Z1758⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6809,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4012 u76 76),(R Z7322 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4391,(R Z7530 u28 28),Z88⟩,⟨Z1110,Z5438,Z1110,Z1110⟩,⟨Z2187,(R Z6362 u28 28),Z2187,Z2187⟩,⟨Z3322,Z6935,Z3322,Z3322⟩⟩,⟨⟨Z440,(R (R Z4719 u63 63) u127 127),(R Z7739 u28 28),Z440⟩,⟨(R Z1364 u28 28),(R (R Z5642 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z6554 u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3566,Z7081,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,Z5964,Z1600,Z1600⟩,⟨Z2665,Z6747,Z2665,Z2665⟩,⟨Z3780,Z7209,Z3780,Z3780⟩⟩,⟨⟨Z954,(R Z5319 u90 90),Z954,Z954⟩,⟨Z1822,Z6144,Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z6831,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4196,Z7392,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4463,Z7584,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1143 7),Z5484,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,Z6404,Z2246,Z2246⟩,⟨Z3373,(R Z6972 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z518,(R (R Z4786 u76 76) u90 90),(R Z7765 u28 28),Z518⟩,⟨Z1389,(R Z5696 u100 100),Z1389,Z1389⟩,⟨(R u121 Z2541 121),Z6620,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3612,Z7106,Z3612,Z3612⟩⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨Z1640,Z6001,Z1640,Z1640⟩,⟨(R (R Z2716 u84 84) u100 100),Z6765,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3841,(R Z7249 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R u20 Z983 20),(R Z5344 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1897,Z6202,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6853,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4251 u63 63) u127 127),Z7428,(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4263 u90 90),(R Z7445 u28 28),(R u1 Z12 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6224,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6865,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4508 u100 100),(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2251,(R Z6412 u28 28),Z2251,Z2251⟩,⟨Z3385,(R Z6995 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4795 u76 76) u90 90),Z7813,(R (R Z543 u76 76) u107 107)⟩,⟨Z1427,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1427,Z1427⟩,⟨(R u121 Z2550 121),Z6638,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3618,Z7120,Z3618,Z3618⟩⟩,⟨⟨(R u48 Z777 48),Z5225,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1654 u128 128),Z6016,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2731,Z6772,Z2731,Z2731⟩,⟨Z3861,Z7259,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4306 u90 90),Z7477,(R u65 Z29 65)⟩,⟨Z1058,(R (R Z5385 u90 90) u107 107),Z1058,Z1058⟩,⟨(R u7 Z1997 7),Z6281,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6890,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4598 u107 107),Z7628,(R u7 Z308 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5531 u63 63) u100 100) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,(R Z6456 u28 28),Z2295,Z2295⟩,⟨Z3446,Z7044,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4829 u76 76) u107 107),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1481,(R Z5803 u107 107),Z1481,Z1481⟩,⟨Z2596,Z6704,Z2596,Z2596⟩,⟨Z3665,Z7161,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),(R Z5254 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z6068,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2838,Z6795,Z2838,Z2838⟩,⟨(R Z3983 u76 76),Z7296,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4348,Z7515,(R u65 Z62 65)⟩,⟨Z1092,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1092,Z1092⟩,⟨(R Z2161 u46 46),Z6334,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z3181 62),Z6919,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4647 u63 63) u127 127),Z7708,(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5589 u100 100) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),Z6510,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,Z7068,Z3522,Z3522⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1574,(R (R Z5859 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2645,Z6732,Z2645,Z2645⟩,⟨Z3741,(R Z7192 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R Z913 u84 84),Z5301,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1777,Z6115,Z1777,Z1777⟩,⟨(R u57 Z2940 57),Z6815,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4019 u76 76),Z7347,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4407,Z7555,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5449 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2200,Z6372,Z2200,Z2200⟩,⟨Z3333,Z6942,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4769 u76 76),(R Z7745 u28 28),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1374,(R Z5668 u100 100),Z1374,Z1374⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),Z6572,(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,⟨Z3574,Z7092,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5196 u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1605 u127 127),Z5977,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2674,Z6752,Z2674,Z2674⟩,⟨Z3803,Z7219,Z3803,Z3803⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,Z6162,Z1833,Z1833⟩,⟨(R u121 Z2956 121),Z6837,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4202,Z7405,Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4275 u90 90),(R Z7450 u28 28),(R u1 Z17 1)⟩,⟨Z1030,(R (R Z5357 u90 90) u100 100),Z1030,Z1030⟩,⟨(R u102 Z1957 102),Z6240,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3022 57),Z6871,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4556 u107 107),(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z6424,Z2256,Z2256⟩,⟨Z3422,Z7023,Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4800 u76 76),Z7827,Z548⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5759 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2566,Z6650,Z2566,Z2566⟩,⟨Z3633,Z7126,Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R Z5234 u63 63) u127 127),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1659,Z6028,Z1659,Z1659⟩,⟨Z2744,Z6780,Z2744,Z2744⟩,⟨Z3866,Z7270,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7486,(R u65 Z33 65)⟩,⟨Z1070,(R Z5391 u90 90),Z1070,Z1070⟩,⟨(R u57 Z2095 57),Z6296,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3117,Z6894,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z327 71),(R Z4614 u107 107),(R Z7646 u28 28),(R u71 Z327 71)⟩,⟨(R u120 Z1223 120),(R Z5553 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2316 u46 46),Z6466,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3454,Z7051,Z3454,Z3454⟩⟩,⟨⟨Z625,(R Z4836 u76 76),Z625,Z625⟩,⟨Z1497,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1497,Z1497⟩,⟨(R Z2611 u118 118),Z6713,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3707,Z7172,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z856 65),Z5273,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u38 38),Z6080,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2851 u63 63),Z6800,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z3995 u76 76),Z7301,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4368 u63 63) u127 127),(R Z7522 u28 28),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),Z5423,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2166,Z6348,Z2166,Z2166⟩,⟨(R u126 Z3205 126),Z6925,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4702,Z7715,(R u65 Z422 65)⟩,⟨Z1341,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1341,Z1341⟩,⟨(R u48 Z2402 48),Z6526,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3528,(R Z7072 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1580,Z5902,Z1580,Z1580⟩,⟨Z2655,(R Z6738 u28 28),Z2655,Z2655⟩,⟨Z3760,Z7198,Z3760,Z3760⟩⟩,⟨⟨Z917,(R (R Z5309 u63 63) u127 127),Z917,Z917⟩,⟨Z1791,Z6128,Z1791,Z1791⟩,⟨(R u57 Z2944 57),(R Z6819 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4032 u76 76),(R Z7359 u28 28),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4419 u63 63) u127 127),Z7565,Z141⟩,⟨(R Z1128 u118 118),Z5469,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2208,Z6380,Z2208,Z2208⟩,⟨Z3341,Z6953,Z3341,Z3341⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4776 u76 76),(R Z7750 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1378,(R (R Z5678 u100 100) u107 107),Z1378,Z1378⟩,⟨(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),Z6594,(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64)⟩,⟨Z3593,Z7096,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R Z5204 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5986,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2681 20),Z6756,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3823,(R Z7228 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u20 Z971 20),(R Z5334 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1844 u40 40),Z6180,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2960 121),(R Z6842 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4220 u107 107),(R Z7413 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4283 u90 90),Z7455,(R u65 Z21 65)⟩,⟨Z1044,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),Z1044,Z1044⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6254 u28 28),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u121 Z3046 121),Z6879,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z247,Z4572,Z7612,Z247⟩,⟨(R u71 Z1174 71),Z5516,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2260 48),Z6428,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3428,Z7032,Z3428,Z3428⟩⟩,⟨⟨Z555,(R Z4809 u76 76),Z555,Z555⟩,⟨Z1461,(R (R Z5778 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2576,Z6666,Z2576,Z2576⟩,⟨Z3645,(R Z7130 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6040,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2769 u118 118),Z6785,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3875,Z7281,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4316,Z7495,(R u1 Z37 1)⟩,⟨Z1075,(R Z5403 u90 90),Z1075,Z1075⟩,⟨(R u121 Z2126 121),(R Z6310 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3123 u128 128),Z6899,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4627,(R Z7690 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5565 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z6486,Z2334,Z2334⟩,⟨Z3501,Z7057,Z3501,Z3501⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4843 u76 76) u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u126 Z1535 126),Z5828,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,Z6720,Z2620,Z2620⟩,⟨Z3715,Z7179,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z875 20),(R Z5280 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u102 Z1755 102),Z6096,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6806,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7310 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4384,(R Z7527 u28 28),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5430 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2183,Z6356,Z2183,Z2183⟩,⟨Z3319,Z6932,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4708 u63 63) u127 127),(R Z7734 u28 28),(R u65 Z430 65)⟩,⟨Z1359,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1359,Z1359⟩,⟨Z2412,(R Z6536 u28 28),Z2412,Z2412⟩,⟨Z3550,Z7076,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z4889 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z5958,Z1585,Z1585⟩,⟨Z2662,Z6744,Z2662,Z2662⟩,⟨Z3775,Z7204,Z3775,Z3775⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5315 u90 90) u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6136,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2948 57),Z6827,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R (R Z4046 u63 63) u76 76) u127 127),Z7385,(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4434 u107 107),(R Z7578 u28 28),(R u20 Z161 20)⟩,⟨(R u7 Z1137 7),(R Z5476 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2243 48),Z6396,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z514,(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z7757 u28 28),Z514⟩,⟨Z1385,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1385,Z1385⟩,⟨(R u57 Z2518 57),Z6604,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7101,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R Z5210 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1635,Z5996,Z1635,Z1635⟩,⟨Z2694,Z6761,Z2694,Z2694⟩,⟨Z3833,Z7242,Z3833,Z3833⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z5340 u90 90) u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1893 u38 38),(R Z6194 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2964 121),(R Z6847 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4240,Z7420,Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4292 u90 90),Z7470,(R u65 Z25 65)⟩,⟨Z1051,(R Z5378 u90 90),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6268,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6886,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4587 u63 63) u127 127),Z7620,(R u102 Z292 102)⟩,⟨(R u20 Z1187 20),(R (R Z5523 u100 100) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6444,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3437,Z7040,Z3437,Z3437⟩⟩,⟨⟨Z564,(R Z4818 u76 76),Z564,Z564⟩,⟨Z1475,(R (R Z5788 u63 63) u127 127),Z1475,Z1475⟩,⟨Z2585,Z6692,Z2585,Z2585⟩,⟨Z3653,Z7139,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),(R Z5248 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6056,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2790 62),Z6790,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3879,Z7290,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4334 u107 107),(R Z7502 u28 28),(R u1 Z41 1)⟩,⟨Z1080,(R Z5408 u90 90),Z1080,Z1080⟩,⟨Z2151,Z6322,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6909,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4636,(R Z7695 u28 28),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5577,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,Z6500,Z2344,Z2344⟩,⟨Z3512,Z7062,Z3512,Z3512⟩⟩,⟨⟨Z651,(R Z4862 u76 76),Z651,Z651⟩,⟨Z1554,(R (R Z5837 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2635,Z6725,Z2635,Z2635⟩,⟨Z3735,Z7186,Z3735,Z3735⟩⟩,⟨⟨Z897,Z5287,Z897,Z897⟩,⟨(R Z1762 u100 100),Z6108,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6810,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7325,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4392,Z7533,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,Z5439,Z1113,Z1113⟩,⟨Z2188,(R Z6364 u28 28),Z2188,Z2188⟩,⟨Z3325,(R Z6936 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4720 u63 63) u127 127),(R Z7740 u28 28),(R u14 Z452 14)⟩,⟨Z1369,(R (R Z5646 u63 63) u127 127),Z1369,Z1369⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6560 u28 28),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3568,(R Z7085 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1601 u127 127),Z5968,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2666,Z6748,Z2666,Z2666⟩,⟨Z3783,Z7211,Z3783,Z3783⟩⟩,⟨⟨Z956,(R Z5321 u90 90),Z956,Z956⟩,⟨Z1826,Z6148,Z1826,Z1826⟩,⟨(R u121 Z2952 121),Z6832,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4197,Z7399,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4464,Z7586,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),Z5486,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2247 48),Z6408,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3378,Z6976,Z3378,Z3378⟩⟩,⟨⟨Z519,(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z7768 u28 28),Z519⟩,⟨Z1390,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1390,Z1390⟩,⟨(R u121 Z2542 121),Z6622,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩,⟨⟨(R u48 (R u14 Z762 14) 48),Z5220,(R u48 (R u14 Z762 14) 48),(R u48 (R u14 Z762 14) 48)⟩,⟨Z1643,Z6004,Z1643,Z1643⟩,⟨Z2719,Z6766,Z2719,Z2719⟩,⟨Z3854,(R Z7251 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u20 Z986 20),(R Z5346 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1902 102),Z6204,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6856,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4255 u90 90),(R Z7434 u28 28),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4264 u90 90),(R Z7446 u28 28),(R u1 Z14 1)⟩,⟨Z1023,(R (R Z5353 u90 90) u100 100),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6228,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3018,Z6866,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z7593 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2253 48),Z6416,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3386,(R Z6999 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4797 u76 76) u90 90),Z7814,(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5707 u63 63) u100 100) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z6644,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,Z7121,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),Z5227,(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨(R Z1656 u128 128),Z6020,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2732,Z6773,Z2732,Z2732⟩,⟨Z3862,Z7262,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4307 u90 90),Z7478,(R u65 Z30 65)⟩,⟨Z1060,(R (R Z5386 u90 90) u107 107),Z1060,Z1060⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨Z3105,(R Z6891 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z317 7),(R Z4600 u107 107),(R Z7633 u28 28),(R u7 Z317 7)⟩,⟨Z1210,Z5547,Z1210,Z1210⟩,⟨Z2308,Z6460,Z2308,Z2308⟩,⟨Z3447,Z7045,Z3447,Z3447⟩⟩,⟨⟨(R u14 Z606 14),(R Z4832 u76 76),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1487,(R Z5805 u107 107),Z1487,Z1487⟩,⟨Z2602,Z6708,Z2602,Z2602⟩,⟨Z3666,Z7167,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),(R Z5256 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6072,Z1712,Z1712⟩,⟨(R Z2848 u56 56),(R Z6796 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z3984 u76 76),(R Z7297 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4352,Z7516,(R u65 Z63 65)⟩,⟨Z1095,Z5418,Z1095,Z1095⟩,⟨(R Z2162 u46 46),Z6336,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6920,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4648 u63 63) u127 127),Z7710,(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5590 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6512,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3524,Z7069,Z3524,Z3524⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R Z4870 u76 76) u107 107),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R (R Z5862 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2646,Z6733,Z2646,Z2646⟩,⟨Z3754,Z7194,Z3754,Z3754⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5302 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1787,Z6116,Z1787,Z1787⟩,⟨(R u57 Z2941 57),Z6816,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4020 u76 76),(R Z7354 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4408,Z7561,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5452 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2202,Z6374,Z2202,Z2202⟩,⟨Z3335,Z6944,Z3335,Z3335⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4770 u76 76),(R Z7746 u28 28),(R (R Z488 u76 76) u78 78)⟩,⟨Z1375,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1375,Z1375⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6576,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3579,Z7093,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z736 71),(R Z5198 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,⟨(R u20 Z2675 20),Z6753,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3806,Z7221,Z3806,Z3806⟩⟩,⟨⟨(R Z967 u84 84),(R Z5327 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1834,Z6168,Z1834,Z1834⟩,⟨(R u121 Z2957 121),(R Z6839 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4207 u100 100),Z7407,(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4276 u90 90),(R Z7451 u28 28),(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5358 u90 90) u100 100),Z1032,Z1032⟩,⟨(R u102 Z1959 102),Z6244,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z3032 57),Z6872,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4567,Z7599,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5509 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2257,Z6425,Z2257,Z2257⟩,⟨Z3424,Z7025,Z3424,Z3424⟩⟩,⟨⟨Z550,(R Z4803 u76 76),Z7828,Z550⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2567,Z6652,Z2567,Z2567⟩,⟨Z3641,Z7127,Z3641,Z3641⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R Z5235 u100 100),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u1 Z1663 1),Z6030,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2761,Z6782,Z2761,Z2761⟩,⟨Z3868,Z7272,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7490,(R u65 Z34 65)⟩,⟨Z1072,(R Z5392 u90 90),Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z6300,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u128 128),Z6895,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4615 u107 107),(R Z7650 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2318 u46 46),Z6468,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3456,Z7054,Z3456,Z3456⟩⟩,⟨⟨Z637,(R (R (R Z4837 u63 63) u76 76) u127 127),Z637,Z637⟩,⟨Z1498,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1498,Z1498⟩,⟨(R Z2612 u118 118),Z6714,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3708,Z7174,Z3708,Z3708⟩⟩,⟨⟨Z859,Z5275,Z859,Z859⟩,⟨(R u102 Z1743 102),Z6086,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2852 120),Z6802,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R Z3996 u76 76),Z7303,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4372,(R Z7523 u28 28),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),Z5426,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2173,Z6350,Z2173,Z2173⟩,⟨(R u126 Z3206 126),Z6926,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4704,Z7716,(R u65 Z424 65)⟩,⟨Z1352,Z5613,Z1352,Z1352⟩,⟨(R u48 Z2403 48),Z6528,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3533,Z7073,Z3533,Z3533⟩⟩,⟨⟨Z705,(R Z4877 u76 76),Z705,Z705⟩,⟨Z1581,Z5906,Z1581,Z1581⟩,⟨Z2658,Z6739,Z2658,Z2658⟩,⟨Z3762,Z7199,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z918 20),(R (R Z5312 u63 63) u127 127),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z6130 u28 28),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6820,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4036 u76 76),Z7364,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4420 u63 63) u127 127),(R Z7568 u28 28),(R u20 Z157 20)⟩,⟨Z1129,Z5471,Z1129,Z1129⟩,⟨Z2210,Z6390,Z2210,Z2210⟩,⟨Z3351,Z6956,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4778 u76 76),(R Z7751 u28 28),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1379,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),Z1379,Z1379⟩,⟨Z2507,Z6596,Z2507,Z2507⟩,⟨Z3595,(R Z7097 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R Z5206 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5988,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u20 Z2682 20),Z6757,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3824,Z7232,Z3824,Z3824⟩⟩,⟨⟨(R u20 Z973 20),(R Z5335 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z6844 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4224,Z7416,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4284 u90 90),Z7461,(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5373 u90 90) u107 107),Z1046,Z1046⟩,⟨(R u102 Z1968 102),(R Z6256 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z3048 121),Z6881,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z261 14),Z4575,Z7614,(R u14 Z261 14)⟩,⟨(R u71 Z1175 71),Z5517,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2261 48),Z6434,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3430,Z7034,Z3430,Z3430⟩⟩,⟨⟨Z557,(R (R (R Z4812 u63 63) u76 76) u127 127),Z557,Z557⟩,⟨(R Z1469 u30 30),(R (R Z5782 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2581,Z6668,Z2581,Z2581⟩,⟨Z3647,(R Z7131 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z819 1),Z5242,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),Z6044,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2770 u118 118),Z6786,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3876,Z7282,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4324 u100 100),Z7497,(R u1 Z38 1)⟩,⟨Z1076,(R Z5404 u90 90),Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z6312 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,Z6900,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z336 7),Z4630,(R Z7691 u28 28),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5572,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6488,Z2336,Z2336⟩,⟨Z3503,(R Z7058 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4847 u76 76) u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1541 126),Z5830,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2623,(R Z6721 u28 28),Z2623,Z2623⟩,⟨Z3718,Z7180,Z3718,Z3718⟩⟩,⟨⟨(R u20 Z877 20),(R Z5281 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1756 102),Z6100,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6807,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨(R (R Z4004 u76 76) u100 100),Z7313,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4388 u107 107),(R Z7528 u28 28),(R u65 Z71 65)⟩,⟨Z1107,(R Z5431 u100 100),Z1107,Z1107⟩,⟨Z2185,Z6358,Z2185,Z2185⟩,⟨Z3320,Z6933,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),Z4716,(R Z7735 u28 28),(R u65 Z431 65)⟩,⟨Z1360,(R (R Z5631 u63 63) u127 127),Z1360,Z1360⟩,⟨(R Z2427 u63 63),(R Z6544 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,Z7078,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),(R Z4890 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,Z5960,Z1590,Z1590⟩,⟨Z2663,Z6745,Z2663,Z2663⟩,⟨Z3776,(R Z7205 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z926 20),(R Z5317 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1820,Z6138,Z1820,Z1820⟩,⟨(R u121 Z2949 121),(R Z6829 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4191 u90 90),Z7386,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R Z4436 u107 107),Z7581,Z163⟩,⟨(R u7 Z1139 7),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,Z6398,Z2244,Z2244⟩,⟨Z3359,Z6964,Z3359,Z3359⟩⟩,⟨⟨Z515,(R (R Z4784 u76 76) u90 90),(R Z7763 u28 28),Z515⟩,⟨Z1386,(R Z5693 u100 100),Z1386,Z1386⟩,⟨(R u121 Z2535 121),Z6608,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,Z7103,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),Z5212,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,Z5998,Z1637,Z1637⟩,⟨(R u120 Z2697 120),Z6762,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3835,Z7244,Z3835,Z3835⟩⟩,⟨⟨(R u20 Z980 20),(R Z5342 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1894 u38 38),(R Z6196 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2965,Z6849,Z2965,Z2965⟩,⟨Z4248,(R Z7424 u28 28),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4294 u90 90),Z7471,(R u65 Z26 65)⟩,⟨Z1053,(R Z5380 u90 90),Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z6270,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3092 u64 64),Z6887,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4590 u107 107),Z7621,(R (R Z294 u72 72) u78 78)⟩,⟨(R u20 Z1193 20),(R Z5527 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6446,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3439,Z7041,Z3439,Z3439⟩⟩,⟨⟨(R Z569 u28 28),(R Z4821 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1476,(R Z5792 u107 107),Z1476,Z1476⟩,⟨Z2586,Z6694,Z2586,Z2586⟩,⟨Z3656,Z7145,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5249 u100 100) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6060,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6791,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3881,Z7293,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4336 u107 107),Z7506,(R u1 Z42 1)⟩,⟨Z1082,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1082,Z1082⟩,⟨(R Z2157 u46 46),Z6324,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6911,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4643,(R Z7696 u28 28),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,Z6502,Z2345,Z2345⟩,⟨Z3515,Z7064,Z3515,Z3515⟩⟩,⟨⟨(R u14 Z653 14),(R Z4863 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1555,Z5855,Z1555,Z1555⟩,⟨Z2637,Z6727,Z2637,Z2637⟩,⟨Z3737,Z7188,Z3737,Z3737⟩⟩,⟨⟨Z909,Z5288,Z909,Z909⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6811,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R (R Z4015 u76 76) u107 107),Z7326,(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4399,Z7548,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨Z2194,Z6366,Z2194,Z2194⟩,⟨Z3326,Z6938,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4731 u63 63) u127 127),(R Z7741 u28 28),(R u14 Z453 14)⟩,⟨Z1370,(R (R Z5649 u63 63) u127 127),Z1370,Z1370⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R Z6562 u28 28),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3569,Z7086,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1602 u127 127),Z5972,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2668,Z6749,Z2668,Z2668⟩,⟨Z3784,Z7213,Z3784,Z3784⟩⟩,⟨⟨Z958,(R Z5322 u90 90),Z958,Z958⟩,⟨Z1827,Z6154,Z1827,Z1827⟩,⟨(R u121 Z2953 121),Z6833,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4199,(R Z7401 u28 28),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4467 u63 63) u127 127),(R Z7588 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2248 48),(R Z6409 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3380,(R Z6982 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z531,(R (R (R Z4790 u76 76) u90 90) u107 107),Z7785,Z531⟩,⟨Z1391,(R Z5698 u100 100),Z1391,Z1391⟩,⟨(R u121 Z2544 121),Z6624,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,Z7112,Z3614,Z3614⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z5221 u63 63) u127 127),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1644,Z6006,Z1644,Z1644⟩,⟨Z2722,Z6768,Z2722,Z2722⟩,⟨Z3858,(R Z7253 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u20 Z989 20),(R Z5347 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 Z1903 102),Z6208,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6859,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4256 u90 90),Z7437,(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34770 ok34770)
