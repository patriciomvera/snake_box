import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s23652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749693805658152) (lf 57349) (lf 57349)) (node (lf 846771849111306380) (lf 8486484170782192386124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232909905947) (lf 882786900220870668) (lf 52232909905947) (lf 52232909905947)) (lf 3506485)) (node (node (lf 1138699) (lf 136347495776296) (lf 1138699) (lf 1138699)) (node (lf 34638576050203) (lf 1130514566271811592) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 828753601236353050) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 12282175639) (lf 8486403093894271664182) (lf 12282175639) (lf 12282175639)) (node (lf 1026932878649893058) (lf 1130507970409906202) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13651140118577370775602) (lf 1144008872681259052)) (node (node (lf 6644129827) (lf 125351439925306) (lf 6644129827) (lf 6644129827)) (node (lf 121509793849485) (lf 1130514569895690302) (lf 121509793849485) (lf 121509793849485)) (lf 140204511772894) (lf 1117004867103031372))) (node (node (node (lf 1597573) (lf 1026920777309929512) (lf 1597573) (lf 1597573)) (node (lf 1581229) (lf 1008926170412744794) (lf 1581229) (lf 1581229)) (node (lf 15101305051) (lf 738672812193251350) (lf 15101305051) (lf 15101305051)) (lf 3408193)) (node (node (lf 918828891447050372) (lf 8486367059599694495788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96114251522628260181950494) (lf 134702523580428) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16577781959) (lf 101166076264484) (lf 16577781959) (lf 16577781959)) (lf 3375481)) (node (node (lf 12416393353) (lf 8412724203990356328502) (lf 12416393353) (lf 12416393353)) (node (lf 15503777987) (lf 1130512369127571492) (lf 15503777987) (lf 15503777987)) (lf 2040053) (lf 105562176487482)) (node (node (lf 88255274378863047984037892) (lf 8265060184905422045248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731143) (lf 134703462678598) (lf 7449731143) (lf 7449731143)) (lf 3211529) (lf 1117018061242564708))) (node (node (node (lf 4630618117) (lf 981890277923356712) (lf 4630618117) (lf 4630618117)) (node (lf 34638307680295) (lf 9371972933313251541088) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321423) (lf 909818394126663718) (lf 15101321423) (lf 15101321423)) (lf 3244363)) (node (node (lf 1695903) (lf 8412724198492798189612) (lf 1695903) (lf 1695903)) (node (lf 21475369022) (lf 134701181468708) (lf 21475369022) (lf 21475369022)) (node (lf 136354878750920) (lf 101166478983210) (lf 136354878750920) (lf 136354878750920)) (lf 3359103)) (node (node (lf 19059130380) (lf 1008911876090232890) (lf 19059130380) (lf 19059130380)) (node (lf 13490512009) (lf 1130514568285077542) (lf 13490512009) (lf 13490512009)) (lf 16577781943) (lf 7114014731)) (node (node (lf 100617059360931) (lf 1026926275271098432) (lf 100617059360931) (lf 100617059360931)) (node (lf 1728707) (lf 666609719791681544) (lf 1728707) (lf 1728707)) (lf 3277079) (lf 774702702684110872))) (node (node (node (lf 1122439) (lf 1008926169741606952) (lf 1122439) (lf 1122439)) (node (lf 7010591510958326464662) (lf 1130480481410842632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321437) (lf 107762072289348) (lf 15101321437) (lf 15101321437)) (lf 3391835)) (node (node (lf 7748434236364146507923) (lf 1035927976698921014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 1130494776001740822) (lf 13356277955) (lf 13356277955)) (node (lf 7315497005) (lf 909834882237677636) (lf 7315497005) (lf 7315497005)) (lf 9060171816)) (node (node (lf 14966579355) (lf 1035940071326974010) (lf 14966579355) (lf 14966579355)) (node (lf 927853687049044106) (lf 138000118513706) (lf 927853687049044106) (lf 927853687049044106)) (lf 1007725) (lf 1116998270033264704)) (node (node (lf 94569476931722) (lf 9150566955237920948296) (lf 94569476931722) (lf 94569476931722)) (node (lf 135254830104726) (lf 855758701897170952) (lf 135254830104726) (lf 135254830104726)) (lf 3260711) (lf 900803495471939608)))) (node (node (node (node (lf 548869) (lf 918828887084204072) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 1008918473831350348) (lf 7449468971) (lf 7449468971)) (node (lf 12765696389844703002650) (lf 81373256417292) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424567)) (node (node (lf 614411) (lf 7527091331768779194412) (lf 614411) (lf 614411)) (node (lf 11585104751532957843482) (lf 1130525561388253192) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789605) (lf 7453250302382673575962) (lf 15369789605) (lf 15369789605)) (lf 3391851)) (node (node (lf 1253401) (lf 8043699250522946633782) (lf 1253401) (lf 1253401)) (node (lf 1026932878448541828) (lf 137999044706330) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007219) (lf 864791193341919286)) (node (node (lf 12013854883) (lf 1117019159478976570) (lf 12013854883) (lf 12013854883)) (node (lf 120960038027404) (lf 138001460871230) (lf 120960038027404) (lf 120960038027404)) (lf 3195139) (lf 1117012563684425818))) (node (node (node (lf 1204363) (lf 1144014369366392872) (lf 1204363) (lf 1204363)) (node (lf 483379) (lf 1026940568922259546) (lf 483379) (lf 483379)) (node (lf 1826911) (lf 82473304915990) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 253963) (lf 900814490588217388) (lf 253963) (lf 253963)) (node (lf 140200686117039) (lf 1130512367516958732) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805189808295) (lf 90165859713060) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 6107160603) (lf 8486529194683838267446) (lf 6107160603) (lf 6107160603)) (node (lf 44535120453701) (lf 134701180977188) (lf 44535120453701) (lf 44535120453701)) (lf 8121147495) (lf 109960223064122)) (node (node (lf 125355869642914) (lf 8265123235300205346880) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 134703731048522) (lf 14966972615) (lf 14966972615)) (lf 3178765) (lf 1144040757645852683))) (node (node (node (lf 11074084997) (lf 105560230330408) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 1117015860944126048) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862815) (lf 93468421193770) (lf 140202833862815) (lf 140202833862815)) (lf 3211601)) (node (node (lf 5435957261) (lf 1026915280154820652) (lf 5435957261) (lf 5435957261)) (node (lf 1581247) (lf 16443179156) (lf 1581247) (lf 1581247)) (node (lf 61030076801099) (lf 104465953390654) (lf 61030076801099) (lf 61030076801099)) (lf 3539327)) (node (node (lf 2080595991) (lf 1116998268757737530) (lf 2080595991) (lf 2080595991)) (node (lf 50032947060803) (lf 137999850078246) (lf 50032947060803) (lf 50032947060803)) (lf 25233924214) (lf 136348770959418)) (node (node (lf 1035923583015338118) (lf 9150620994035402981440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 186922882973764) (lf 855765302188163080) (lf 186922882973764) (lf 186922882973764)) (lf 3195163) (lf 819738702179123224))) (node (node (node (lf 1122313) (lf 1144034160575987752) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 1130485978969063432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778806307) (lf 111060607172682) (lf 6778806307) (lf 6778806307)) (lf 3277151)) (node (node (lf 83572884127876) (lf 7379562420672666271798) (lf 83572884127876) (lf 83572884127876)) (node (lf 13624729795) (lf 1130507970141470742) (lf 13624729795) (lf 13624729795)) (lf 13503584176538449985582) (lf 109960223064104)) (node (node (lf 15100797081) (lf 1008926169741606970) (lf 15100797081) (lf 15100797081)) (node (lf 1679437) (lf 138001461477438) (lf 1679437) (lf 1679437)) (lf 2007261) (lf 1008916276754251848)) (node (node (lf 59926403964941) (lf 1008916274808094792) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510288969) (lf 891787498379329544) (lf 6510288969) (lf 6510288969)) (lf 3162411) (lf 8412697165899917639704)))) (node (node (node (node (lf 286739) (lf 1035922479140667432) (lf 286739) (lf 286739)) (node (lf 1433771) (lf 9371972922318135263308) (lf 1433771) (lf 1433771)) (node (lf 122610245066955) (lf 828747003226963980) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 1663115) (lf 9150404810258172526636) (lf 1663115) (lf 1663115)) (node (lf 1564735) (lf 137998642544652) (lf 1564735) (lf 1564735)) (node (lf 61029808365607) (lf 101165405241370) (lf 61029808365607) (lf 61029808365607)) (lf 3211631)) (node (node (lf 10268893333) (lf 9150503894947532996662) (lf 10268893333) (lf 10268893333)) (node (lf 12027628456416746422278) (lf 1103473179177041956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2023603) (lf 1008906381149601846)) (node (node (lf 8338730055520019054755) (lf 1144050653250650170) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 134703328395332) (lf 5436465227) (lf 5436465227)) (lf 3293443) (lf 1035951068658057312))) (node (node (node (lf 1597587) (lf 119852807700520) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 9150621008329054142554) (lf 12282388643) (lf 12282388643)) (node (lf 12913153249393756454942) (lf 747687708029403172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162439)) (node (node (lf 81605370723245044590002182) (lf 8412634126500250615852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864796144030826654) (lf 137998105182220) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023753) (lf 891813892429758502) (lf 15504023753) (lf 15504023753)) (lf 3219847)) (node (node (lf 50031738740763) (lf 1035927976967716918) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453641) (lf 137999716040740) (lf 44535120453641) (lf 44535120453641)) (lf 7986798647) (lf 123154362794042)) (node (node (lf 1368103) (lf 9150566950839874437184) (lf 1368103) (lf 1368103)) (node (lf 12396576851988690042896) (lf 138002266177610) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211535) (lf 1144050653854679160))) (node (node (node (lf 13221601413) (lf 1008916274136809512) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957927) (lf 9371981942711529554020) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587343) (lf 12349243472) (lf 17114587343) (lf 17114587343)) (lf 3391829)) (node (node (lf 10134659219) (lf 9371981911925203976236) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 134703328952388) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609002) (lf 108863999836230) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 819738704125280280)) (node (node (lf 6375596055) (lf 1008916274136809530) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 1130507971483648042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136905708437688) (lf 981890281211904064)) (node (node (lf 1333088032240467976) (lf 9372062987713613070400) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 22817734724) (lf 828752500516749320) (lf 22817734724) (lf 22817734724)) (lf 3473693) (lf 1026904284635545624))) (node (node (node (lf 79791760533807327459983364) (lf 1117015860944044072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 136901614297241) (lf 1130496974085505032) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 9933013072) (lf 15369789603) (lf 15369789603)) (lf 3440993)) (node (node (lf 84022336846697872777953286) (lf 8486367065097252634678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 1130525562327777302) (lf 1613893) (lf 1613893)) (lf 974931) (lf 9329000488)) (node (node (lf 15033958558) (lf 1117012562409111610) (lf 15033958558) (lf 15033958558)) (node (lf 59928551710789) (lf 138002266783818) (lf 59928551710789) (lf 59928551710789)) (lf 2089087) (lf 109960491778120)) (node (node (lf 11611234469) (lf 9150611991234194735176) (lf 11611234469) (lf 11611234469)) (node (lf 5973286937) (lf 74774173384712) (lf 5973286937) (lf 5973286937)) (lf 3309867) (lf 8486529178191163850776)))) (node (node (node (node (lf 1106053) (lf 100059450884136) (lf 1106053) (lf 1106053)) (node (lf 12819226795) (lf 1144026463994724428) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029675162) (lf 828755799320117260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244351)) (node (node (lf 81000834017446539126980612) (lf 94565114003500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956079) (lf 1130493675819008012) (lf 69823350956079) (lf 69823350956079)) (node (lf 13208400238163494748198) (lf 747687704002871332) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023)) (node (node (lf 12416393367) (lf 8486484158687564480566) (lf 12416393367) (lf 12416393367)) (node (lf 13490512067) (lf 1103486373316771876) (lf 13490512067) (lf 13490512067)) (lf 1859795) (lf 100064887128118)) (node (node (lf 2751766533) (lf 8486403099391829803072) (lf 2751766533) (lf 2751766533)) (node (lf 5302214727) (lf 138001863524420) (lf 5302214727) (lf 5302214727)) (lf 3514795) (lf 1117015862219309152))) (node (node (node (lf 872488965) (lf 7114014760) (lf 872488965) (lf 872488965)) (node (lf 2523186) (lf 9372063002007264231514) (lf 2523186) (lf 2523186)) (node (lf 12913288357382577569822) (lf 90169886310436) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3293511)) (node (node (lf 1302663) (lf 8412697176895033917484) (lf 1302663) (lf 1302663)) (node (lf 9371810785588483047582) (lf 137998105427980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2040037) (lf 999900283486847014) (lf 2040037) (lf 2040037)) (lf 3441021)) (node (node (lf 119857371897994) (lf 9372062982216054931510) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933166948361) (lf 138001058676774) (lf 48933166948361) (lf 48933166948361)) (lf 17114783975) (lf 126452897726522)) (node (node (lf 88858040197222780681601030) (lf 1008911876761583680) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 745555) (lf 16845226064) (lf 745555) (lf 745555)) (lf 3326223) (lf 1008889885857480728))) (node (node (node (lf 73735) (lf 1144024264971190312) (lf 73735) (lf 73735)) (node (lf 101717107859607) (lf 1117019159479009382) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018385) (lf 891817189756682302) (lf 53332690018385) (lf 53332690018385)) (lf 3539285)) (node (node (lf 10403111059) (lf 900819985864540214) (lf 10403111059) (lf 10403111059)) (node (lf 5570617411) (lf 16442884176) (lf 5570617411) (lf 5570617411)) (node (lf 7315742797) (lf 12348751952) (lf 7315742797) (lf 7315742797)) (lf 1035911486239457304)) (node (node (lf 1564831) (lf 1117002666804314170) (lf 1564831) (lf 1564831)) (node (lf 113813212455107) (lf 1103492970789290026) (lf 113813212455107) (lf 113813212455107)) (lf 1007707) (lf 1035933476472012864)) (node (node (lf 90068884478223274941366282) (lf 9371864833728054919240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577716375) (lf 855785093397463048) (lf 16577716375) (lf 16577716375)) (lf 3309861) (lf 8043645190834743672856))) (node (node (node (lf 900803497552822404) (lf 1117018059967332392) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 136351858475160) (lf 1103489669972656136) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876069) (lf 828752501456273430) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 10256632915856606773254) (lf 7527172402059630149686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6778626117) (lf 1103475377529241626) (lf 6778626117) (lf 6778626117)) (lf 1007667) (lf 94567328596012)) (node (node (lf 2617548835) (lf 123152416636986) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162573) (lf 138003608961118) (lf 59928820162573) (lf 59928820162573)) (lf 14093884496544902529118) (lf 981896878281670732)) (node (node (lf 12684992677) (lf 1117002666804592712) (lf 12684992677) (lf 12684992677)) (node (lf 66526963769369) (lf 747678911399510028) (lf 66526963769369) (lf 66526963769369)) (lf 3375413) (lf 9371981900930087698456))))) (node (node (node (node (node (lf 90117) (lf 94561892663336) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 981896876067078220) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 891794099475628044) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 106507) (lf 139646433312808) (lf 106507) (lf 106507)) (node (lf 32439015923739) (lf 134699301863432) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134568224772871192612) (lf 828755800259641370) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359079)) (node (node (lf 12282159251) (lf 900819988146356278) (lf 12282159251) (lf 12282159251)) (node (lf 918844288368394372) (lf 1130511268944838682) (lf 918844288368394372) (lf 918844288368394372)) (lf 2023669) (lf 100059450884103)) (node (node (lf 11208532131) (lf 1117018059967332410) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 138001460625470) (lf 121509793800333) (lf 121509793800333)) (lf 140204511772862) (lf 1008926172627337306))) (node (node (node (lf 1204359) (lf 1035927976698888232) (lf 1204359) (lf 1204359)) (node (lf 12886327468) (lf 9150593986731289870426) (lf 12886327468) (lf 12886327468)) (node (lf 14832853197) (lf 747680011448008726) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 112161729912970) (lf 7527172396562072010796) (lf 112161729912970) (lf 112161729912970)) (node (lf 106115691372719) (lf 1130507969470382092) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577781927) (lf 101166076330020) (lf 16577781927) (lf 16577781927)) (lf 3408249)) (node (node (lf 828746454143238280) (lf 8486511180285328752694) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15503843527) (lf 1103492970386636836) (lf 15503843527) (lf 15503843527)) (lf 2007269) (lf 105557411708939)) (node (node (lf 125905692565667) (lf 8412634137495366893632) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 138001997561926) (lf 7449862223) (lf 7449862223)) (lf 3227913) (lf 1144039658134208523))) (node (node (node (lf 4630814725) (lf 1008911876090232872) (lf 4630814725) (lf 4630814725)) (node (lf 34638307581975) (lf 1035951066711900256) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603743) (lf 91269397872678) (lf 17114603743) (lf 17114603743)) (lf 3293515)) (node (node (lf 1695919) (lf 1008900881645305900) (lf 1695919) (lf 1695919)) (node (lf 2621505) (lf 134701315686438) (lf 2621505) (lf 2621505)) (node (lf 61030211084363) (lf 882809992917844030) (lf 61030211084363) (lf 61030211084363)) (lf 3383707)) (node (node (lf 19059130380) (lf 1026926274868150330) (lf 19059130380) (lf 19059130380)) (node (lf 13490495625) (lf 134701315129382) (lf 13490495625) (lf 13490495625)) (lf 2023607) (lf 9329000506)) (node (node (lf 127005875298467) (lf 9150611986836148224064) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728659) (lf 738671711876317192) (lf 1728659) (lf 1728659)) (lf 3293463) (lf 7379472332187444281368))) (node (node (node (lf 1237127) (lf 1026940568519524392) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651925158) (lf 134700107628552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101313244) (lf 107762072354884) (lf 15101313244) (lf 15101313244)) (lf 3440987)) (node (node (lf 83572884127876) (lf 100062672142390) (lf 83572884127876) (lf 83572884127876)) (node (lf 13624713411) (lf 1130496975025029142) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 107758045757508) (lf 69826438324327) (lf 69826438324327)) (lf 9328607272)) (node (node (lf 12819095703) (lf 112157300195386) (lf 12819095703) (lf 12819095703)) (node (lf 981897982156300426) (lf 1130525563669954602) (lf 981897982156300426) (lf 981897982156300426)) (lf 25502367852) (lf 1144019867797536832)) (node (node (lf 95668988559498) (lf 9371927884122838220872) (lf 95668988559498) (lf 95668988559498)) (node (lf 135254024700054) (lf 7305793433487435923464) (lf 135254024700054) (lf 135254024700054)) (lf 3309863) (lf 9150485864056349065240)))) (node (node (node (node (lf 155659) (lf 981879282806915112) (lf 155659) (lf 155659)) (node (lf 4228243495) (lf 9371954907919625748556) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844702937114) (lf 999880490532716556) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3522871)) (node (node (lf 1155211) (lf 8043600165833586163756) (lf 1155211) (lf 1155211)) (node (lf 11585104749883086422042) (lf 134699302109192) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369543845) (lf 765696604417376282) (lf 15369543845) (lf 15369543845)) (lf 3441003)) (node (node (lf 48929945346057) (lf 8412634131997808754742) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026932878649892996) (lf 137999044771866) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2056439) (lf 900819990092513334)) (node (node (lf 15235080355) (lf 1144040757645852730) (lf 15235080355) (lf 15235080355)) (node (lf 990904631520952460) (lf 1103490773510832196) (lf 990904631520952460) (lf 990904631520952460)) (lf 3227907) (lf 1144034161180262490))) (node (node (node (lf 1335435) (lf 105557411708968) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 9150612001129799385178) (lf 417827) (lf 417827)) (node (lf 53332690034767) (lf 101165405732890) (lf 53332690034767) (lf 53332690034767)) (lf 3359043)) (node (node (lf 385035) (lf 9150485875051465343020) (lf 385035) (lf 385035)) (node (lf 140200686117023) (lf 1103492968776024076) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108012517094375590) (lf 828755801064947750) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506553)) (node (node (lf 6107127827) (lf 1026920777712959542) (lf 6107127827) (lf 6107127827)) (node (lf 48933166964805) (lf 1103503965503078436) (lf 48933166964805) (lf 48933166964805)) (lf 8121147447) (lf 112159514787898)) (node (node (lf 1026915284114751620) (lf 8412697187890150195264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 122059683872966) (lf 138002265931850) (lf 122059683872966) (lf 122059683872966)) (lf 3195149) (lf 136348770959466))) (node (node (node (lf 13221568645) (lf 1116998268757737512) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 1144037459111002208) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070927) (lf 104465953882174) (lf 14967070927) (lf 14967070927)) (lf 3244369)) (node (node (lf 5435957257) (lf 9150611975841031946284) (lf 5435957257) (lf 5435957257)) (node (lf 12953559225) (lf 12349243515) (lf 12953559225) (lf 12953559225)) (node (lf 61030076801067) (lf 104465953570878) (lf 61030076801067) (lf 61030076801067)) (lf 9328607239)) (node (node (lf 4228112411) (lf 1144019866924613690) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1130525563401519142) (lf 58829979623499) (lf 58829979623499)) (lf 206716307161176) (lf 139646432919563)) (node (node (lf 1035927981061849222) (lf 9371981922920320254016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 22817734738) (lf 891794099207192584) (lf 22817734738) (lf 22817734738)) (lf 3375389) (lf 864774695634288664))) (node (node (node (lf 40134926016521) (lf 1026943867054456872) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653868811560468630) (lf 1130488177992351752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 111060607238218) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 10000416900) (lf 7527136373262611120182) (lf 10000416900) (lf 10000416900)) (node (lf 14161633475) (lf 1130512368188047382) (lf 14161633475) (lf 14161633475)) (lf 13503584176538181550126) (lf 123154362794024)) (node (node (lf 15101075609) (lf 1026940568519524410) (lf 15101075609) (lf 15101075609)) (node (lf 44535388921925) (lf 134703329247300) (lf 44535388921925) (lf 44535388921925)) (lf 2007229) (lf 1026930675263766600)) (node (node (lf 59926403915789) (lf 9150593976835685220424) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967257) (lf 891787498916200456) (lf 8120967257) (lf 8120967257)) (lf 3195179) (lf 9150566928849641881624)))) (node (node (node (node (lf 548883) (lf 94565113888808) (lf 548883) (lf 548883)) (node (lf 1433767) (lf 9150621000632472748108) (lf 1433767) (lf 1433767)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (lf 3473723)) (node (node (lf 1155085) (lf 918828887084318764) (lf 1155085) (lf 1155085)) (node (lf 35738356244535) (lf 1130485979237498892) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 855768597501820954) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 84122774184073) (lf 9371864823832450269238) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217785703672605851654) (lf 1103475378200330276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056419) (lf 1008906381418037302)) (node (node (lf 1351717) (lf 8043681241621995257920) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 134703328460868) (lf 5436465223) (lf 5436465223)) (lf 3318163) (lf 123152416636939))) (node (node (node (lf 1597603) (lf 123151745237032) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 9371981937213971415130) (lf 12282388627) (lf 12282388627)) (node (lf 12913288357932669026334) (lf 101166076821540) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3211591)) (node (node (lf 1302667) (lf 918828889097732140) (lf 1302667) (lf 1302667)) (node (lf 1144019871287656622) (lf 1103503963892465676) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 2040039) (lf 909828290939273254) (lf 2040039) (lf 2040039)) (lf 3375485)) (node (node (lf 85232590957989897410068490) (lf 9371981917422762115126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964745) (lf 1130496976098770982) (lf 48933166964745) (lf 48933166964745)) (lf 17114800375) (lf 123154631229498)) (node (node (lf 30239724216359) (lf 9371927879724791709760) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396644407632502292496) (lf 16442392656) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3244303) (lf 1144050654123114616))) (node (node (node (lf 11074183301) (lf 1026930672914726952) (lf 11074183301) (lf 11074183301)) (node (lf 101717107957911) (lf 1117018059967381604) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587295) (lf 12349243480) (lf 17114587295) (lf 17114587295)) (lf 3424597)) (node (node (lf 10403094675) (lf 1116987273641803820) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 138001998053446) (lf 4765294659) (lf 4765294659)) (node (lf 109412288167125515646877738) (lf 108863999901766) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 83566776221707)) (node (node (lf 6375858207) (lf 1026930672914726970) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 1103489672254357546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056315) (lf 1008911876090232843)) (node (node (lf 1400875) (lf 8486421118188385828936) (lf 1400875) (lf 1400875)) (node (lf 14967005383) (lf 738665111585325064) (lf 14967005383) (lf 14967005383)) (lf 3490077) (lf 1035911484024504344))) (node (node (node (lf 79791760605864921497911300) (lf 1144037459110920232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136902151184537) (lf 134702523547656) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504007363) (lf 122055723565144) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 10256524826167014998022) (lf 864791191127326774) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5167980613) (lf 137998776516630) (lf 5167980613) (lf 5167980613)) (lf 974899) (lf 136348502523944)) (node (node (lf 123158188507288) (lf 1144034160575987770) (lf 123158188507288) (lf 123158188507288)) (node (lf 42336231399437) (lf 16443179088) (lf 42336231399437) (lf 42336231399437)) (lf 69826975227999) (lf 1117002667811340360)) (node (node (lf 12684992683) (lf 9371972920119112007752) (lf 12684992683) (lf 12684992683)) (node (lf 8120901657) (lf 675621317361451020) (lf 8120901657) (lf 8120901657)) (lf 3326251) (lf 1026904285038542872)))) (node (node (node (node (lf 1138821) (lf 864791188308672552) (lf 1138821) (lf 1138821)) (node (lf 12819226791) (lf 9372062994310682837068) (lf 12819226791) (lf 12819226791)) (node (lf 9224371956933029609626) (lf 882806691430170636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277119)) (node (node (lf 112711552835717) (lf 1116987273641410604) (lf 112711552835717) (lf 112711552835717)) (node (lf 69823350956063) (lf 1103473177566429196) (lf 69823350956063) (lf 69823350956063)) (node (lf 13208400242012120989734) (lf 855785095276511268) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359091)) (node (node (lf 101715094462601) (lf 981884781439172662) (lf 101715094462601) (lf 101715094462601)) (node (lf 13893181639) (lf 1130507971080994852) (lf 13893181639) (lf 13893181639)) (lf 1859763) (lf 1116992772206690358)) (node (node (lf 6778331173) (lf 900825485704495168) (lf 6778331173) (lf 6778331173)) (node (lf 6375989323) (lf 1130514570432561222) (lf 6375989323) (lf 6375989323)) (lf 3547567) (lf 1144037459983581280))) (node (node (node (lf 2483101701) (lf 136347495383080) (lf 2483101701) (lf 2483101701)) (node (lf 20669939748) (lf 8486529217773582450784) (lf 20669939748) (lf 20669939748)) (node (lf 15101321435) (lf 90169886490660) (lf 15101321435) (lf 15101321435)) (lf 3342663)) (node (node (lf 1433735) (lf 8486484153190006341676) (lf 1433735) (lf 1433735)) (node (lf 1144019320927797406) (lf 134700241944598) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876169) (lf 101166210727974) (lf 1876169) (lf 1876169)) (lf 3473789)) (node (node (lf 119857170497674) (lf 900825483422728250) (lf 119857170497674) (lf 119857170497674)) (node (lf 48933703852041) (lf 1130507971215212582) (lf 48933703852041) (lf 48933703852041)) (lf 2089207) (lf 126450682773515)) (node (node (lf 88859811084653856798556166) (lf 9150593972437638709312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 138003608223832) (lf 680003) (lf 680003)) (lf 3162391) (lf 1026904284635398168))) (node (node (node (lf 188423) (lf 1026932871938015272) (lf 188423) (lf 188423)) (node (lf 135802102669479) (lf 1144040757645885542) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818520) (lf 104463537406014) (lf 193520556818520) (lf 193520556818520)) (lf 3277145)) (node (node (lf 12013723795) (lf 918834384642457654) (lf 12013723795) (lf 12013723795)) (node (lf 5570650179) (lf 16442884184) (lf 5570650179) (lf 5570650179)) (node (lf 7315742765) (lf 12348932184) (lf 7315742765) (lf 7315742765)) (lf 1116976279532273688)) (node (node (lf 1826975) (lf 1144024264971190330) (lf 1826975) (lf 1826975)) (node (lf 120410416455883) (lf 1130514568553513002) (lf 120410416455883) (lf 120410416455883)) (lf 1007675) (lf 1035933476740448320)) (node (node (lf 90068884532267570048622602) (lf 8265123239698251857992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16577519767) (lf 891813890416492552) (lf 16577519767) (lf 16577519767)) (lf 3162407) (lf 8412580072309605793816))) (node (node (node (lf 109960357789828) (lf 1144039658134208552) (lf 109960357789828) (lf 109960357789828)) (node (lf 1116998273120780440) (lf 1130511267736879112) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 59930162274341) (lf 828753600967917590) (lf 59930162274341) (lf 59930162274341)) (lf 3424613)) (node (node (lf 100615582834835) (lf 8043681236124437119030) (lf 100615582834835) (lf 100615582834835)) (node (lf 97926681079912863791333380) (lf 1130496975293464602) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 811091) (lf 1008900883859898412)) (node (node (lf 2885984291) (lf 1117015860944044090) (lf 2885984291) (lf 2885984291)) (node (lf 59928551661581) (lf 16845832302) (lf 59928551661581) (lf 59928551661581)) (lf 14093884496544902529086) (lf 1008918476045942860)) (node (node (lf 11611185293) (lf 1144024264971468872) (lf 11611185293) (lf 11611185293)) (node (lf 66526426767385) (lf 765693309909024780) (lf 66526426767385) (lf 66526426767385)) (lf 3391797) (lf 1116976278525526040))))) (node (node (node (node (node (lf 155653) (lf 864785690750451752) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 9371927886321861476428) (lf 3154468903) (lf 3154468903)) (node (lf 50033349713947) (lf 909808497985142796) (lf 50033349713947) (lf 50033349713947)) (lf 3359031)) (node (node (lf 221195) (lf 1144050653250650152) (lf 221195) (lf 221195)) (node (lf 11585104751532957909034) (lf 137997836746760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1603340847750348836) (lf 7231889373497756303386) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3408231)) (node (node (lf 12282224791) (lf 9150485880549023481910) (lf 12282224791) (lf 12282224791)) (node (lf 8412634141899923931268) (lf 1130512368456482842) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007267) (lf 100059450884107)) (node (node (lf 11476967587) (lf 1144039658134208570) (lf 11476967587) (lf 11476967587)) (node (lf 120960038027460) (lf 138001460691006) (lf 120960038027460) (lf 120960038027460)) (lf 1148555360443547838) (lf 119856096428122))) (node (node (node (lf 1335431) (lf 100062672109608) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 9371954915616207143002) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 101165137297430) (lf 15101305037) (lf 15101305037)) (lf 3506497)) (node (node (lf 139275) (lf 8265042159511796252716) (lf 139275) (lf 139275)) (node (lf 106115691372703) (lf 1103489670241091596) (lf 106115691372703) (lf 106115691372703)) (node (lf 15503777959) (lf 101166076510244) (lf 15503777959) (lf 15503777959)) (lf 3424633)) (node (node (lf 1269787) (lf 1008906379203444790) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 1130514568150859812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023543) (lf 105562444922938)) (node (node (lf 125905692565637) (lf 918839884214009920) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 1130525565549002822) (lf 13893198023) (lf 13893198023)) (lf 3260681) (lf 1117019160485757030))) (node (node (node (lf 9463472261) (lf 1026926274868150312) (lf 9463472261) (lf 9463472261)) (node (lf 65425170161703) (lf 9150621011627589025888) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321375) (lf 91269397938214) (lf 15101321375) (lf 15101321375)) (lf 3342667)) (node (node (lf 927837191354269830) (lf 9150593961442522431532) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12953575609) (lf 134701584121898) (lf 12953575609) (lf 12953575609)) (node (lf 61030211084331) (lf 909831590682116158) (lf 61030211084331) (lf 61030211084331)) (lf 3408255)) (node (node (lf 2326540) (lf 1035933474257109050) (lf 2326540) (lf 2326540)) (node (lf 110514207752328) (lf 137999850012710) (lf 110514207752328) (lf 110514207752328)) (lf 2039929) (lf 136348502523962)) (node (node (lf 127005875364007) (lf 9371972915721065496640) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569923) (lf 747678911131074568) (lf 14698569923) (lf 14698569923)) (lf 3326231) (lf 8412490000317058220056))) (node (node (node (lf 1368199) (lf 119853881704488) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651925142) (lf 137998642511880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 108861583917126) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 83572884127876) (lf 1116992771199549494) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161584323) (lf 134702523662358) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324303) (lf 108857557385286) (lf 69826438324303) (lf 69826438324303)) (lf 105562176487464)) (node (node (lf 14966841503) (lf 1117004865827602490) (lf 14966841503) (lf 14966841503)) (node (lf 981896882577490058) (lf 138000118693930) (lf 981896882577490058) (lf 981896882577490058)) (lf 2056413) (lf 918844284206678088)) (node (node (lf 1417261) (lf 8412724213885960978504) (lf 1417261) (lf 1417261)) (node (lf 135254830006422) (lf 882780299124572168) (lf 135254830006422) (lf 135254830006422)) (lf 3326247) (lf 9371846792941266337816)))) (node (node (node (node (lf 286731) (lf 1008900880973791272) (lf 286731) (lf 286731)) (node (lf 7449468967) (lf 1026932872340865100) (lf 7449468967) (lf 7449468967)) (node (lf 12765696388194831515674) (lf 81373256597516) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3359035)) (node (node (lf 1269899) (lf 8412535047308448284716) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 137997836992520) (lf 12953559213) (lf 12953559213)) (node (lf 1099004218327990436) (lf 909828290133966874) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457387)) (node (node (lf 153937533673494) (lf 8486421108292781178934) (lf 153937533673494) (lf 153937533673494)) (node (lf 1630279) (lf 1130525562596212762) (lf 1630279) (lf 1630279)) (lf 2023651) (lf 918834388870463542)) (node (node (lf 12013887651) (lf 136347495776314) (lf 12013887651) (lf 12013887651)) (node (lf 120960037978252) (lf 1130512371275055172) (lf 120960037978252) (lf 120960037978252)) (lf 3252619) (lf 1144034161448697946))) (node (node (node (lf 1597579) (lf 109955995090984) (lf 1597579) (lf 1597579)) (node (lf 417811) (lf 9371972930014716657754) (lf 417811) (lf 417811)) (node (lf 69825498701915) (lf 855768601528352794) (lf 69825498701915) (lf 69825498701915)) (lf 3178821)) (node (node (lf 647179) (lf 8043699245025388494892) (lf 647179) (lf 647179)) (node (lf 140200551833775) (lf 1130514566540247052) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892581) (lf 855785095410728998) (lf 1892581) (lf 1892581)) (lf 3539321)) (node (node (lf 6107389979) (lf 9150611981338590085174) (lf 6107389979) (lf 6107389979)) (node (lf 40136939708425) (lf 1130525563267301412) (lf 40136939708425) (lf 40136939708425)) (lf 8523800679) (lf 119852807700491)) (node (node (lf 125355399856260) (lf 8486484164185122619456) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395977) (lf 138002265997386) (lf 53331750395977) (lf 53331750395977)) (lf 3244301) (lf 139646433312779))) (node (node (node (lf 10000375941) (lf 1144019866924613672) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 9372063005305799114848) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114587355) (lf 107764488765508) (lf 17114587355) (lf 17114587355)) (lf 3342673)) (node (node (lf 1204243) (lf 9371972904725949218860) (lf 1204243) (lf 1204243)) (node (lf 1581245) (lf 134702926299198) (lf 1581245) (lf 1581245)) (node (lf 61030076604459) (lf 909834889216999492) (lf 61030076604459) (lf 61030076604459)) (lf 83571943735320)) (node (node (lf 6375596059) (lf 918844280247222330) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 137999850258470) (lf 58829979639883) (lf 58829979639883)) (lf 25233924184) (lf 139647305891898)) (node (node (lf 1035927981531652230) (lf 1116998268758081600) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 186922882973764) (lf 81372987916296) (lf 186922882973764) (lf 186922882973764)) (lf 3391773) (lf 900803493190123544))) (node (node (node (lf 40134926082057) (lf 1035951066443415592) (lf 40134926082057) (lf 40134926082057)) (node (lf 106115288719513) (lf 1130493675550572552) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504023779) (lf 9932832848) (lf 15504023779) (lf 15504023779)) (lf 3342687)) (node (node (lf 10201768068) (lf 8043645207327418089526) (lf 10201768068) (lf 10201768068)) (node (lf 15235375299) (lf 1130514567211335702) (lf 15235375299) (lf 15235375299)) (lf 1007735) (lf 125353386082344)) (node (node (lf 12886196376) (lf 1035947767908483130) (lf 12886196376) (lf 12886196376)) (node (lf 59928820162635) (lf 138001998348358) (lf 59928820162635) (lf 59928820162635)) (lf 1810621) (lf 1035937874518523976)) (node (node (lf 1351139264859291684) (lf 9371954905720602493000) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 6510288921) (lf 74772696924168) (lf 6510288921) (lf 6510288921)) (lf 3244331) (lf 9371927857734559154200)))) (node (node (node (node (lf 548899) (lf 1116987273641295912) (lf 548899) (lf 548899)) (node (lf 1564847) (lf 9371981929517390020684) (lf 1564847) (lf 1564847)) (node (lf 122610245001371) (lf 828752500785184780) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 24740152582149) (lf 981879282807029804) (lf 24740152582149) (lf 24740152582149)) (node (lf 69823350956091) (lf 1130488178260787212) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219142) (lf 828753601907441700) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935)) (node (node (lf 101715094462613) (lf 8265123229802647207990) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027736546106405347334) (lf 134702523777060) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2056403) (lf 1026920779659116598)) (node (node (lf 3020234789) (lf 8265042170506912530496) (lf 3020234789) (lf 3020234789)) (node (lf 6376005711) (lf 138001863344196) (lf 6376005711) (lf 6376005711)) (lf 3350935) (lf 123154631311456))) (node (node (node (lf 7158066364012550996100) (lf 125351036928040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100067571941522) (lf 1117012562409242714) (lf 100067571941522) (lf 100067571941522)) (node (lf 105785658228184424664121374) (lf 891802896105521188) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227975)) (node (node (lf 1433739) (lf 9150503889449974857772) (lf 1433739) (lf 1433739)) (node (lf 1144019871287656606) (lf 1130525561656688652) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892553) (lf 101166210482214) (lf 1892553) (lf 1892553)) (lf 3391869)) (node (node (lf 86871821664394) (lf 1116992771199942710) (lf 86871821664394) (lf 86871821664394)) (node (lf 48933703852101) (lf 134702523793446) (lf 48933703852101) (lf 48933703852101)) (lf 2040055) (lf 125351036928011)) (node (node (lf 56628540153895) (lf 8412724209487914467392) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502259728) (lf 138003608223824) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260687) (lf 774702701744554008))) (node (node (node (lf 13221666949) (lf 109958276907048) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091751) (lf 1144039658134257764) (lf 105015777091751) (lf 105015777091751)) (node (lf 9371954918371161129118) (lf 122058139926622) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473749)) (node (node (lf 12013707411) (lf 9372062976718496792620) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 134703731605578) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176132714901618730) (lf 111063023091786) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 900803497418096664)) (node (node (lf 1302683) (lf 1035937872303685690) (lf 1302683) (lf 1302683)) (node (lf 99740291233317385855918090) (lf 1130511270018580522) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1040507) (lf 1026926277217255488)) (node (node (lf 58827831877675) (lf 918844282260521032) (lf 58827831877675) (lf 58827831877675)) (node (lf 16577716423) (lf 828753600028393480) (lf 16577716423) (lf 16577716423)) (lf 3522845) (lf 83569997725720))) (node (node (node (lf 110511187370117) (lf 1035953265466703912) (lf 110511187370117) (lf 110511187370117)) (node (lf 105565532897432) (lf 138001058430984) (lf 105565532897432) (lf 105565532897432)) (node (lf 15504007331) (lf 9933013080) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 9150449851752004452406) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55530505183301) (lf 1130493676758532122) (lf 55530505183301) (lf 55530505183301)) (lf 1007715) (lf 136348770959400)) (node (node (lf 15033958552) (lf 1026943867054456890) (lf 15033958552) (lf 15033958552)) (node (lf 59928551710733) (lf 16845832272) (lf 59928551710733) (lf 59928551710733)) (lf 69826975227967) (lf 1117002668079775816)) (node (node (lf 11611234445) (lf 9150620998433449492552) (lf 11611234445) (lf 11611234445)) (node (lf 66526963769417) (lf 693635715870965772) (lf 66526963769417) (lf 66526963769417)) (lf 3440941) (lf 9150611964845915668504)))) (node (node (node (node (lf 1204357) (lf 981884780365135912) (lf 1204357) (lf 1204357)) (node (lf 1433773) (lf 8412724223781565628506) (lf 1433773) (lf 1433773)) (node (lf 9224362949183415074970) (lf 909828289194442764) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3350935)) (node (node (lf 94567463469188) (lf 8043645201829859950636) (lf 94567463469188) (lf 94567463469188)) (node (lf 69823216705591) (lf 1130494775330652172) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007367) (lf 882806693040783396) (lf 15504007367) (lf 15504007367)) (lf 3391859)) (node (node (lf 10268876937) (lf 9150566945342316298294) (lf 10268876937) (lf 10268876937)) (node (lf 127007486189767) (lf 1103489671851704356) (lf 127007486189767) (lf 127007486189767)) (lf 1728691) (lf 1116992772475125814)) (node (node (lf 6778363941) (lf 9150485886046581620800) (lf 6778363941) (lf 6778363941)) (node (lf 7449731147) (lf 134703462613062) (lf 7449731147) (lf 7449731147)) (lf 3383707) (lf 1035953267681312868))) (node (node (node (lf 4630585349) (lf 139646432919592) (lf 4630585349) (lf 4630585349)) (node (lf 2523172) (lf 1026943867457142880) (lf 2523172) (lf 2523172)) (node (lf 123710025195727) (lf 101166211039270) (lf 123710025195727) (lf 123710025195727)) (lf 3162443)) (node (node (lf 1695879) (lf 981879283881033772) (lf 1695879) (lf 1695879)) (node (lf 1581121) (lf 134700510380058) (lf 1581121) (lf 1581121)) (node (lf 16711983305) (lf 891803991590617126) (lf 16711983305) (lf 16711983305)) (lf 3506557)) (node (node (lf 981871590588432522) (lf 918839882200645690) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13490512069) (lf 1103489671985922086) (lf 13490512069) (lf 13490512069)) (lf 17114783927) (lf 126453166161978)) (node (node (lf 88859811120685952419553286) (lf 9371954901322555981888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 679955) (lf 16845226072) (lf 679955) (lf 679955)) (lf 3211543) (lf 83569997578264))) (node (node (node (lf 319495) (lf 1117004865827602472) (lf 319495) (lf 319495)) (node (lf 100617327796375) (lf 9372063008604333998182) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556818512) (lf 104463537471550) (lf 193520556818512) (lf 193520556818512)) (lf 3342681)) (node (node (lf 12013756563) (lf 981884780365168694) (lf 12013756563) (lf 12013756563)) (node (lf 6644392003) (lf 16845537390) (lf 6644392003) (lf 6644392003)) (node (lf 7315693645) (lf 891820483728162884) (lf 7315693645) (lf 7315693645)) (lf 1143997877296545816)) (node (node (lf 10671579287) (lf 1008918473160097850) (lf 10671579287) (lf 10671579287)) (node (lf 120410282221763) (lf 134701583564842) (lf 120410282221763) (lf 120410282221763)) (lf 2089211) (lf 105560230330379)) (node (node (lf 90068884532267569981440010) (lf 8412697192288196706376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135254830104774) (lf 101164197216264) (lf 135254830104774) (lf 135254830104774)) (lf 3211559) (lf 9150449835259330035736))) (node (node (node (lf 900803497552822404) (lf 1117019159478976552) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 136352328261784) (lf 1103490769484300296) (lf 136352328261784) (lf 136352328261784)) (node (lf 1603340847750594628) (lf 828752501724708890) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3457381)) (node (node (lf 10268893331) (lf 8265042165009354391606) (lf 10268893331) (lf 10268893331)) (node (lf 125907840311491) (lf 134702523695130) (lf 125907840311491) (lf 125907840311491)) (lf 811059) (lf 1026915282100977708)) (node (node (lf 2886000675) (lf 1144037459110920250) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849541) (lf 1130511271360757822) (lf 121509793849541) (lf 121509793849541)) (lf 14093884496544902398014) (lf 1026932874555457612)) (node (node (lf 12684992653) (lf 9372062992111659581512) (lf 12684992653) (lf 12684992653)) (node (lf 12691900407449987383320) (lf 101165003014156) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3424565) (lf 1143997876692402200))))) (node (node (node (node (node (lf 286725) (lf 900814488306286632) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 8412724216084984234060) (lf 4228243499) (lf 4228243499)) (node (lf 12765696389844703002698) (lf 81373256351756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3408183)) (node (node (lf 352267) (lf 7379517379178834346028) (lf 352267) (lf 352267)) (node (lf 11585104751532957909018) (lf 134699301928968) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789637) (lf 7305676349792728727578) (lf 15369789637) (lf 15369789637)) (lf 3457383)) (node (node (lf 6715326495144419672198) (lf 9371846809433940754486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1026930679425286276) (lf 1130514567479771162) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007251) (lf 100064886734902)) (node (node (lf 11476983971) (lf 126450951569466) (lf 11476983971) (lf 11476983971)) (node (lf 112713499443340) (lf 1130525565012131902) (lf 112713499443340) (lf 112713499443340)) (lf 3187075) (lf 1117012563415990362))) (node (node (node (lf 1597575) (lf 1116992771199516712) (lf 1597575) (lf 1597575)) (node (lf 450611) (lf 8486529214475047567450) (lf 450611) (lf 450611)) (node (lf 123160135155916) (lf 855766402505097238) (lf 123160135155916) (lf 123160135155916)) (lf 3522881)) (node (node (lf 647185) (lf 8412616112101741101100) (lf 647185) (lf 647185)) (node (lf 140200686117047) (lf 1103490769752735756) (lf 140200686117047) (lf 140200686117047)) (node (lf 127008828350631) (lf 891802892078989348) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 3959676955) (lf 9150593966940080570422) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 134701180911652) (lf 1646665) (lf 1646665)) (lf 8523817079) (lf 109955995090951)) (node (node (lf 94569074278532) (lf 9150503900445091135552) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 138001997742150) (lf 14966972619) (lf 14966972619)) (lf 3326217) (lf 1144040758250029158))) (node (node (node (lf 10000343173) (lf 1035933474257109032) (lf 10000343173) (lf 10000343173)) (node (lf 65425170161687) (lf 9371981940512506298464) (lf 65425170161687) (lf 65425170161687)) (node (lf 140202833862863) (lf 101166479474730) (lf 140202833862863) (lf 140202833862863)) (lf 3178833)) (node (node (lf 1140957193) (lf 9371954890327439704108) (lf 1140957193) (lf 1140957193)) (node (lf 12953575609) (lf 138000119005226) (lf 12953575609) (lf 12953575609)) (node (lf 59930564976683) (lf 104465953325118) (lf 59930564976683) (lf 59930564976683)) (lf 3441023)) (node (node (lf 1302559) (lf 105560230330426) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 134701315194918) (lf 1663051) (lf 1663051)) (lf 206716307161176) (lf 136347495383051)) (node (node (lf 819750800901554310) (lf 1035933474525855808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569875) (lf 101165002981384) (lf 14698569875) (lf 14698569875)) (lf 3408153) (lf 9150359763266782461976))) (node (node (node (lf 1630343) (lf 1117012562409111592) (lf 1630343) (lf 1630343)) (node (lf 9076626847213796245654) (lf 1103464381204840456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 108861583982662) (lf 7181475939) (lf 7181475939)) (lf 3244383)) (node (node (lf 10201768082) (lf 1144014369366425654) (lf 10201768082) (lf 10201768082)) (node (lf 15235326147) (lf 138001058545686) (lf 15235326147) (lf 15235326147)) (node (lf 13503516619794991923246) (lf 7382696016) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105557411561483)) (node (node (lf 12953313433) (lf 1144026463994478650) (lf 12953313433) (lf 12953313433)) (node (lf 981897982089117834) (lf 134702926594110) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056381) (lf 981894678989979720)) (node (node (lf 24741897609229) (lf 8486511190180933402696) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568218308758) (lf 882780299661443080) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3457321) (lf 9150503878454858579992)))) (node (node (node (node (lf 548875) (lf 1026915279751708712) (lf 548875) (lf 548875)) (node (lf 7449600047) (lf 9150611993433217990732) (lf 7449600047) (lf 7449600047)) (node (lf 122610379350219) (lf 6272586616372495335436) (lf 122610379350219) (lf 122610379350219)) (lf 3391803)) (node (node (lf 1400971) (lf 819749697295401004) (lf 1400971) (lf 1400971)) (node (lf 12886450348) (lf 134700107661324) (lf 12886450348) (lf 12886450348)) (node (lf 1892455) (lf 101165405175834) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 153937533673480) (lf 918834386655871030) (lf 153937533673480) (lf 153937533673480)) (node (lf 56629748359235) (lf 137999044952090) (lf 56629748359235) (lf 56629748359235)) (lf 2023635) (lf 981884783653765174)) (node (node (lf 15235113123) (lf 139646433312826) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1103492972534120516) (lf 1695823) (lf 1695823)) (lf 3260675) (lf 1026943869403299936))) (node (node (node (lf 1335443) (lf 112155286781992) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 1035947768177016922) (lf 3959873587) (lf 3959873587)) (node (lf 69825364451359) (lf 84672328171546) (lf 69825364451359) (lf 69825364451359)) (lf 3227973)) (node (node (lf 647199) (lf 8265060173910305767468) (lf 647199) (lf 647199)) (node (lf 140200551833759) (lf 134699570298892) (lf 140200551833759) (lf 140200551833759)) (node (lf 16711999717) (lf 882806693175001126) (lf 16711999717) (lf 16711999717)) (lf 3187075)) (node (node (lf 50029859659795) (lf 9371972910223507357750) (lf 50029859659795) (lf 50029859659795)) (node (lf 48933703852103) (lf 134701181157412) (lf 48933703852103) (lf 48933703852103)) (lf 8523800631) (lf 119856096297018)) (node (node (lf 125355869642884) (lf 981890278997311552) (lf 125355869642884) (lf 125355869642884)) (node (lf 101553310987325458780586000) (lf 1130525565817438282) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162383) (lf 139647305891946))) (node (node (node (lf 11074117765) (lf 981894675969933352) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091763) (lf 1035953265735155812) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070879) (lf 108864000393286) (lf 14967070879) (lf 14967070879)) (lf 3375445)) (node (node (lf 1812127763) (lf 9150620983040286703660) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 138001461182526) (lf 1581241) (lf 1581241)) (node (lf 109412288176133265261609034) (lf 107764488208452) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 774702708119928856)) (node (node (lf 4228112407) (lf 981894675969933370) (lf 4228112407) (lf 4228112407)) (node (lf 58829979607107) (lf 138001058709546) (lf 58829979607107) (lf 58829979607107)) (lf 16712130745) (lf 900825487650652224)) (node (node (lf 22542605918217) (lf 1144019866924957760) (lf 22542605918217) (lf 22542605918217)) (node (lf 22817685572) (lf 81372987981832) (lf 22817685572) (lf 22817685572)) (lf 3440925) (lf 918817891968040984))) (node (node (node (lf 79790579942186610048679940) (lf 123152416636968) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 136902151184567) (lf 1130494775062216712) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 122055723565136) (lf 15369789635) (lf 15369789635)) (lf 3408225)) (node (node (lf 1237015) (lf 8412580088802280210486) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 137998776270870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974947) (lf 126452897726504)) (node (node (lf 15033680024) (lf 119853881704506) (lf 15033680024) (lf 15033680024)) (node (lf 44535388921869) (lf 134703731900490) (lf 44535388921869) (lf 44535388921869)) (lf 137455329837244) (lf 109960223342664)) (node (node (lf 1351139264859291660) (lf 8486529204579442917448) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8120901705) (lf 999873890375893000) (lf 8120901705) (lf 8120901705)) (lf 3260715) (lf 9150593950447406153752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008871808172072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 1117004865827848268) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 828753600296828940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522875)) (node (node (lf 5167751181) (lf 1026915279751823404) (lf 5167751181) (lf 5167751181)) (node (lf 69823350956087) (lf 1103472078054785036) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219110) (lf 7231871364596804927524) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703)) (node (node (lf 10268893321) (lf 8412697182392592056374) (lf 10268893321) (lf 10268893321)) (node (lf 12027736546106338197510) (lf 138001058660388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056371) (lf 1026920777309929483)) (node (node (lf 55528357437477) (lf 8412616123096857378880) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 134703328641092) (lf 7449747535) (lf 7449747535)) (lf 3449251) (lf 1117015861950873696))) (node (node (node (lf 1089541) (lf 126450682773544) (lf 1089541) (lf 1089541)) (node (lf 20669939748) (lf 1144034160576118874) (lf 20669939748) (lf 20669939748)) (node (lf 12913288357932668928030) (lf 90169886244900) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260743)) (node (node (lf 1695883) (lf 8265123224305089069100) (lf 1695883) (lf 1695883)) (node (lf 1144019871287591070) (lf 134699570544652) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16711999689) (lf 101166210547750) (lf 16711999689) (lf 16711999689)) (lf 3416479)) (node (node (lf 981871590588432522) (lf 1144014369366818870) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120437257) (lf 101166210834470) (lf 44535120437257) (lf 44535120437257)) (lf 16712130743) (lf 125353654517818)) (node (node (lf 56628540137507) (lf 8486511185782886891584) (lf 56628540137507) (lf 56628540137507)) (node (lf 1728595) (lf 16442572880) (lf 1728595) (lf 1728595)) (lf 3293455) (lf 83566776352792))) (node (node (node (lf 13221798021) (lf 1117002666804314152) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091735) (lf 9372063007504822370404) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 12349243502) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 14161191059) (lf 864791188308705334) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 138002266488906) (lf 5033746499) (lf 5033746499)) (node (lf 7315742821) (lf 111063023157322) (lf 7315742821) (lf 7315742821)) (lf 1008889888475185176)) (node (node (lf 1302679) (lf 109958276907066) (lf 1302679) (lf 1302679)) (node (lf 99740291233317385788735498) (lf 1130512369530224682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1007723) (lf 1026926274868150283)) (node (node (lf 90067113590792198824411146) (lf 9150503904843137646664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966907031) (lf 747672310840082440) (lf 14966907031) (lf 14966907031)) (lf 3195173) (lf 1116976278525132824))) (node (node (node (lf 83572078723204) (lf 125351439925288) (lf 83572078723204) (lf 83572078723204)) (node (lf 136352328261814) (lf 1130507969201946632) (lf 136352328261814) (lf 136352328261814)) (node (lf 1035953273856082082) (lf 6272586621870053474326) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375461)) (node (node (lf 10256632915856673923078) (lf 9371810780636921724982) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 6778593349) (lf 1130494776270176282) (lf 6778593349) (lf 6778593349)) (lf 1007699) (lf 819749699509993516)) (node (node (lf 1335331) (lf 1035951066443415610) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 16443179096) (lf 44535388872717) (lf 44535388872717)) (lf 69826438225983) (lf 1144024265575612488)) (node (node (lf 95119232770189) (lf 9371981927318366765128) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287234073) (lf 738671712144752652) (lf 53332287234073) (lf 53332287234073)) (lf 3522861) (lf 9371972893730832941080)))) (node (node (node (node (lf 1335429) (lf 1008906378532012072) (lf 1335429) (lf 1335429)) (node (lf 1581231) (lf 8486511200076538052698) (lf 1581231) (lf 1581231)) (node (lf 9224371956382669815962) (lf 101164465651724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375425)) (node (node (lf 112159649513604) (lf 8412580083304722071596) (lf 112159649513604) (lf 112159649513604)) (node (lf 96111964126363120197550110) (lf 1130496974353940492) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007335) (lf 909828290805055524) (lf 15504007335) (lf 15504007335)) (lf 3252619)) (node (node (lf 12416393365) (lf 9371927874227233570870) (lf 12416393365) (lf 12416393365)) (node (lf 15503794375) (lf 1103490771363348516) (lf 15503794375) (lf 15503794375)) (lf 9224480056518695862450) (lf 1144014370239397942)) (node (node (lf 6778298373) (lf 9371846814931498893376) (lf 6778298373) (lf 6778298373)) (node (lf 6375989319) (lf 138001997496390) (lf 6375989319) (lf 6375989319)) (lf 3178761) (lf 1117018060974129252))) (node (node (node (lf 2483134469) (lf 900825483422728232) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 9150612004428334268512) (lf 1499191) (lf 1499191)) (node (lf 140202833862875) (lf 855775198598119462) (lf 140202833862875) (lf 140202833862875)) (lf 3195211)) (node (node (lf 1433759) (lf 9150566939844758159404) (lf 1433759) (lf 1433759)) (node (lf 21475369022) (lf 137999045263386) (lf 21475369022) (lf 21475369022)) (node (lf 2040009) (lf 91265371340838) (lf 2040009) (lf 2040009)) (lf 3539325)) (node (node (lf 2326554) (lf 981890277923356730) (lf 2326554) (lf 2326554)) (node (lf 110514274869385) (lf 1130512369261789222) (lf 110514274869385) (lf 110514274869385)) (lf 2023655) (lf 7114014727)) (node (node (lf 88859811120685952352403462) (lf 8486529200181396406336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1794259) (lf 138003608354910) (lf 1794259) (lf 1794259)) (lf 3227927) (lf 1116976278524985368))) (node (node (node (lf 581639) (lf 1144026463994478632) (lf 581639) (lf 581639)) (node (lf 105015642742935) (lf 1144050653250650218) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556769360) (lf 909834886801080388) (lf 193520556769360) (lf 193520556769360)) (lf 3359067)) (node (node (lf 14161240211) (lf 1026920777309962294) (lf 14161240211) (lf 14161240211)) (node (lf 97322144410151951708749891) (lf 1130488178931875862) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7315693613) (lf 891820484265033796) (lf 7315693613) (lf 7315693613)) (lf 94560953106443)) (node (node (lf 12819095707) (lf 1026932871938015290) (lf 12819095707) (lf 12819095707)) (node (lf 8043708269824413548682) (lf 138000118448170) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056411) (lf 1116998269764829248)) (node (node (lf 95669055742090) (lf 981894677043822664) (lf 95669055742090) (lf 95669055742090)) (node (lf 122059885166742) (lf 101164197281800) (lf 122059885166742) (lf 122059885166742)) (lf 3227943) (lf 8265042148516679974936))) (node (node (node (lf 109961364447366) (lf 1144040757645852712) (lf 109961364447366) (lf 109961364447366)) (node (lf 34638576115739) (lf 1130512367248523272) (lf 34638576115739) (lf 34638576115739)) (node (lf 1603340847750594596) (lf 6272640667264605274138) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3506533)) (node (node (lf 10671562903) (lf 8412616117599299239990) (lf 10671562903) (lf 10671562903)) (node (lf 125907840344261) (lf 138001058578458) (lf 125907840344261) (lf 125907840344261)) (lf 679987) (lf 1116987274916986924)) (node (node (lf 3422904355) (lf 1035953265466703930) (lf 3422904355) (lf 3422904355)) (node (lf 112713566560397) (lf 1130512370872401982) (lf 112713566560397) (lf 112713566560397)) (lf 14093884496544365527102) (lf 112159515033676)) (node (node (lf 103915460010125) (lf 8412697194487219961932) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 855765302456598540) (lf 1794139) (lf 1794139)) (lf 3473717) (lf 9372062965723380514840))))))
set_option maxRecDepth 524288 in
private def p23652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7209cc55f0272091e0468e0a827304e46868e1b0f92044456f8aff04e618342ae8247126e24d46c1c2291b0608e2123c60d02721574117829d048e297c3fecde704711f2630681391b2e2b7c3e487fd14d6018402380768ffb042c58547c98aba1f2414e87fc9b2f018c0688157020d360e30186290d5a35422ccc3b907e61662682c2131b05183609c8d0d1c3618341678afe8c1b1d0c2af8e14827318346cb8e1f1602157c3a1813901de14540b08d049b2f18343a18d971c3a2afa6cbcda515fe15746cb4e2782ca0f82306c55304521832712c4a50399198635b86609c3b157c70e460d850e183436185f9047135b621483e08a9720e42a588490aba220c14a82c11ada18822a5c54b1c4a385c5804e258abe1bc470a454b8a9603bc41c855d1106145c2858291053a2094711c2cf04c91a9635386a49c4316dc0584e1f960206bc574454b907208a42a582389c2b055409c454b9c2a157444188390452154c2fc86c30c1a0a1c14a88491c12209430186290d5a09bc13688810f7a149c1f9854a9c3b057c09c4e1595ce06bc57f46518d6e19426b6c6b70c1e35b2709c229047135b641c85531ad9343615e8e151c26343270dce15128d386657b8b010a2e142c56f826b048638544714e17858a2bfa70ac55d1c2a0a4c14e89ce9c2b157449b829511e5187e15f861f0c19384e14b88e29c2308a411b4e0f97020e745c44e0d82aa36520d7c15d035d382e069813a9c1308bc14e82869adb08a414346c18d861b046b64e0795f613345834e05822e01da681cd0314d536960698da49c07018c0b18257020d37c61148df08bd31abc2f44e018abe2d6c6988b569bff05f424981be9bfb1a7c2ef4dfb823601da6fcc69f0b4537de02d80f29beb13345a04df38abe0e741d08b411a622cfa6e1c05b1b8537c611b818b050d37be361860c9bdb157c6f5cd31173d37a611b8de79ad6152203cc04700f137962fd82369bc72d042498b9a8b571ac42d54d7d8abe2bdc58384931a622c1267cc5010ac633e434d457d9afa15f26f0cd7d1ad916762ce86c11aad377e5cf83d71769366e23f85011b3619da6eec6b10bd5376e02e8dd09bb316bc35785a88b0f00e42c980730376167c00a85870c620c4a6e0c39d07422e6a2edc63b0b2b02c42ca85b88b27176c2f185870b26167c31c8dc09baf16cc058458d816216bc2d985870b1a167c31a8dc19b8201ca6eac69f0c69374e02e805f167d37460be81ba9b9f124c6e6c2d7062d372e01781e2835f02340d74dc99a622e926e2cdc50161371e34f85be9b8b16d425080f09b8702c42d9858d0b7e03e26e0c009062536fe042808715f536260458d888b771abc2dd4d8b8162362c2cf4877833a21da6dec55d058a09541594d9d9b3a176a6ddc14901e136e610d82669b6f1abc2ed4db58d6217226d9c18503c536c635786309b5f163431a83109b5b1ac42d84dab82b2157410a8da985920ada6d3c0b10b6616342df80f29b4b057c6bd4da3809e02726d0c0d1020d367e2e086930bc13676357859e9b371b0c34d4d21812234826ccc5930bc51a2636286b70d1136362f180b10b2616da0d7c55f1b1906a60d4801f035d365e16382b29b2b157c6c9c08d027136460468d8c9b1f05f40dc4d8d81b204f26c5c6af0b5d3626026809c8737157c1cf839b1b0f2e9c6988bb09b0b14546824d838306071a03ec06100f9359e2938d670af536060108033034d35fe296857b1afb1b042ce86b38d66158a6bdc55f1af3023409e4d77861a0f8a6bac3a908c535462938548856b145428583e285670ad405f82b28c17150c1368101046209922cdc59b0c15062e6a8860c831306240c5851e8b330f2c32b854b0b321aaa6b3cd670d8135ce08082669ae314a42a34d6f825a04fa6b6c5271aad35ae3518d698d6e17ea2cbc5970d49359e2ce86a10a95359629b852104de15426b1c6730b3218941604d618a4e152a30fc59d0c3d357e297857c9abb187c1604d5b8582092c6acc61f0c0b1b0c3024d578aaa15f26aac52b0a9117f62fe85978582165c3114d538d82354636185f89a9f08e4692c5631a4a17f26a6c2270471352e1dc83ca9a93089c0da82489a8f173c329c6a70ca535162ae85330b05350e327865f8d86197a304c5970c12092a69dcd3b0a3d35062e78d3f8d4e17f269ec21f018934ee017803108ed19c635286a70ce134e62978297049134de00e8031060534d61eb83d301c134ce03080769a0f0ba46834d3181220e9417483669a5f0a342b74d2d80ce14fc192407980c2047403c4001801200140008393065e0c440798d2b8c6e128634985c0893b0c9424e84a10a3d34a62428d278ac619ec692c6a70d710f7e29f83df00ce0e941924d2381222a24690c3a706cd347e0ab811702d9347621283889a37143428c83e09a33018409080769a2f044406880e49a2b10941c64d13817205c2688c5210a661542687c0bf02e134362ae898e9a17018403d4d0980c20d0c03d4d0781220e941af4d058a160f821f2c3e50a1e0f7a681ca8108062a22680c15b02de11842b74cff8ac60afc35a86b70c4133f62ac834b09b233ee20385630cbe33e636186b299ef152423f86a30cf31adc33c4cf58a2a141c679c4250add33c636186c0826f037c09b4cef87ea1532676c52b0a9533ae279823699d3156c11782930509) (q (ReplayFast.packedGroup 6 0x8440e781791c96078c0dc8109004a00bc11f8243020e2bca5bccae30b6f033c1218dc280df01bc74485b71c4a2de45c34e259d4202140a582810abe34c47518bbf174a0e841048059016216bc35785b30d3e18d475280650b6a1a4c30d85b10d6217ac3238213176a389474c848f039207340bb823f03ba138c1504e258122157c1688e249d4b2efc5d283a100b22d2c24983148b6f01bc5df855f1d1234c45d283a1010a2d8c2db8dab170e052c75245b780de2d8c10885b69d47157c6988ea317493a962af8d31174a02441088b2d1d470cc45da4e8980de3a24750c0cb17693a7e2558e9d8926261a71bc2111c6d3a260378baf1d122e1c0378b799b0a157410a8b79056d3a260378bbf073a021402c814b041e02c42d886b10b9217ac31f8e9d1c5a3a245b14e9d80de2efc1ce80850296016410780b10b621ac42f58b4b1d3a2d8c266828102fa077274ec06f177e0e74042814b00b2083c058808f0b621ac42c485af0d5e16a4037808500b2084471b81df03c62ad40f2817700720d26275834902553a6e05885af0d5e191c2d9869f0c6a02442af833107620da418882d106c92db65bf82b7058a2db272fcd850aba2e2659d8b89056d397611f82ba97130b1459c460d9b562e22037c50b0abe01bc698860c9c4b0d941b483b08b6f031c0658b5f1c6e2ac2275c0390131132e08c816c880302c42db866b0d2a13aa037c4030736053404280591756032c0378203016216d4349861b04222d6c20082151701100610984031cbe2ec2037c4031756032c5d88401073605340428d8500b201bc7128b5b041202c42d885b50d621a4c2f5861b0996019472e8e7d9b562e0272ecbb10aba0a042bb874d0189132e6c2855d0996395e74d8b8089972d040be8209029a02142a982810aee075c0ee82a109b6132c72e4e2580b2023c71481e3168200940198177030a083459280b1039e00ec2d78d8d0d5e123c72b8de280df100c5d580cb17620e6c0a680851b0a01642ae80bd07560c340378b5b041202c42da86930c36389473e8e9b856e0b145b84e2588062ec4104814d050215dc150823f1c4a397e0a682091cbd01be05e80b708062ec41cd814d010a361402c855d1c52078c5a0802f02ee06141068b250162073c01d85af0b661abc34f859f0bbe01bc0dc8109047e041c15d8e8704862e02748c39100b20b5c7484e9980b23a46198831296f30b145bc412b8256005a596c0591c52078c5a5818504163a445964e978d5e191c1d84e9580b20cc418a4e9380260c42748c0b1039e00ec2d98df900e53a3e14081329d1b2ba45768e6b06ad3a2e6de8b4e8b7316e40584e89850205fe2a9855d099a1014735898f03b607741a9857502fd3a1e578840315d93a165df84031b0d3a0e579839d15d939fe7168e7e9cef3a0c1038e769d0738b47238b509d031a7c2c54e7f9c020e745b24e799c8e39e26c3c55f1b0d39f62af8b7f170e34c42018b809cf738042018b629cf32d4473bc209171110e62bb84389ceb0734111823f057a0a7a71fc059016216d4349861b0b661a7c31a85b10d6217ac19682d30626123c0e481cd02ee08fc0eb8e3f053d39ce08a8e07161d0d5e26683569c8f081c7234e71885239be18681818a1614541f3417f830205fc736c4e119f139ae103828100260054099834f03b9163602c858c9cd3176c18a4e679a622eba6e0cdc1174e0e645d84e658b5e02c26c2c1571b09398e731820d041e2cea731cb4d04162e226e4cdc9175d395e2cf8e569cc315dc20184389cbf157c2a9855d0aee0a044b982a1131e100c20084cb098a2d0472ec245048233e272dc4cd12dd36160ad8d849b1b36340dd4b17969e388c58b4e59899a2d4272bc325064e01ca34ec6b70d3a140272ac5e30cd6170c07c4e53852a2062728c17d050207940eb4e4f82b62c32721c55f0aba390c149829712e539362af855d11da26cc14e893e9c9701640e7803b00dd392619d8b8496632d947118b309c8f083c5b24e458aee13aa1cdc3a30735390e2af855d123e0a5446e4e418d26186a71fc2bd1c7b07941114e3b9a1a251a6d6c017016236b42c44db3811e36ca71cce39161d388e0c28e229c730a045b2462f8d3e18ba31dc61d0c7538de04581f503bd38d61b4809e9c6737640584e318b6202c2717c2cf04f938b60478e289c4f38ac1614e23811e07c40f04e19823e09f270bcdf90b5903c606780f09bcb0a040eb4b0b80ca341255fc215056d1a3e35b8de4822b383408a460f8422078a2fdc6b70c1d152e35184e98d6e17ec7094115957e045409cc061008e047403b411594d6045470b81150272145c2858e23157e0444068854b09d22bdc0e7868e89d304e412c8afe822b2c2c2748e2d022913a6285855d0a2a085415b81631c4d04565858abf0272152c28b850b160213a41318af71c32073c06881150d1f2bd42d1c05301c513a602c8139042638c471784e900e2042c57f825915bd13a62d1869f0c96167c357868f16122c3c107839709d20ed42bb8457161a056c0b84e31807200ec54a8af503f6088a717c0cb161138b619d8b089b47022c0fd8da29c571a9431145958b2a1932714c187042e078a70fc6a31aa104e609c8e1d9c1a2afa70dc1af1b09385633585909c17084c0e34da58a92365e2b186a30d6e1ad23e4c5ff0bcf1a642f3460d8a2a) (ReplayFast.packedGroup 6 0xa0418d894e965b052c1c780c3016e01bc0428439165a2ebc1ab8b62962f16c435885c90b5e1abc2cf814b00de02146c280590012004c0388073026604240e78281162e2e36167816c964301bc2af855d174a2cfc5d3857712e60a045ab8e231642073c4344b8996ae38dc0ef8aa903ca0262050c20b016e02141b4836b06de2e345548e3700a22d5c72880a0970b052c0428059001239ac0398b57039e388c59040a7810a01641c98331014e398c5c48b87029a2e125c4c0a71cc60cc41c9808500b2052c5c2c0b10b661a7c31a8b6c953b2ccc71b8a9c96db0c34188831505a20b5c6de8de31761029e1988393010a01640538b87167605343068e63092639a2094caa31c6e2d42053c393061a021402c814b1cc60eac05885b30d3e18d42d786af0c8e167c05b83310726361402c855f06220b44004836500e20da408483af08ae05ba037c0a700de032c5ba406f80de029c5ba406f9b56029c094860d072e39dc0374129814e18341cb8dab1cc601be094806f014e021402c82d996fe0f5c5748b85019e05240858da68253029c5ba81291b0a0b6475480a71cfa016416c806f0abe15746c2845508ae0cc41c98b6c96eb36ac5c14129814e0b6430683a1010a2dd45c48059169218d434f85b3025202c25a4c3a1061a01645a482d105ae36f46f18b55062936f62af8daf81220d9a5c4c20d16892d261d0805906220c5c199849316912dd6053860d16ea124c6d58b3a96eb016416c806f0abe15746c2845508ae029c306833107422ac418a4b6d85ae0c44558c6310d5e191c1da42d99b0a157406180a700de0ea45b68d850aba030c05382d917060adc1628b7492c30cc402c8ab085b3029c03783a712c20b645c08dbd16e10b660968961014e183416c820906620e3c06180bd010a016416b84cd171207240bb81dd1b5e17b25c4c331096a255a558c2d706212586053806f05b20e9c0618d850aba258472b806f0a160ea428984ab014e18340618d850aba13344c3849317112586053806f0c1a0b6410483a7071e030c0428d8500b2157409880b10b661a7c31a85df1cbe05f42498e91037e39745c042d9814e0b647168e8b16a10b66053806f0c1a0e9c1d480c3016e3614289850b095604b416c80f312c238dc6d58b5092c3029c6d58aa281e71594049836f071203ca16cc55d16b62e040ef8221056d03ce2ae896312ce138c4b040a780de361407980c701962e541408ab10116029c0958bad1bda0a4421485170a162eac6ef8e29168a09ac12188e3099a2ee2095c3a9173d029e07980c701962ac40458b9505023614034855f0a26142c18680a7175a04ac5dc84ab06c62d141bf849305b20d144aa4bad80ca2eb2053c06f074e029a095cbab177213340954b95956238dc5af434996ca38dc55c40a781e6032c06380a700b22ee45d58ab105ae38dc5af8281099a05fc3588633062201ac41c417f8b9217ac31f817e82570c34289850b1d3e2d12079c0f302560d242af8d31068e361c1cb8b9e869304ac1d08393177104ae2af806f1b0a03cc1d3809106ce0b8c1688349040e052c0428059016216cc34f86350b7e2e540958ea915313aae19b83ae9d5302442af8367004e2eb610980c4825703cc048855f00de0e9c1b382e31a620b441a48207010a052c02c80b10b661a7c31a8b95171a00f42d886b10b1205f40954b9580b20c4416cc333065a2e52079c0f305b22ec41cb8baa85b303cc1ce8391177103ce1a48207029601bc0428059016216c42d986b10d3e17242f5863f0b7e0b64754817f17360f5c57680cf01e6042c5d64ea985b20d2410380850296016405885b30d3e16fc0378cfb80b233ec06780f302162ef2714cddf15dd33ee5d383d715e516de0a580850b6d2b861d48ba685b30d2410380850296016405885b30d3e18d42d886b10c7e17ac2e4828100de10a42a98ae102fe2d5416c831096ab0ccc5d642d98bd6021400a82d903ba131467d417f8502081c0a5808502fd2b865d88349040e02140a58059016216cc34f86350b621ac42f585c91cd63a821a4c06f0abe0d2404883a706ce00cc570860f068e38041c98b5e95c3157c1d3809106ce00cc307855f0aba36141d3845508ae02441b382e305a20d8c1b483471c022d54570832d0c621abc32383af16bd0d267148349072e0e745d543499c52083c0a5806f010a016405885b30d3e18d42df83491c5a2d6c7528ea796ae0f5c57180cf01e6042c5b04ea59c5a0b5c570c05906220ccc5b043499c52083c0a5806f06922de254cc059167e0f5c57080cf01e6042c5a44349811e021402c80b100de36141088e231c6e077c0f181e5004a05dc54c8dcf06922e6a6e7c3a901890d262d886b10b1216bc35785a9010a01645908aa900760d2254cc08500b202c42d886b10b122a6401d8dcf16820b5c0954dcf80b2124c0e78d8c953316c43588589010a01645928a9905ae00e40954b79841e02140a58059016216cc34f863516b62ccc6e78b5707ae2de26e7c0591b9d38a603782910a2e142c5b28bb1011e38a45a68ea51b820d341eb826b15e6090c09688e29d4b2d940478e29169a0a44731814b010a016405885b30d3e18d47528ba707ae16dc5794ea585ae3a867508ea386662ef2750c05906213a262d9869f0bbe16bc357859f16ca023c7148b4d0522398c6c280591662))) (q (ReplayFast.packedGroup 6 0x1a7c2df828309ca18345c38b7f1a62373c0538b8089cb084c716806500de36142af82dd19f63aa4272828112de1cbc2668dcf1735139602c8ea685bb157c5d28b63177e34c41408e5b175d0a0e0428059014210e473b80b10b621ac431f8e2d00de157c2a9855d05ba2d443068b7f1a620a0c5c04439800a0284716806f010a361402c83311cf202c42d886b10c7e0db45a8860d05b63aa45c0436d8b661a7c31a85b10d621724050806f010a361402c8ea906222ad40098e8e86af01bc0428bbf16c6389416d8bae85bb001405082131c5a019403781251b0a157c2ae80c50e5e1e342bb8e38800b36ac00242db85ae0d5a002c00505b6052c21a83a916fd0b6e00280a11c5a39e4037808500b2157c2a9855d016216c4358863f08722d445bf860d1a620ea45c08b87050713346f1896f146e0d5416d82dd050615cc1b68cf8887302847168e79010a016405885b50d2619a4002806f0abe15746ef843909ca0a044b78973099a138c4b684a5174a0e9c5cd44e596c60ea45ab4005814201bc0428059066200140a58149086a183457483a717020b5c6f186410d3e18d42724005814238b473c806f010a016405880050b621ac431f85eb170e18341d38b8105ae378a2f5c0a11c5a39e40428059016216d4349861b0b661a7c31a85b10d6217ac2e48005042601940378b17050204cc00980111d32075c24781e51ce92c5e7168b63074e2ad62d9869f0c6a38b47528b5a800b0cc4050808500b202c42d9869f0c6a001473884e589ca2da2002c08500b202c42d886b10b9216bc357859f06620284109806500de157c2ae878b050225cc71f81330aee2e64066800500e22b740848a9980aa03923c5c5b50d2619a403784391d111396109806504b207342478314886b052c0a68b86814336ac05042d9840a363a053c55f011e39643c240a181422e0c050806f1b0a157c28b850b0aba029c16c8435173e34c41eb826b1d062ee46f98243123e139448d443587422ee216cc38f0abe0e6c5df83a1073a399c3c540a7829602840428059014e0b6473180b10b661a7c31a85bf086a2d2454c80a701420b640a5808500b2398c05885b30d3e18d42df8435169210a42db8e28886b016467d8ea316d90b66037855f0a26142c2ae80b701860ea41d38bb902562d145d584ab092628bc4b68a33099a0a545bc89ad0442077a053c14b010a01640508e63016216d4349866917722ed40a5806f087102862c680a11676029c0428d8500b2157c2ae8ab508aa115c73182d906622ac421a4ab580de02141d483a716fe18345c0849305ae3a446f1863315471ac431f40a1814216361c983970722361a050c14b014e01bc0428d8500b2157c0508e63016216c42d986b10d3e17242f5863f0c6a16fc21a858d19f62a640338d3107ae16dc7468b2116f116362af855d1b0a02140a58059016216cc34f8635086a16c4358863f0bd617242d786af0c8e167c22a8457167e2e9c5d1833b075e0da42c68b9b12c302441b1458d80de02145c2836f06ae2aa471b8b56886b01641988b6c8143052c053808500b20ea41d38e63016216cc34f863501422cfc4b08b40814302140a58059016216c4358863f0bd616bc35785a9074e0ea406180b700de10d41988ae1173602841aa8351099a00245c44435810a052c02c80b10b621ac431f85eb0b9216bc357859f07520e9c0378435173602845c28350886b02140a58059016216cc34f86350b621ac42e4806f086a0a047498132886b02140a58059016216cc34f86351d122de42498e230b1a3a440e78b24814f01bc04280590abe029c5028435170e2cec5bf814d1a622e04731860d016216bc2d886af0d62167c31f8de31c922df2502c55f072a0e446e444359546029c0378d850abe1574731878b00ce10d45a58b4d0aee25cc3c682811666084406244358abe34c4042814b00b202c42d886b10c7e01bc2ae843506762ad4502828112e62cb45de4a058b6a1a4c33485b10d6218fc0a5806f010a28147444ab5810a052c02c80b10b6a1a4c33485b10d621724037801302660a045dd8e88886b157c69885b10d6218fc2e485af0d5e167c0a5806f010a01642ae8b17086a0a044b98133000a01c40848ab5165b0d5c5964ab59b0a2e345bd44358abe34c403385b50d2619a42d886b10c7e052c03780851b0a3a2455a8577086a11645908b608f17157c2ae8ba5174e15dc4b9878b05022d5c590c211011e0312551c0a700de021402c855f0aa6157405b80c3071e2c845c38b7f029a34c45c08e630c1a02c42d785b10d5e1ac42d485c90bd618fc6f180090026005416d82dd02662a8c5a88283099a28dc0ec83550ae639b2551ce3703be2a8c0f2836f0131378e1ab835116a20dbc71b8aa296fb157c6988b8100b21594168800905aa01cc5be81cf16360cf424580571b460e241824b2d8aee2eba502c5650abe157455a8577086a0eb41a88a051c0238dc1c44ab5975e2d8c1a88e3706de2ad2590c0a700b201bc1c780850296398c0588ddf164216d434986691bc62cb419d814b071e2eee21c8bba9bbf16c435885eb0b92052c0428d871d1239ac6ef4de382960e3c5a5843916992cb658b8b2c9bbf16c4358863f071e02dc03780851b0e0d441b4836b06de2e6455c8051013d2cb62af8d310b6a1a4c33485b10d6218fc0378b2d1d12) (q (ReplayFast.packedGroup 6 0x23c711821103be07940f18085029604f428585130956374c0bb81d3035e0b7407980a1167103ce2b283890aba090c5778a9315d60dbc0798493053a285216ece3703a615741688349153a0b745a242d18abe0b4448c43498aba124c5cf8aa905bb0dbc48784e312250b46498834b121906be0428af317720d245988ba7019e06ba09ecdc11ba604f213fc50b1b82374c01b808f0422078c017802503be079471b8e230a2e04f40ebc12704c6045c08341af85ae00fc1b780c90132005c74085ac827b001408a8a80824f009400f8dfa822b00145378a8514da2984105803f06de0324037ce33013100de289850b006e39cc0a58149086a2e0459d8b510c1a2ba41eb84cd09562dfc03784930262261a01bcdbf000a04f473981af006e29dc5b480a1859e04840b640378a2e142c13581150aba0a0401b8b4115da2ec402e817d019e090c47388e309c639540df40378a2e142c1358115050200dc0508b4d099a34340938b3881430a0412180a115ce3434093c2cf128d025604a82dd024e0a0c1678b7a812b100c7438243169500de140855f0e061c1c46e88e3069a0284266834f019e2d340be85b701f21704349858f0bde005c0eb8037012a079404e8ab8835f39cc28b850b027a09ac08a8b5116b62ccc5718b6504860e740d785b7000a29c4030856516be032454f804504fe0e1419f807a84ff011404fc08b013d09162af855d16c639ec120c577123d06be5b2855f0a26142c2a9855d16ae12ac2c688e1123224cc498827f080a15d426484c319f104f609e8e730482347c08b80630a2e142c0d74241800a157c289850b14de29dc5408a8d050213344b78d0307ae12ac74e8a7e835f0b3c1318107003a381209ec063022a36fc0028a7116b62ccc02e8b65073a045c0d7813d016106be5ad8b65073a2ccc02e85b30b6a1a7c34986350cd206bc1208b62835f2d6c5b2839d035e2bea09ec13d16bd044e089807684830f5c5ab82d70b1a0c5a0d7ce6116a104f60648a9f008a01da08ac115040e081459d411588722d42002cdab000902862e48af2800b00146c2855f01422c04046813d01a62b3a050cd85014204547168d95035e02445d64115814200146c2855f022a09040488d3106ce2c14018813c848304540508d851b2a00146c28b05035e019c59041159cc602840028d8500b2157c1b6834701220d8c1b38369006600c416882e31af62c0c5878af71afa00f419683a1062e18c431986390d5e1ac4335862d0b12178c17d860f000a045426b846700b2154c6df8afb02fa37446ff8017039e091412083bd1b350db66c28e631b2a0c346e0800500b22c3c57b8b07035e124c16b8e23062e2bd431c8179039e19ac2f181ba835f001473940a1800a02841b680c3016e36142af81af161204f401780d303c637ac2c3436d818602dc00281151b0a157c5dc83a716122eac09e84cd005e078c5af41af8a160c3405080050a2a1392050c0c3017a02dc0028d850abe02841b683570b7e38b472381af027a00bc06981c90b5e12941d545bf800a02841b683571cc616fa1b6c0c3017a02dc00281151b0a2b846e783a706da13345cd45bf818602dc6c2855f035e04f401780d303c6161c2d7cd3115a5161e0028115158e2b742668ad6835f032c1c780c3016e001408a80590abe2c145878d311c0e2c1c7118e3703be022457a8a9503ca02c401d836f1bb20262050c0c3017a02dc00281151b0a157c2c381af027a00bc06981e31c8e02840e4848f0b5e0e9c2ed85be8b5f16bc2c340a1818602dc2af8d85027a00bc0f180d3035e001408a85af074e02842edc14f15e62bb42e4c4cd15c502867238005022a16fc2c680a109262b722dfc0cb071e029c56b45af835e39ba2c6cb6509262cca2c3c0cb071e001408a8059161e083c2c38e2d1b7e381c1d383571d35161e0028b0f041e0cc4065838f022a2bdc24985871c0e0e9c2c64587800a01647118e3715ea2a540e785868b1b00145878af709260c3428585130956083c065838f00b215741ab8b0d0aee1ea42b9c0b10b661a7c31a8e9489cb2c240d783e68873082c599439b9b62167a1b6c0051b0a157c5828b571b9604f21abc14f02a62bc40d78b0c825702c474b85ae814f016404485db1d2100166d5800480df2cec306855f0a26142c2558b7f092628ba002cd8500de001406380cb0abe144c285855d17062ee45ca8281050625bc4b98bb5099a138c5d5896d1a620e9c05384aa824f390c72640a19bea2d32002cd85014201947168213000a0e3c2c681271cfe04ac306839d014d04ae1cd806f1b0a157c16e8281173e1cbc6e741278b1a0e3c1cc80a79d522eaa002c005014e052c5ba40a79b56029c00280a1042638b4032806f1b0a04ac5c18b5f0abe049a095c12b16be2ee45c182dd0507157c2ae82810aee25ca053cdab000a0284716806f010a361402c80a71cf202c42d885b30d621a7c31f863517060db47548ab516aa0b5c16d8ea0824f0a0439780c4814f00140508e2d010a01640538e7901622e0c2d886b10c7e00140508e2d00de021458b8357074e2ee416d8baa814f00140508e2d1cf22e0c042805901620014037855f0aba1e2c14089730aee2ee2002c0a1042601940378d850abe001405380c5024e1cba053cdab000a0284109806500de02146c280590abe10e473b80b10b66) (ReplayFast.packedGroup 6 0x19f601281a68cf737e4039467585c20c92339c5010bf119b633482b28cd70b4c18946698a76142a332c149019e37da32ec2e1067a0c1a32dc04f03fe0272173c2e1060d0b9617382e50a3d195e29d864d8886142a322c2490c7f18142fc463d8bc2128407c46358a8609aa134cdc701f10986130851104d118c606780f88c5b0e8c722406f810601ba315c05d1b1915f62aa857c893b019c24e40a78732029a2c9c05f0b250f7e1ef83e083b701740ed4629810e3792313c0cb1d550b6e04482da8c3b15546f0412980c204a208ac0670229186e1c98e9889d7020c27546198ab637c230bc55b1c11183e2aa8d668c1b15546af46038abe348a039c05900e501c602c807089ab155c26a44d38aae134a268c55709a1133e2ab84ce8817156420544078ab2101a0dcc05d03710266041809883b3021c0ec4133810a04ca189c05f06250d4e04483528623017c188431780be0c5a18ac05f062906fe02e81be837701740dd41bd80ba06f207cc05b01f103d602d80f481ef016c07b435181120d421aac08906a9077604381dc8af315542bc42858ab60a12206c559081910262ac84088517156c14542898ab60a22143c55b050d15ee2aa857a8aff15542bf411380c6044a2fbc6a70cf5161635b85848b9b1adc2e645758d3e15d22f8c6af1cc917be357863c8bd718a431345e38c52185a2efc6290c05176e31485f68bab18a42ea45d98cea19ca2ebc6750cc9174e33a86568b9319d42e945c18d321a322dfc6990d0d16de34c867c8a031b0c28042df8d860b7a2dac6c30d0516ce30e86968b63187433645af8c3a19722d6c61d0c99164633586948b1f19ac2ec458d8d2619a22c5c6930cb5162635885d68ac71afc2b145878d7a158a2c2c6b50ac5160e35d85628b031ae42b145018d36140216fc62b05bd005e2c880168aeb162c00b45538432078a16cc05d05b11546067805b1b750d7e048835e838f01940e3436181220d821b2c09106c9072e03281ca839301940e441cd80ca07320f1c08f03c5077e04781de83c3023c0f045158aba160a285c55d0b0113962ae85848833157c20c441b8abe106a20ec55f0839105e2af8416864b019c192410780c6041a03fc06100fd0276045809c8147022c051448d8a461232264c5210aa104de0468136826b023409a413b811a04ea20fc55f083d10e61a3817e886b0e4c502435782960d5a202c00515190eae0028a8486db00145404367800a29ea1b1c00514e10d3e0028a6e869b00145364349800a299218ec00514c10b760028a6a85a3001453b42a180c6055c08c810684ff055c03181111b41091602280631bf503c60a5805d048603c2120c455077e10720edc20b02960a046c782a10bbe1a7c30c41818c3a1912024c0491a65044e023811282ff36ac01b413d802e38542f14037806e04f40b08e1a827b365401b407b800a29d203bc4bf04ed00de01b8e2d1ce601ec5b4807b006e001453b8065024201dc0238ace816305b404ac15b08c501ee01b8e2d00ca159c28b850b1cf20904058809502fe08040228e0500ee04841328b7b00f604f45b8407b806e01947168e79048202c428b850b0ace02540bf8201008a381403b812104ca084c0e6807b0116059c5d6831d056905fe10980650a2e142c11182d1059e007c70581c904ca045c25a807e81630a04109814b1c5a36fc03280050abe2a04546839d030213340ad896f0e8605fc6e786b114fe16c434882d70162001454280c914c22a342668743073a084c0328245044607940ed84e70be2123c33581c90c86007c71a8352812b025413f42d1859e084c03285170a163814132812903990a0e0ab80c484ff019428b850b009234147028264848b00141678a74848300dc716800514e209040238ac6848300147168a7100ca01dc0908b4e81633704058805f0e7e13345d341d7863e0f8a0e9c0b10b6a1a4c3348430835f0184024807a827b0a0409e4181800a29c46818283151104a625a807a81e716d405840958092346201bc50b0a2a00dc04a8e4f0852055c1f04095806e02540ab85170a1609ac0028a7716d20484050c2cf04e902560798037017e02cc00285170a1602545408b41014209ac5768243030204a45ad41819762157414088e70aee056c5d74095806e056c04a413d899a38ea04ac5170a16028413580f3061a00dc05f80b3012a078c09e80050abe15745378a69151a340c5448243048102560d78281012a06020d7cb6516662b8c12182448303157c47188dd099a3a12094c13d03c503ce01b815b030202860ab8037800a00dc047821103c60284535813d006e02845878af7160e2c0471b85650a2e144c28584ab160a124c079826b15be090c1c482d081e702840028a6b006e023c10881e3024e2bfa050c037011e08440f18005014229dc09e803703a602840948e23163600fc59d805d1c1e18345c08085011e08440f1817716fe0b5c24980f315d2033c00b85890d6218cc6e640f38a16001453b8037011e08440f1802f004a145c0eb40a1810a00dc047821103be079471b8e2302960284079413d804a007c08ac34100f503ce00280f31501028601b808f0422078c01280a1003e031418d807a81e70014546839d14de017408a40a18296021473180371c6e145c2858dc104fe09ac0508b4115da2eac55680c90b6d02862b28e370712)))) (q (q (ReplayFast.packedGroup 6 0x18720f7c6cf170e1c6421084250dee08bc0ea84db0ab6158c14585db03de1de237bc6cf170e0b3c38c842508421dfc5b286f68e331c642118783025a1e543bdc22f09b62cc238cc2cf0ef6025c045808f011a306438c8c108e1b174c1e441418e1a025c0a0461d885218720f7c09703dd2e1e36782cf07d62e1c2e9855b011600a400d80eb079613c42a38bfd16761a8a5c3c55b0d56161c6768b628def0244045808d182232341b78c8e8d9f1b3c37b4b858a563692367c22f0a561b3a37dc6a30a911b3e5c183f307d61b3c0b586fa970708e45c0c5df0d5a151a5bfcd3f04712df6045801b011e00ac0d6820096f711fc5bcc5b70bfd075e29f81d688030e742004b758b2238825a7cd3f1c212ba657485628e3307542ad871916ca14ac2108423169e1dfc2708a6e96e334947084b6d8a4615ba3bcc12d0ef12d365a686a2966307541454a938122022c1c4443f8122023421f841a9503161c2c085d315251cce1f68d4a8e1f1afc387470987961a1e11c86118bbe1962125c08b011e0802083c10716621a5405a80b30e66092c0838b3105762d6c29d8b450e3a1e24117812d050e18542eb861109e21024214850a8c231ccc083824b01662d1438e822f016a2cc415d8b5b0c221e22083c73301660a443848733016600a4083824b05221c0438e829d0e061eca145c55b0d0e0a2a3b1c7a904011c7e0ea87aa8e0309cc5a2427f8b0616dc23e424b8e3e1ccc05980290496041c13f822916da2a045b8829d0e021d8c047808d0232320a540c12d15012dc62ad86f716c6158c2f1828b0ec707545a447098e121a6c0b8471f84961ccc1108b710e131d8c38f82950e111d8e149829d0ec52dc61258b6d85221c0a5a4c719053a1eba540cb4915022dc25a4c78d053a1c3a540c0910d7e2d2414e83eb0f35166e00d802b0359134654084d0849702cc05a873316620aec2cd824a96cb04b43c2424b84522d6c077855b0b0a158c30385e3050e04b4125870e96b7024404683bf089a107a31fc55b0b09166e399859b01de18fc5b182210ded2cc613f80290542312a125c52b04951d362ad8b308b37166c399874d0e12156c67f856d0116023c5b186f70402064c15f8621169b35a4708474d81661ccc0488b4d0e9a1afc0b84b4d8a5608bc308c0ef0c21166e059802916b61ccc08380ef04fe2d94387822f0e9a2d34148816b16a214ac2cd4b4d816600a45ad870f020e2db414e878d0d362d343c14b71811e0a046244b6d82d62d4462e474d8e661c3c077874d0ea12da605981708c1318243634b6584fe1ccc01482a116c92d3601482a116992d96046812d1855166e12585470b361ab2308c12d050e18243084b6389b61c625b0c2291a9d2d7e216840896b702440468b57877e10725aac03900e2385c275463f8a5608bc11c863f04952d461f58782969f0fac3ca4b4987d61c4a3a6c52b045e0a4c6ad473396921d340598029020e2d143a4816b04fe1ccc5a6c3eb18a52d2e26e8da4969300a40598119020d2d1629a84c88e9b1c9438380b3016a0ac413f81710d361d3414b8c4a9683085c0c381c8967f084c5964b3b9ad216140f5823c9667155426d84e31afd2cc626d81d50d6637bc142418f831a063c28f4b2d83060722353c2e10d4d2c9616782229637124c18a4b1788462a22587c10b01ed10de22c8436961b14b42bd4b0982b20312583c15b01892c16628833718991b0636086a095ff018c57f4b0388ce120a13dc36f06d6300213ac27504f50d2e17a834b19c109d629a8274960330240858bf284eb09d42644aff80ce0f9257dc21505612bde10a822295eb0ee467e4af38bb2161a578c0cf17e92bbe02d8da695db110c1594aeb874a2baa311cd3f0c4529fe0da8cac81db119423f40e781da0074073473b94fe185439d4aeb85d20c92574c5d502851a2e2fb868a861715542c14301860200841854ae78ba6161a571c42d08b529ae26b8a6a95c3194433c847d09f60f22144c29505112b7e0808add8a860f9a56bc54304c92b4e2148578959f089c14b824a89a7160c2e084d2958f184455ccd3f1c252ad62a1810104c92ab627f82389553150c08083e08ce319c42a34a9f885a102a54ec219056d2a56351854695271a941e584f10a8d2a36238846f00692a261df84188e770214043873a950b08740624a818b82160a53fc0830b9202140a04a7b9bde172a53bc55b0d6608a46f7828a94eb1134272473b8e7629c6114828a94d702240438a6a94df365c2a34a6d810a020c0a04a6b88ce134a534c3b90819299629d84e494c3022c0624a2f803a069a502c56d0709261e211841c92db014404f490f92c236bc1718d1487370c4c1cd8072921b16ec2d447a98a4606b23c5c03d065a0c4c1cd80708e7f112c1df84168827057406c8134826f104c09b47038a761452361c04b1a111afe1df84210876105a35ec0d30d77055409a4041819201041bb809885b3073c16c46b9817e05b235bc1fd0add1ad622184628d6310941c240f1848603c46cf81b88d5f0b342b7469f842a1a7a353c33d06491a7e164822285970b2c2b7469b8a76110c2724699867601c434bc5a70b5a0ed2265c157059e132a34ac163042a0b1412b82b08507018c141469382ca0ac2348c2d306210b9617283068d1b167c2dd866483ff07fc2b746879bde1aca341c10902d9) (q (ReplayFast.packedGroup 6 0x35346b5c6230585359e2168a349abf135c4da4d5b863e327a692c5210add062e538818b1c211b06360854689ab11ac27184d498af02ec01a4bb9844e2ee46764c558b2e33b2625cc4b18ae15dc62a4d238d4a354268fc5811a3334fc6a64d138b0a387a686c3e907d627c2684c3e907d627e2682c52719ed340e1e88cfb8c2208f267cc53309c9339e06980ea99c305540b84cd192ee138c4be44d38aae135c2694cbf955a0f2a269c46709a532f613b8b768c870e7432145938196164a654c3bf155110de1ca843681e3082c07840a78196029a581c4d716052c6e1d08b1a961308545844629840e18a216dc39905b506ae02b81aa86a30e441a84c8f82c2323a301c2970c1913ae06384ea800b00143014505893e1412022c0451a1504de0b08136800f124c0034ca7810a021c53842a7854e1cda652c21303993286017801d03590b1e167817084eb060c0e541bb858e09d2003c00703751c4e0be8712993f14ec1df844d07b932762268a8880a7014c0754b0385f22c0a64ccd9f01ed06e60bc820b037106ae0f8848b030a06aa037c0c9072e01ba64bc47500690d4616a836b06a1323e1d3841508a9323606c8e0298fb00840714c7982c60ae2282c50d0a0a144c28c818918cf084c0e44c4980a20272067c085019e05246d6434380960d0c03e4c479a5e05b2615c4dd08f91b5e36b83eb0ce61b6a1e4c3b90791308e0d3848c9833143c28e826a982b0424608c0b902d9163e2c781a097570a545d54bd380ce006401287a9163d19f600c867c97a3136c5374bcb8a7e0f9a5e2c5b10b892efe356854c876716e42d683b2977b05e40dc4bbb8bbe08f25dccd6b04712ed619d8cd0976308f4242cb7909092ebe1028dda97571b046a842b580ce018c15a44399bce35321b6c43906d92e065c08e12974f073c6504b9f95e62e7a5d2c4f304712e8e6b48d4c973f2e7c03380611796319419d8c66973f2e7c199833118d92e7e0308bcf065e2f325cac6371baa12846eb800b1bed2e3623384d708fd2e2628c850d07c52e1e6b4823c95e7008c00c80ea8d6f0e0c35b477b8a4e15e238ac54d0d56176422d468f8d1e1a8a368c19b1c210e6e2a5854c802b17f47094007802a001c1cd461d89be1872339c43f171a1b443398b4504e21c5425c86ed1736019c030802700320c9c17b830717ce0cc466f471580ce019400c80250ef61c541988cbd0972073c0d68ca68e2b01940308019004a2f5c25c81ad17a612cc38a477b8972019400c8025035a1dec64c84bf03361daa368cd130e0235943688b888f1712cc3b6476785a61e2a3aac19b0ea919ce5a28aff15e609c43398b948e23019c03183e28ce714d4033806307c614d45ba8b9f170e12e425987670e2219cc3c847678a6a2dd45cf84bf09662e1c25c83e90e161db4339c44d076e006401281ad097e01940138019060e19cc1f4878f03360bdc64b46738a621dac3b38227033611942ac8673046d2e7e37583e9173712fc3744b878ef612cc1f48b868ef712cc25f877a8e2b066c38a81b50f392e665bc8236972b019465f8019004a12e40d684b300c22e5465481cf17d92e56377806719ca124c6734b75817a02e4033806316ea1152579caf3171b02e40b94b89804600640748b630dae0fa425f86d496c701940318c2300ca01840858bc48da31b4425b8b630dae0fa436a4b6387e20fb43b446d18da22d8c1f68b878e2206d43c84b6387da1baa579cb4504e62d8a368c6cd15e61b425bac3bf07c518f631e81be96cb008c00c80e896c702e40b742bf852e183415f8b498bd61b22598cd6904712bce0da86d88f5f07c411146fd832a066c37e479b8c22384a3cac6e90ef71c2c0da876c8ec715ac3b145938b4a18dc19883110013002403841bb8b2606ea3bccd5905811dd6169832b06211cfe0bc820d037519ee33d864a8c5f18bc320473d85c60d7a39bc53d0a29190e1a984e70b22190a318c1490c611c7e02d81511c411c761e082ed0a3d1c6620a8d068e2708140df435b88460d6c39f45b383b217cc2d984e68e1f2dd427347098b2e1532383c065039200ac06245398a72142a37cc5430a3d1b8e233847c8d97150c1f045db89e213cc38444018a7a0a9c27241b38a860f720cbc297058105066558cb3099a32ea094c22101c9041e214845c81cb0b3c07286f90e0e041c05a808b003600ac0e386e3028206cc0da873d025212b439b81ab032e2f4460a80c718f2023463e8091193e1b2c38380b5016602041218c9b057605242b884011949050637c80910116006c047802b1956305c65981e7192a06ac2458387196a32bc1b5872a81cb0b3c5a2814101ca0b3c37f81ef0f02025c38f808b011e30620a0c0e5087e050437f85db0122022c1c484230f1204b43bd87aa8def0a4437ac5390a291b3e148851482830b3c072843f028212ec37a87810dfe00b400d802b0f420c240d582f9032e32720a0c7810f3200b400d81410ee918760cb84848bb7039438e843f859e2d12145caf308b5050618183ad05e6333a072c0910d9e2e1c07287130e1e2d8c2ad812d0ac617540a081ef884a2a4a072c6cf170e0b3c0f781d50052006c047828b188e05ac072428b845e136c0ea828b025a1d3414e879b16b61e0a0f7cb870f2a1b3c16781ef0122022c0468a930efe138404b8c1116ca10fc20d87af1692) (ReplayFast.packedGroup 6 0x35ba154c2ab05520312311c6231d553bde216860c80fb012c03e4ef5811a024420e4ef395d60e12778c10307c63b041f04eef8206099a75dccd71d753bb628e8ad69dd708a414a8ec49dd3143c28880e09dcf2664271899a98af02d462b4ee58a860f8a739c51b0a1a0992729ce531ce53b8e1498ec49dc308cc6bc4ebd9d7a2742656ccad039e2f6276fc961006d3b1e2388ec69d13150c7444edd840208740f14d91852a36447084edb973e0fac3b441ed83aa07b276cc43b15113b4e1148ed29daf156c2ab898e9dab15642ad897292c7138426d89629aff14fc6bf4ed3852a0a1a768c0b504453b3e131863504f91be610881de88370efc37c42418482106a766c0bf044507860c281e09d97057c6bc4a2f805e28ba764c3eb07de2542763c01f0066386a738c4cd03b136f66de80369ca739c41fa8e529d8b17f411b4ec396ea2bfa760c3a906493afe1358276959f14bc5674ebd93220a4c49c4eab852a0b02689cd131d41394e47e83eb120921c642b83e910e1217642b8871075a2172669c54119ae147a651ceab1945236614a88d88c871334321481b99a6394c40d4a9d832a384210cca9d043205941f24b33852a2cca75dc5431afd336e1f588a499af08c466b477b80ca02ec3bd4cd991560fa44624cd7846600d2669c297053a20aa651c949053a23d25efccb71946073c5ef4cd199b2335c65b8cc919a62f7c66d8c91041a124c0a580a6843308640b182b692f333444bc4eb98a860f0c119851e9d6f25ec1f489589d5b3ad413b4a4d9d5a293275ac10115520f941e083249ae7150c6b94eb382020982758c5430a3a098a757ceaf133a0fa44dd4eaf87de0fac4ca4a4d93fa0fa45264ead87de0fac4f64eab852e0a544724ea9936210b44dd4ea781aa035c28f4ea582b20ada5a6cb4d1aa1291643881b514891dee03180b9056e0982363c6c70ef53a8e00c802700c2019c184834486b3347448783591a411f0e1f783f30f853a861f783f30fc11ffe3ff83f113f9121624282369cb7067472d4e9f842a0ae264bc2f9192d3a1e74386b2992f0bdc4eb459d885216725cccb9908fd11ce2398c969d3b13fc20446c18a4e1b0274dc347080d3a6626f84d711a53a5e30883ce902f067440b4e9389e210226d0c3ed0b02353c3298da096ff180c6a98e288afb2dfc2be4e39833638e2264c27109911b8e2ab86e29d1f188c1604e8d8ab2155c51446238c4608e2693c23d116735a42e348b1916222ca581c5571a4e2c0a22ac3e107c60ea422a4e8b874e2582744c3c10a3d3a1e32f84089d0b15542ab8a5e9d070e9c1b04e8187e6369a73fc26d156939f62048e7b8852139273bc3b9081118d608086349cc7007c019830296bf155c73148c387722d7a457c8c309b2136c45748c39412138446149eb89f208da3f7c9eb0fdd39d61f583ef07e61f7a4f5c3ed07e227aa739c92707d22412738c3ef11f91fbe3f783e90fc51b565cf86d49cdf149c2958529126539b614884e49cd7354c11c4e6989e21032556caad0811399e73384d909b622d2733c8d309c2285a732c195046d398e2aa8559146d39860ca8e289cbf161431082c29cbb0b8c1b24a81950213b427c8b829cb733dc6a84b9989e62e6272cc5cf0baa34fc2b184f9047138ee0ce84df1c7520360ce819b1019395e0ce819b10293956036810e96ff16042798b7e942b149c2948a14887314ac21c486b832a21aa611c3650442308a386c5970a911a262678689186919fe386867e900b06740cd88048dc7349c3714ceb8bbe33aa61dc057060d30d6271852d0af130c66188c3b092630d2728c3eb1241393e21284628d0f1a1c1e848178336205a726c5ff0b6e03b2724c2270a62140267bc6a31ad208dc27e8cf69a27155426d8d129c8f0efc0d946b98d72088a722c1950479390e29f831f07b938fe299850a9c7711945bd8e289c73089c71bce370bfe08da71bc4670b6e11fa71aca0d06c138ce1138d389c53089c11b4e27833a1554712cbbb0ac522c626b88b08bef135c2fb4c23806600846114a0d8186088a267c46b09c6133a464c2f9185517de17c84670aae16042fb8c2a9167232426f84dd1165232646484e1141922c626d84d91161308e17682e31845386e24684bb0605385e5cf870a9c2b013c04f4e0f87d6369a56ec3bf15b9382e14b8d969c1313fc1e74e0789b2135c5034e0589b2135c5074e038a521522700c5db0a8d37fe0928a889bf7066c0764b4b8aaa149c5a544f78c02177c2e9856309ee0f3a6fac53d09c9369e2ed8da69be70ba41d283608df70ee437d4df1833637b62ab846709ae37ae693847e9bcb329c6f1ca7b14d937662ae8dd89bc3384c11c822711bd377e11388e28a8f361c2a34ddb81820ae2338c67108b5376629d851e9ba72e7c3bb4dd1973e1dca3a7cb9f0e9d31f60188c7c9b9f04041f24dcd9c4e151a6e5c27d1629372629782970af537061768dae9b7f14fc25546fb8aae11ac294869d0df536ee2ad8b609a47174c33f46c79a461b1a6d6c3eb07de27a26c8cd530af505760ae8d909b4f151c3518cbf9ad2194465f4da189fe0f2a6cdc5d908bd365e2fe8d4c9b2b15546894ba58b0a16043518d3f174a1522573cae7079d2c165828bc69b1f17e411b4d8d8336361e5c386a29b0b389c6a84d7f8786147a6becaad079d359e6b38a489af7))) (q (ReplayFast.packedGroup 6 0x1d8c07885690a0e08840f28a8b071a168c1b783770b522e3a2d1c0cb0b462d52545c0cb0a46015c184836916aa042454c811481eb04ac0fd81f10ec603c4291822103ca168c07a8c3b00ae0c9c1848369155e2a0e0638b5481eb03d45414a7996aa0da453c40f583f607c409585690a46148419384c1091e17a45578b5d071a2edc196820901ea2e72541c12b155e088407881fb0b4607940638a8316a9168e08485a302292a0e0958a83155d2a1e290827d15412a0e1b4812b03f607c43b180f114f329e45d48373172129e62b485070b530d847418365018204d420c41fb964e04ac54b81fb018e0884191810903ca2d541b4852306de0ddc5918b1d05c60c2402a8ac0864714846e541fb82562a5c06380830ad6080402c85690a4614840f2832709822c9c597833706620e5c58e8b1f17a60c04252836907122c4427583a5041a16a459081470be104ae0fd8a87064604ac19383371e2e2c72095c323150e2a0c0fd81f50256026c0288b1d16262cbc6f9839716461a0e16a8a8a82570c8c0338a87150607ec0fa8b13010e01642b48523043a027c1b4865d165e0e141cb8209074a04ac0a38a6086472a1c0fd8b1f06620e4c54181f516262cbc19186831646133416b896d06d219241d8468380a2148c53c432383f607d45898b2f04122a1c58f833107262a0c043808b043a088458e803d05a62a2c591832300ca02e458884930d061d9a191c323074e2c1a545c36b083a1334324c64915460d4a191c5030a162cac1918da916310c8e02c852102a617c42cf8322950f07ec5934a8383f6032c59345e9864e15a40f281f11e6e2e441c68b53172e0cc41048b8b1e6a12946f985a9167a2e3c2f4817d1ce129f602a80ea94f30b8c78f4643809a03aa20ec36b083903d66f980f517510c8e03881091b9503d616a83730c8503c629082210646386419180f50442148c6508b15007603c40118029150a0e3c073810902e22ddc533c45701f62dca078c32301e2298e08480e681e3030419180d101a62bf42918ca1162a03d40118029005e08745848ae50a0614241328b67038e2cd40e7817901e11a6625a81c88c6f148465e4323804600a428185070442045478a80fd1e5a2a1208ac52104fa2b2207dc0cb0d3103d600e82211e7a03d408a80fd1e4103d65418221003a3cf479f80fb006200bc29185030a12087407a8323060d03d65438221043a29e400e8f3d1e7e03ec01785030a122a2c1cb80f5064712d40e482670627047c53140f5803a3cf479f80fb14ce08fc08480cd0a461484260848f064629f416983130c6e128407a432381f6008c01485030a121294135832316112a1e00e80310a460c9c1838a79066a2a1a79fc52104ee29ca79ecd331e7130ee291856b04021d8c61d4f3b96822cfc1004f398a4209f45394763806600843b14f1780a23c5a79bc5690a460c0402b838905c60c1a79ac38d154a2e2c6f984eb06de2e3a799c01306213c2e06e813491b30a5c46c473d900a2112025c04b1a15103e1be840f0e79382600f8033060d1cbe7048d4e848315642ad872e816f157c05b80b30122023412046238452188a781c55b1cbd38e66ea8f028f931f247084235806600c411a498789ae38e21e2c031078a261c78584169e6315742b74f2f889a19a2796c3e107520f8a795c15915ad3ca6015808f0036022c3b180e49d7f140c284852116120b3c5d68ebe9e4f0f5c1a2486b8a56379c714480d901a21ac4604f2589fa08da791c19b0c313c86281850707c52b8626f8ae09e3f0dfc1844f1d81963bea371c4d70dc53c6e228850a9d6f3b2475b4d0d9a1a28fa78ccd0d13c93c5e29182e69e2b140c28380ff02b60f82388c5030a0e1c422a0c54104d52d360cd8b4c88230bac2088dae95c306745cc4a9595c22a52789c19b17313aee75d80349cb714ec22984e48ce306d4338462f8a4e137c72d42fb85aa0d4c31782fa99d30a7411782849397040409141bd841606f2478c9cb128a0a7447840078742001a3c7c531036a1e3a30fcce90526187a749c42d19e2197c74985789e23066c0ca888c8ee313343b84e0d807601c212dc1cd0392096c0c4473d874e1cf216ece0d05b93c3e01c80709e1b08bc1434f0b82c204d22bec5550af9085e0c38217038d011e02380e899ef141459f848c887b10f42314b9999ee13bc5cc4cf799ee152220ec39107610bb628c8419083a0bb47414f098a3a14441f04f0787860f8a304c52f0c121832702ce0514a6137450b4da982b236a2782c4a50d4d3c0e1cc82d7062103e60a880f89cf70a4473d4c598b4a01c261fc5c9027d2d263018b491d552bce13b8cc88f630a4c3cbc229050d19c6117824885772bfc21485250dd60aec1f586708f2304240b742bb95e614d42a1853b0a7e1e9438d87b1017602e403380650e8a0aec709829d0bf230fc62c8cf109262c323b4c53b00ce018c1df844d07cd1cc62ad82290a011bae37587310f2e2e7c25f87688f1f08bc14982488e632e7c3b484bb0f1e3c0c3c885290a921a8c6b486d10e613c0e5cf84b50ed13c0628e83e2827b05e409e81b88b270e4c2c94eff8aba2db276cc4211db13b5e2aa8ed6899314dc2644efd9a6200da316c20f0c59371602d8dc4972b016c5ca4efb866e00f40384ef99ad6384a6a0cd6f1a82384a6a3c4470a150aae1dc83cb1a8e) (q (ReplayFast.packedGroup 6 0x2fe41028bfb040600bc0f141bb82a606ec12b8bfe825705440a6815317e62fd45ff812b021216aa095c03d08b204aa039c05908b20e542e185f10c8e189c03983691a0e0ffc0e9418795222a3c1638c0b18121164606818717f6082404383970b8600cc00f8595064a3c14193834118022f0402c86491a620efc0c483db17e62c040a88d8b1df519261cb8c0500d201cc26682d50c9116566068bfb0412021c2e183a506363014266842f1a162f02217c459072e016419d89e90cae1afc4fd89df076a10bc2ca4691899a2fea31ec397180d15ce1cb820f1bad0c5602e8bfb010e167c2f88bfd04bf2ffc0a784cb17e501ce2e18c0500d20e441d7405f86620e8402f815302a22ffc5f98073091e097a039c331074201cc12fc5c31812116418a407389262fe412f8ca480bf0cc42e183a100be082404380f30be216e4250859f0c761a442b9849317f22cfc6528bf7047e00ec039863d17e63ccc07c4573810e08241d0805f0b8615ca348c05f0b8616e431d87748c5b2d040e48bfb02ee17a61048e70837b090c64c81bc80d7301c035839502b6302a035cc070b8601ac5fc81470092055c0aa815917822fcc5fa8af117fe0214105824312de37122e1c0cb04a915461948690862b2ac418a418f831e078a12ac049178101ae0ab804900d5059e12a8bfe81ef12940e4406b97e62f044b7815917fe056c605815517ea02fc03581c9038e123c11f8c0d0aa2170c2c8862c80d705645ff815517ea01ac0c38bfb05021edc0b3882b028a172431282c280d701245e0896f028e02fc5e0806b165a07245a081cd17ee2fec11f861b181a021c1048bf3180e1a64065815515e23712035c06b02ae2fca035cc0d094a300c1d08bc100d62ff43b184b304ed01ae6018c0d091e051c11f80f70b8a18ec18a831700d6003c0098dc5041e08242f48bfe92df055c5804933801e2fec18b848f168123c611f81c68bd317a45fd4775891e3a5231ec213167e073430d8bf68c530e4c3258dd50ee901263148c0300923032314c3410c5100460a7805b0486002c6eb8dc31bfa00440df400b8016003431e47ef93f20fa4524469995222a3c1c9839518060b1c6054207810e081c6eb461b839e2ff412c8bf880931fbc5f9861b0d8630041d08c090eea18e46cc804900fe34cc5fb801f11e2084c34c48f197f208342498179037e2ff412182cf17fe21fe0ac816c8fdf045c0ab816d0ec70b3c5fe47118aee10da33dc0cb00e518a603f861b82422ff22d7c5af07f916ce1978c088a1f09645fe42eb841216ca093c211044614740f88e2d17f22fdc28c850f03c60bac06083a5074e303460184ab1816142c24982b717fe15dc21e887f1d6209ac0e7812717810bae17583bf1b5d10461d384108bd3085c12ac25517f9177619880068b5732345fe45a983762ff2150cbc1066630220ddc2a1023203645fa814b03762ffa169c49305a60e8418b45a3958e1e5a2d0c5a117ce0cc467145a186520cb45f640f58aae03d22cdce750fdd16264a584eb855626ca21ec8f113160a4c499441d925e2714149898487ab0c4c477829d12850c4e14b829511bd0b664788297052a2382163c3d307aa0622141cca31d7907ee4de83eb13a106861df83e082570e5407d411599ae2b5a07ac5590ab625ba078c27b18c101a60348c6906e6301a034c37706d63012023c3ed14910106065867b08390026110800900823ce4189800914e6010629082210082048413e4041959203c408e804680130884290806904ee09f4084804103ea022c00480f103ca047c08c80f502d215a45628abb022a2af46bc843d0e223afa08ac17b047e15442de85c31bba3664314811481eb01a4290822104fa046408f8277047e01040fa800903ca2b6c5628abb02f603d208acacd04aa0b6456140f5858e33840a38159157a2c3c56685bd1bba18a2034c04101e2088432181150212010404580090076087411080690506055c5bb838f14ce05c2034c0f10082190c0348122808308840208aa1151e148470c40418256032c07a80090076068403885a10b5607945aa804106d20dbc0fd82210a4238640d080f503ca04ac0658b5506de0da4004803b00e216842d5804101e215a42838ad115aa0b8c2d441fb8a462dac5b782e30612015456441a184420424073811482571484110812b021209f45b9412b81ea03c40f28ad901d6008402a8aaf018e29e207ac0090a4614840f283270982123c07a8aaf176e04ac5a184a5173a0ccc5d9412b818e0c9c01d8523039e05e439f85dd1b6e16ac2c4859f09d60684725836905ea042418080e715a103d62908523064e1304004822101960cec19880f5025607ec084827d16ed07ee29085230982392c5a384a5174104ae19d8337064e148c0f285a10b5613ac1b48301172503d62478a87156e2a9c08484a51536073c7258d9d0e7d00262918521025607ec07a8009064e0cdc2f484c0801303d4065812b03f607c43b185230b36087411085a3150e04245458009154a3bec2d385ad07620e3c1ca839315662f4c5834009825607ec0f8876301ea168c1108a8715160424065852300ae06b40c18a9b156e0e5c32e83b1154e192c2498dd51bf2002430d4a8b8a460da4545805706112a2e1b4810901962a941b58efb1556167c6d88ab71be60e5c3488aa68b4703d409581fb03e2) (ReplayFast.packedGroup 6 0x2365fd80870b8601245e08059042a30345ff825f0ae5017e60684cd0de10106603800700ce01245e0806b164206ac1d28c01180a00f601e83370081001e0038c03000601245e0806b180e170c198839300be30147488dd50c9602345fd808f175a2fe41d88c0d04f6083407c81ab039e2fda046cc03000601245e08c0700be301474886391b32036c0468bf9040a1c4c06780a7047e16a45f9408d9806000c0248bc1180e017c6028e910c662a8c003806b175a30340468209099a0b6c5fa80a702621d0a06dc05f180a300c0248bc1180e0cc4003806b01b62fe41098707175a12d43b88c0c81b7000c0248bc11d2218cc6ee817d040a029c5fe8c0d04be17a410a8e3c819f0e4c0248bc10b8601645fe82c517fe097c12182071bfa1c4a02fc00700d602445d68bf9180e300c0248bc1181a083407c81cf17ee017c110867d1a79017e0248bc1181a301c10680f9039e2fdc5488a8f00e62fec02f8c0b019e15bc0fc81a91b02122c1c68e82819f01245e0820d01f2073c5fb807317f6017c6058bfd0726170c001840f18021d9c2658b0080e708443d740079806000c0248bc115222a3c1c780730ada036c0798c0d180e033c5fc85051e76037c251812b180a0e9c605805f17f6049c003851e825701245e083310b8601ac7488dd50c960ed422b8170819f07941c780491782083407c81cf17ee07c45fd805f02fa033a07cc0491782170c2ee40f38442036a06fc2171616080206dc763141901ce6018a91151e036c0398a0c81b70794001838f00922f045488a8f181a301c2b781f303f22fec5fb817b00be033e1758c0b099a074a039c2cb17f9000e6038763181a000c5fc84931806123c0398aeb180a0e740338049178201ac2e180cf04222c8411183a903e2302c5fb81cf0076302406cc33b08b21a5c33d40cf8b8630340018bf90926300c247807315d63014044820d00922f045fd84cd019e30041708ec1181610bc60440cf873a0cdc3414073864e000c5fc8763181a08340358067067a301c60080cf164203645fd8c0b010e01ca06cc06b00ce2c845fd8049178200f460385c300062fe41cb80d9012203141eb821516020c5403840d9980e0e5c2e18049178201ac60280690c920b54266845706a619040b98df902123bea067c3a9074a302c602808900e70cf46008c09064e01245e0812b00e5000e603848f16822fec0358c0d0412021c109870701b2300c0248bc1167e2fdc01d81c902ee0e3c02c80030b860cc402f8c0b074e301416b84cd019e28340f2862d0bda17cc6ee81350aea06047188bf5025e0b6a067c04917822cfc5fb803b042607240bb8ca500b22a44547822101b6186c5f98bfd019e096c09b8bf481b7215440984bb10ed03661098011180d03360c481c880fb0e4c194866a8023061c07b400b84261c1a003c25117f9000e01880031806036c5fa8007071e0e7c1cc8c0b180a10546d74007981a001c06c800b1816008c603807d17e603345fc80f302ce000c601849300222ffc0148049160e0b242d98bc1074e283458d81cf180a18e45fb859103e21a442734007980e000c60180cd17f203cc0b38049000d03660668bf90006300c03e8bf302ce03cc6068493002208545ff40cd8426036c5fa80df006200740118029005e2a4454781c70392127c669400b805e002c5fc80d9043623c40058bf900fa2fcc0a88167019a03cc6e180871c5a2fea06ccbff0006300c066807d17e6036407c85c50c76371c0058bf902a2016c0b380f31b86081c49940d980162fe411f807d000610a406d8bf501be00bc5e581ca8017000c6018c0d092604cc03e8bf302a2059c03581dd014a002c008823f01b104ce03e8bf3019a084410a8bfb17fe090c09980f883bb03cc0018c03181a124c03e8bf302a2059c066806b00222bbc5ff8bfd02120b140b640db80fa049477480031e0d03665ff80db17f9000e03e8bf301b2000c5fc8bfd04862ffc11f806b042a036e16282b080071294603803101b60c94193807d17e6170c0ee8c0b041e2f045808003015e05245fa833d18023bec2d385ad07620da438c80688007083c5e085c3000609561cb8c0c841f00c406d825683bb170c03e8bf302a20e5412a80038062036c192832700fa2fcc0b380cd03ba37dc57784a1000631620eec07d1601036e03e8bf302ce03341c783a9074a302c6028c0702a202242e18aef00922c045e040d980fa2fcc0b380cd01b20e3c1d483a51816301460381510112170c6e140d981b201f45f9805b02ce033406d821504222ffc5fd814f010e09a40798dd68267367c38940db804600a403580c481b318f4606407d981a01f41098bf900ba083c06c8bf5010a059c09980db01e638c2099c0d917ea01f410a8bff04222fec140821317f205f410780c302ce03340188ddd1b6a077409984cd07fe36bc602425786820c92107c07d018603645fa80230052052c10740078b66001c5e0420f96122ffa03ec07d17fe1a545fe41d3874e301203ec07d01e7170c603407d981a03645fa814b03a62fe402e808502ce036c0798dd70b1a375407e820f18060b4c58d8c01064e01f4150420f81b22fd40a583d7181630242bb8437180d036e06d80d907460e846058d351805074e28781d28407129c254851e83a700bc0e3416783a6080c01781c703a63034107816683a7))))) (q (q (q (ReplayFast.packedGroup 6 0x90e0cd824285170a5441c41998ada060425f835b04be14d41df832507ba0f8c214841316ae0d1c76b819906c23b5c359856319e2177c1a9816705161a2425c89c08517384c4a24199868e0a2c1b4819907310a66264817483333b5c2c285630b0e353c72c857d0cde1b142ef85d309fe13cc1148299053615e411e83cb033225e41f4845d0e4e01bc0a243999dae0d862c38d4f0ba613fc11483cb12b60fa44be428b9dae0d8442c887307d20a2a1b0c3610d122d8441c436196c220da1a9c847109a30d442442d587d6257202fc05f08760b1e174856d058e0b5219ac2f700d50ca67078a0a85db15b4176848c840715ac2b3820304d5017e02f83bf0ada2a2420986ca85d315b413d42e59abe26e2098ce0f1321017e14681310652017c174856d04f6060425c84bb044e08e42ef82e50d5a26445268cec85d315b40c084b9097625247578da680bf0ca4098828d0ada0cd41a9829d05d210a402f8e1286bb10a4077860886a715b413d8181097212ec4e88a4d1b4d0cd61948131051a15b413d82b305260ba4214843b169212ec25c8a4d15e50ba61df8a89082e0494209861907c2346c1f2819305d20e94696833d09190ca60988329066a383c25c88e4866b04c4194856d04f60cd470784b912710cd614681310652115c31184b9097623d47298da6860f244c18388ea865315b40c084b9124e0a066d384bb1ca5060621d846282630a0409881810652135c31188e28653188c46f43158876393a0c0c1311c160a02098c2810ada09ec1df828d026210642148315044e0ca426b8947053a0602194c22705ae0606735860c82630a04098828d03020c5647784d711e5060614681811286135c4a34181882604942b6825f077e0a7430b85e30d921834214841703020f9419e81fd07190a062b6828d04f60a0416dc9c509ae273a140c56d04f60a3414084d705ae365c49742818ada09ec4c78315126d09ee1df844d04f63272098c28d02620a0416d84d7134a3cbc4b38913062b089c1498e8e85030a34098856d050223ac49e8227053a08e42fc8cf11bde183430b84291bfd0a060988281060f188c46d428185020bae21482be85cb0a5c2fe42db9e5e284216ac3bf1dea112c2278a8483030efc0c08a88846b14441f14131826212e4098823505b60b5425d843b1d6d0b6e11a813109b20b6c16a84bb08761fba16dc28d05aa10a421d844d09763abc5d58a4c85ab0efc2b68a89082e104c1f283e105d20e9425d8d2c85630e8c17542359b4e13644c682b109b208d44fc42b1897604c2142c6110475094e14a86c0846b0bcc035413189ba13641b4856d0ad6159c142843b089604c45ab82d507b20d84158871d168a094c11a42d787aa107216ac4dd050a10ec2b6813116ae13641b483bf1be60ac429a83e285a727c470789e4858f0aec5ba413182620a12158ca3d1c1e294a098c3bf0896113c2b6843b089a323c09880231dea2a12150cc3f0c290a161b48281877e15b45448417082637cc1f2427b8a7609a620983e084cf25d47078982831f144428485170a3a063a132cf0d050a19946cf8bae84bf0d741e241ed89b607b212bc3930aa109560638f0e84a308546d442498a763c6a121c4d71c6d085e26e8b02841f157c20d420984262c1a039c0730b420ccc197832b17c901ce039820906720cd45f4420999ba0cec5f1407380e6337a103c2f907d62a520f9c3f90e290776298867080fb18ec03e4191838606420e9c12d1d0d071e7158eaa80e701cc672405186020c1c0288d1c837711fc5bc8e10835704b451c4189824201fa0c3c47503c5060620983de82f728bc02940cd84ca099c10d80cc82f335641244177853a226a0b3c19b02cd05ce2268ca882cf160c2b185b70bbe3c9423f41658bd63aaa09bc5291bd104ce36285fb0cc23a741434131826a04ec0b08416825f0144172412b85260a744cf41278b0213d423e40f989ba136452a404d809a027a079c19b01b608f206fc1650de902be06f80af0a52287c37a80df10c2037c2948a1f01f203cc29580df122a02bc15787830dd6149426f88b71e362a1207cc0df0a52287c78980f3895a287206fc657015d036e5bc8480819f0f0419083e2815f149c2948a33146e12b42938a2d0a4e21a426b84f3033638da053cc53184a042c5e3408d97de2fc42bb8be080e7168419b8bea80d71e6c1e8405f9aa61832024c51b0a1a098a020c2bb1d8500461bf8e5c800f034c6bc4003800e301c0018bf9042612940084003980e0954606800300822fec1028c070b8601245e08059011a021c6eb8dfd0e2616e42d88073000e019c035805f180a0244062821517fe090c5f983d718121c44605405f800601045fd8205180e170c0248bc100b2017c046c07300822fec0be8bfd000e019c001806b015e097c10a82c5018a088c0488c0d03ca301426682ea80e701045fd820500922f045fe8c070b86001c0018059071e0ea41d28c0b180a303402f81bb02a22fca02fc4cd010e1c3a020c049178201045fe81cf17ee0b3c0394041980e170c0038067000601ac5fe805f164201041c783a9074a2fdc6058c05181a05e4044873f041a3664053862a80bf2ff460385c3000e019c0018049178201640358bfb010e08145d78dfd1b32023402f80c5071e0ea47108c0b014f06ec38f8bf280bf2fec048805f1809) (q (ReplayFast.packedGroup 6 0x276a174c2291da60a1c14886f514950b1e6dd8269801606f6707810d9b4e3b2425a84bb12ee25d44198d8d1c050266087810d027e051422f80cb007618c41bc8098835723644ad414b89ca1764214845a822b0fac6a54075876e0c3456f405b8cde18841608e7b08b5002e005814b022a0a4c117865700b6017c03a82390bf237bc78686230355048e2ef86ad1aa904560a5805b0cae002c03a8e0b132101d621c800b80be002c0a5805b00ea195c4738d8511c901d632b86230229016e005805f0a6a01d402d864d11ce04566a0891e80b701d4005814b00be0a3402d82e90d360454434812d158e1ec208ac293096612e408a86070f1e28cc528812d1e4504561178b3080b701d402d8361088612e425f898512b620f40cd8e290bfe179c2df81150966262a08ac531036a119424c833303a101d62b680750852118a03ac14b057e002c0a58075052a206414a84bf11b212cc25c88e10482237a03ac00b0296017c13488dd077215f46ae8cf10cbe15fc20384c311c5002e02d800b096601d402f856d08c60b1c091805f00ea0b1c2b686b508c60a3422281bd0882045454242c780ea09a6311814a8017002c080856b020a15b413440eb86f62a0a005c361088a0a340b680eb02d215b42318441001503ae26480eb00ea150c0a5845700be0d84221825104d608940968623073e06aa075c54301d60f941f184450886110428e8251001609aa075c05f06c211146c984430742019c03a814b058e03ac1288a85185a0a540de43a18ada35d20decd410f19048e2148443024606f43f6412387e6350451c407580be15b402d80750992118c2218b5f085212fc25c84b302461edc3e987d10f9a090623282f701e5048e1f8894f12aa20b44a983b908ca059c0cd80f309ba08f4178894d0bf21ac432f8e9a80eb017c03a82410e922e943a184d903de1caa03ac361088601d41468123022a05b2091c36100ea1104542407580ea0a340b4827c80eb01d422281051e123caa03ac28d02da150c146816902020c1c1d0851d1e120f8c221844101d6031403a8122860f00640118061060d0e8655a8d730436195c15b439f815e1ff21cecec117110e6608c815702d9052e0a583618ada118a0a5c05b00be0a34214814b06c21f641f983f1136212fc4c94361837a1f2c1f983f105da2522101c12d04050c660e28eb284a70ee4101c4091572198a0a5c4430852017c1468203051a052c084842900be094c18c8b45023e04640908361127e08241dc85f90c02197c2e485d3080e05141e7834701260dcc68e893c86c30a3402f805b088a0ba46c9842908ae0d840de88ec86c30a746168c5b184e2f24332833b0b5e171218cc949136223d4096813f14f6185a129c28d1aa21a8c6b48d830413353446b41c18a8a09da0a5c05f088610a414684c90382080c128814a8407252c0de89b2838325240de89b0829715b42228443088203ac14681150202150c02f8d93085215ac2b3814b018a08241ac809b04a60e1418c83d305c2335c10186350a3e03840e08a8d08ed0c6608085430ad6159c5c483e31d7214741e08635038200d2129c4111a620f8a104c05f051a360c49f893d15ea251a0a5cd830e49051e15589b0822b04042a1806500ce02ec1f182b70a3a18d203ac07500420c6468540758202045403a8ec1038a0944130405b828e052c2b6846308821ad4075805a822b02d466b811481d70a3408f877b04a2047c080856b0ace39cc7598eb901d6006c104405b828e052c02f856d0d6a05a46c98101021230bc6148c6d010a05243328dc704a20404614805b18ba094c5e7812118a5094e06583608297051c02f81691b26042414682e904a62d1408f8119024230bc5e78c5d185231b4042814b00b2032c3328dc706c315cc63a405780ae122c32e425382d20ba42b6846308521ad46c9825306c2235c5dc894886c30d8447388e50a4e37321b0c2bf17722642129c36104a60a4c62a8c93169206aa129c36104a6247c0dec12d0379094e1298295123a04b4649436186c223dc47a852717010d861b0811f09d60a7462e43619922332414e812d13650c1e075812285d32bb433641819a6e29f208ac5431b7204520a3c2e9051a051c0b6815901ce3174639857718e9051e22b805f051a0ba40c0816d028e055c0ac8e5b07ca039c2c48c2f18ba30a4639830712e6100c6988c6a860f0a4c0968631178a10ca174c445058f15b42b582698ace311a0dec13f0b9e172c69f865f15590666087806d10cd06062b6856b0ace0554623405f8ada060402f41078ab60a4c67f405f80be15b41df82c70831017e02f81bd1b2a041c1748199026225f20ccc12500be06620dec125020e0ba402f81bd132206662ad8198837b049402f8555033330fc2c34099921a02620a7c14f0379041e0cc82e9020d066629a83bf1db210ec1344107851a017c0cc810685db12fc49d41078ada36ec1df81070b06161c6a785b70ba613f439782ed09920c1c4ae88c905e625d425e8950860f353c27f85870ba60f2c6d083e9097e1f32083ce590aaa13e44b3897d047204fc30084f7028a04942ec8377020e1062176ce590ac6161c6a785df0ba6089c11e872f060e04fc0c982f105f204941768de086b72684179899483330a3402f81e50331033628d80cc86a73c2c69d8134833312cc0cc429b8452) (ReplayFast.packedGroup 6 0x1bf456082cb1865093e03b828d056a006401287a90add07060b58076826f01945b18c44817712fc36a407798220d6c12782b900ee09c405d86f30dda1bbc701852908ca1a84370855b045214041db82fe817701dc15c8271026e0d6c05d879e826f070403b813700ca018c294854305fe147413582910e1902ee05d81c186b6093c15c807704e21e743d281c10d4635a43688738817701dc05d82b904e2019c030836104ce0dc6178834486c31a042db85df0d521b44701874486b712ec05d41c180ce018c2a68d510f4e0f9422181c0849f12d405d41c187d61baa05dcb9f0dd202ec0cd876b095a01dc15c82711ba22e7c09b876d0a521c3415c8b9f00ee0704394824f026e0a5439b8776838301dc5cf813700ca018c0e0829104d614f43bb82950e51070615c807704e237445cf81370eda165c70140bb857201dc1388b9f017612b43b58ded0edd02ee5cf8dd10eda361c70140778176088c5cf80770e1607043b98b9f0dd20ae42a78137173e019c03180270032002c5c48aff07c610a4339844319ea1ddc5bf81930336386c3b5420789ba081a183c4bb1d4501de03b82b88383070415c42ff80ce018c77242b98572305403182ff060e1b6a17fcaff0852019c0318b891c1e1bac221830700ce0194011801901d21b746278c3d05fe1b6424986c685f7018c18342b9857234443bd42b9826e02ec05c84bf1a220ae417d84b306b60a5c6e9435b973e01943b68a7f0dd10bee25f8e16826f1d3c25a875905f61d7c25d86e50eaa04dc114872085ff019c0328dbe85f712fc3a742ed89ee08e427c84ff15cd0aa61578e5a85430aa43814285850a0f4214cc0830112304a143ce891d75035e06b805284d30efc5a2853508760e641f0420580a629f424641d9870625b20bec17d040a0762133c46503361202129c39d1a3508261f78cda83f734ac3324147903e0fac41341318712048662483848133026450784e11195026626f84dd1169024e74c88cb09b6294a02fc19b1c9a1b42021c2ad0de9002e005826900be0484021897b1a82288a021c26900be048404c80431df225c2021c3b9008604b42ac8269024215b409886010bbe17242e98563028a0f3c04982f106f60e344b241318132010c0968269024220ec005805f1a9a08f447281930336099c09886590bd60b0a098c3b90e660f3c3eb82f1020212345c48d1b131a34c42148cfd140a2592021c09904d2017c090813f0b9e172c2ea85c91a7e194c32f8def0c4a35341608291028e156473b88c30ac610a402188e51bea04c2021ce11008629c20a3ce1312e1048604c800b051a051c090417982f20b020a3cd411ad635340ba823d099220640cd84b91bc104860a3809900be002c146817509922d1409081fb1c2635a431082c1052612fc47d41fb897e253a090c11f07d204845e781fb1af623720fdc3e91c2601ac30083371b35051e02f800b050e02641468147143e25a44308e130bf218143c782991229051e6a089771066051c25c8974828f119407982f7097e254204cc28704d2002c02f828d0ada02644a089a9137626dc0968147136a12f470983b90bf2180432f85c90ba629a40a183cf068e024c178838b06b5051e2328843033638442ff85b7097e120417b89948133017c146828704d202644d889ad127e051c4d5884108ca066c70885ff0b6e12fc24082f71325051e04c805f051a09a425c89b081330a3404c83e9028e3504176414784d2002c02f828d129204b41508797052207ec2a1814683f70a341348949025a0a843cb82910016017c65181fb0a76051e17d825281330794146805f04d20bfc2e3866f041208fc04c84c9028e252204cc5591a9619642e985d50bbe161c709823d01321f2a104c2ab04120ca63088d4a85ff19446a542fb88523aa427289d0850f0a3413484b305fe252402f89b1025a002c4dd828713a20bec14689490ab629dc2c386b30bae3a4c54f84cd13990a1e146826909660bfc4a4805f136204b4114855b05f61acc6f786f7050d0bee4e684d7095a270a021c3b91a9639dc53483cf07d210ac263837108f6010c17d42ff801609a402f84b3065225ec4b883610c4219bc17f897102622b8c1f484b512b10d861dc85591ad219442c2823d1a960f3c1f4847b12b212c44c143299c2618046b485c90c4204fc0968eab1472384c6b4862105ff1bdc16042e99c2622cc172c3f71ca90b1e29d82e11e360c92134c2c704d208a42ad800b00be384c2fc865f1bde0b946c187fd09e21494057812d1a9e0a1c5388409081a0a4421484c709ca292a172ce130bbe1ab467742c79c1e002c14682c705ca2654146800b04d212c44db852904521ff2172c2c7001609a402f8e130bbe1ab4172812d13b612c47018a1e85cb0b94134822900be0e7a172c2691c2617e46f78229050e0a447698a710c02172432f82c70ab6002c6a7814301260ba4172837514d10ba64f6853b09ca10a420584c713d10b961348e130bf237bc114828705223b4c32f800b05ca0ca41dc853b1cf90b962b682ff07160d1c73487fc858f09a4114800b00be0a3416389b5143a04b470985f90cbe37bc14387b11da60a444908a410a8613942148e76858f002c14682c705ca09a4005805f1c2618042ef85c90d5a380c1748d6f143d0ba61348e130bf237bc16384d70016017c174812d096a))) (q (ReplayFast.packedGroup 6 0x87c0e482c91d6503d60b58d370d760b3c16482cd1cc60bc437c80a3089e08fc291821f04be012c0e480f51cba0f241b68d0108023304664830703ce2f7c0ed8c90832308c40c8430787a6149c18343d39dae36945c083d288bb383c42844538202094a1e4c5271ac21a8c32883c888a3166c0c0826d1395113e21c8da707de12ec0138ba511f21364481444b9d2e3532215c5490d4635a473284f91b4901be106806e881f3534443412b881e04aa1e4ca6f08560f2445684d9117911261f783f30fc90dce1f78372888f137426f888887ef137426f880887a70f4c4b183f68887203c270885a887b32b464d443788463cc2219c6cf0e99081e4198207105d10be1718e348857138426d83c91405107e1f68a3e82bf364c0af816109c90de6294852b06f10d7e1af83c6883b030c6ed42ef8a3a0bba20dcf1907de3432207c3ef05050b4e17982f7141d075637f81d50e91097e2af82d2816f097c21180b7006906b6737854881e314fc0d684aa80d301a40788c5e881711c424641e7992a305c0f38caa87b30f645ee832f17b50f661998bb485df146c17743c583aa0f12142c54302020a121acc3591c9d051e21c814711e60f6432b89371aa21ab42f58eab11c50f6621c8147074b383c4924147828e10e41d2802107b2102a06cc39501b10e961d281470a4615140058277081e0c546798e4f00f60d6425d8044881f10e42ab840f174a136447c841387de369a207c4bb074b10e42ab83a5174a135c4978d8311bd0e9632b81468503384446e4147828e10e42a28280828f10e42ab8545074a394426b8167028d0e9621c85570a9a1a8c2c284d70749103611486fa8817155c5d241278a921a8c3528679024d10262ad8b84880f13ec1e74021862a00821fcc3b91c910fde26c889280e3032c03843d58aae0f521f3c2f10dc50f7e2148e4e87b7066c714421b839a086c381424f88a6093a1ecc4db09b222221eac4db0b090f4e4b1889884a711b4129425d8a22097212fc42304bd0f1e02089f28533021414c41d38ab6074a1e2c55709a104f602e813c81b3032c06c43b58ab62dc2104c20919b10ec65658d4e8753089c34343a59c1e24821d1ce0f14790e862298668873b381c51e42d985b210f21ccc3f30fed0e261f987f886f70fac523437987d6248a1bac375111a135c447437589b6137c49540fd81fa094a1b9c37311461364454437389b613844ea43718bf2181469c436b903615ea1b0c52b044e0fcc5c1435f85e628421adcee104d50bee1e182fa86a70ab439b42a18d7e37cc15043078a52234217fc3eb115d0bee2a18ef084a711bc12940c1818205c2157c53d055e112427241b395d606ca169c4210add0b2e54e88628577383c460425d8a3a09741f342b980160802097c385025e0e2215ac0091d99014602886b0854310ec72342878aaa155c52a4133853a3bdc216812d02650a1621d81a083570fcc5c0412b835623a40d5812b127506ae0d5829311b2241a032c44700c909ee14882738a7629d2137c0c102d9093e2288076846b08d4127836f06d6306a127cccd06ee307211acc1f19aa0dcc66741c19d96396c6bc41a78492069a00cc019050d06b600c8472834f0064150413780322a3209ac01919ad04c600c8b068217006458440c580322a1205ec01914c102ee00c8d3c80ef00640624035803200d2020c077008214cc290855d017a108c1df844d19f214e405d841f1be6327a05ec27b00ed02ee0af8135078e0d4a020c077008202e6211827a808301dc08582d3089a14e401380bd0b021a9405c80410dc627e205cc02701722e1405d40b99ae2274c05c89e6821701dc071c42104f502f626e84d713a902ee2cd81731ca502e617c820709de13c433f8c2a813f066c23282271c92363a03bc02700ee35044ee884f03362dc426b89de80ef254c416819b1bda255a032c01903de112454240639c1e276a030c02716c100862128e4f06b2027409880211a41000e10280028083325c4f840278ab6155c4ab40259ac6117a011c2c910fd00660208b9f173601045cf80270f16009c032801900ee0104380802301d200940318061096e12f43ce819b178630840858c38804f027c0208b45091e12fc013409f80ca006403b80410e02008c074813680cb010403b87010175009e5cf8077008209bc3ca4025808219cc0128019008206b42578b9f004e12f43b640278082009400c81ad097a006403b804101c6069c212809f04e62d9400180bd004e10841af8b9f04de02e40c980650dd21c2c3b28227036a0a141b98c4081c72d1402040b9808219cc03b80410046006401281c104e606b407180b9008212bc5cf80771aca2d8c25e87948383070403180610046006407180a70173010400c8025035a12f436a404180821bcc02080b91d021b3205cc07702d60ae2033c51d046901060208dd11d02010436a807702d6010476d8da680830ad4020876905761e1c05c86010ba60ee4033806106e20f3a05cc0b900ee093c13682bb1a9a1c6a15dc2b50573383c375424f849e0ad436d86d71b4d093e15a82bb021202e413c824f0dd60fb4707874505561e1a127c2b50ed22dd412740b9856a02e43c882b50dd60bec70786da849f019c0318adc834f0064012824f034d0ad603b8221056a109418342b58032070401180e3004a069c03b82b50976) (q (ReplayFast.packedGroup 6 0x13465b800108ae032c19d836906fe07c41d7401381a2190a000c0fd195e32d403c82dd18f600041c9833d1961000607e8caf00aa004c658800102920c0a038c36f182d004e07e8caf067a01e2000ccb7196a01e419382fd0002004c2cf813900e22f52009cdb10b760c440098df681fb32d407e8cb9072a32dc22c82fd022231ec0a081511902091c0aa83ff02de10c408e866717aa37e478e4141996a044463d807905fa199407584a11962169478e834117a90446088815702dd03f609c807905e203f463d8cb505fa2f5478e859f0b7617bc100834c81fb044c79340eb83f6095a06bc36906ee013460b40d5844e0dc46a64079828232bc65b807917aa0ce406a8041168a106c2cd80d704a23aca06bc2a110ae066c1ba8c9481ab2d1465b8b3706aa0354104817b1b1232540f58c1681ab05046578cb700f22f5419c8b450b360bf40f282211d5e035424680fd0c8603ac60b40d5996e2d142cd8b35032608f42fc860500a6035c06a83a501fa37647298e3314990d562cd8d4f1a3e08946b98e528283050453e430399ce3202173c2550c86305a0a0c14119620bf406880d318f6320433284a106a20bf42c98cb48283015459a8b3905ce0b8418183690722320453e802f01aa034463d814108da35fa0a0c2e105fa2bac1928ec11966030c1c78cb90cca100c2de8aa306aa078c0a0439180aa339a1a8c07917a90d363328c8085fb298c61e42dd80aa345a087c5c7021d080612383ff082a0d4465941f1872232ca0f6c5331c7e1a4c28a414d83da2d3c2fa406f82e6356c2cd403f86a601da002c20103e20804716851306d2079424682fd0d860b741a6834f00ba07d418e836d007e00141d58405029a01ba100c5130ace157c2548201091a00440bf44a98aca122c6d1838c894b262452c84a9142613642528f03139112a62548a5d1a8202e451844a9894a188c4e444a79dbe15ba203c5d3080d129652c84a50442233a252c98909b60ed40ca887c894712e4020449f8c46265a070c5190a36038223ec0e718a511ee72287be88ef395c43c8195119511d653d814287db158c6758da480b70fb465f805a88e719446b4825d0b09077614e81dc88e313642674455834a068c01a417782ee2242229c4bb08a306bc361848c888f27d44fe84e313f1110e402873d032a227a217ca31123a06d4433442b8a4633ca204c15902b633e2200cc4f178e0cb462641d583aa1eaa1fbc84b110a20ec43e8815166622021e9c471034612321d2c5430749094e29186af0abe094a17dc2fb1a86352a1e2c4db07890c1e26f8e2683a710a40e942a5854a0c1a1e4c19d03361ed21d2c2331ddd0e7638e836486f3056c22a43759942014a07cc1a901f10bee09688c28543051c17d82a106f20dd435143798a9a15246d684b506f10dd61508d691a9a0e92150c2a10872195c49b42a1844235443518d690aaa161423c8d4d06e90a1e2aa855910d108be1488df4824f0a8401b8127045e383c503422f845e0a8401b8127073a284429e82af0efa0d4c143439d81f200dc09382a1134600dc6a881c712bd0a861508191024e00dc1ce42a181f2051c093803707920a847468ba48793049c01b84d90792195c52a43c989b20dce6c1898085ab002c147427f85f20f3a093c12704fe0b5417dc4d703210b567078a0884ff08bc093827f0322135c50c877f06a614f415782879a8e01da13fcd510d4619446b482659b2a097611e847b1af9049e26e82f9024d08be07c8146824f049c27784ed04fd081e59d814483232e9427684f90ff9058e01882fa824711d40c84103845e099207ec46d01f903e611080f9054e081c01b81230206058a091c1231e25058e570880308122002091c1630246111a103c0f9054e00dc1038103106a10244104207806e081c295890b111a3c4446f84e10769081e01b88b11b4a10ac2ad889681f303e4103825d10be17dc441425d84ba37c450c40f9840e00dc50880f9050e2e92103cd9507920dcc26e8d510d4635a429382d51c26081a16acb4d03360b5470043c986e600dc6ca839d9c1e0e721b9cd510d4635a40b583730792149c1e983f30356151c0cd882e87a7384c3e743c996960dce0b580371b063a043e8425d89ba3c4a0b1c3db088d040e1fb844281eb129412e4037895a00da066c54302060f0c22a4037806e002c22780f5019a0aa41248eff084e2d6c06240f58cae033601b8ec706e6151407a827d089e002c2918edd019a25b424640cd98ce150c066804902c62afa1b9c4bb089e00dc17fcec70016114c0f3c48d12da3b7201bc1e7006e151417f84bb0b350bfe17f8a8083cf148c07a83c9006e12ec6d383730f863a842ab81e71b4a1a6c279852905221d3474087d287930a3c12f42ff85fe369a01bc4bb006d079e5af8ba4806f1a7c0f380371cc603d42278d0f0182072435383c8806f03d4227842f006e0f4c50686a687a7373c230828f16d90f262a181011e0218d21adc15d06b5033628c851301990f16271846b078903d625d844f054e088407a4253984605fa07ac0f506e60f2407a844f0a8a05ac0808253091a1b0c22843c99b2a112207ac4ad01e90816753820481eb088422780f5059e3b1c10f848d03920b2402441e7889e114c24640f581ea113c73182cf03ce087c0e482c902de0c1e0ab826083cf0b3c731844f03b7) (ReplayFast.packedGroup 6 0x7620c5c18b0e450766042808914da172c32f8def14d20764653872c83b307645368d190b9d07660f581d91bca1d2a0eccde501c602740ec85331bca079c391870500b607ba0f5c1e7010a021c0f587410eba378c14441eb83d615540428083194e07c439a84d715d107c60ec8089010e29b42e885c109aa12bc39d41eb83b2022404381ea83df132436941ed8b820c2a0f5c6130b821354259873a83b3021404181d883cf0214041843f03b31d1c23a8ca681eb049c0c984ef142a13746f540f182b60f9202ace8b046208cc01a832101ea03c201fc03f054e2d6c25d853d03b201546d6839b0e85015629e8b5b03b2079c3a88b5100aa1e0a0f3c53d16b6076425681e70eb6103439241e78a7a2d6c0ec84bb021a3b2402a809c83bb002c76e41d989721e2408687488303158c6a785df045208f441d8195113505fe0cd84dd05f212120bdc2270a6218142da8e49049a12641db80ef1aed05be085851482db2e9c5ee41699a8a08540f64161844e19146a641598282045c25c87d1097e052c0954157828212fc001814f0fa105063eb81570fa205040ac403f84920aa401f41599732135c3ea41578fae000c0de415588ca0f6c0cd8b7a82a3387c1ea815108ae08840ba41519b061f020a7c12b022e052e17b8149833608f407984070c0104ae3f087cd0256032414d8116825712e409541418336045a095c7e3022e04ac3f280410006383c3ef412b9c1e1f7c00180c909ae119c0cd8d04822f1edc2ad82291a9e045c09587ba8273067426f83b48257135c3de41178006045a08ec2f30d0d045e25c87bf1c1e1ee2081c14f020504461f9841e821b0ee409682031cf6168a07ec111107e043407e8858822303840868859097208840648307100d043625180e081fb188c41640fb89720322075c0030191038642b80e110b203ac02040e190ae038406480eb80061172070c8570a4e009c42a84d71b49035e064800311fa12e470789048193254c1e3849f0192035c70885f90c0a359406483c711fe214c0ee84b313dd035e42981950442229a064c3c71b0627c2053c4e31b21028e5228926813b027408684bf12f5027604e8ec91b4d02764bd84b9014625ec76480a312f615343518975013a2e1a051c4b312a225d4419824112ed02760cd8832812f33ec1e6407b9456066c433406983361efa024c7eb07e22782011c2f31a05007624582ef08a9004e26c83b48007148c009848b0006109468a865b0ade001404e4003803a118400180230a16299429e815915f5008e12884b90006007400984ad09161184011827d04ee132c67b8c191551008e00184ad0026122c00e8cf71c2a108425d81af0972008c024825101463acc141404984a2000c0a384b90026122c25d81af003a108470a84ad19ee3acc011c26f02da039c011896102ae08d40538261028e1f9a001c01d08c2004c70a84bb035e122c24484b902d6088416482cf01ce299423e8049160a000a024c4491a261f0a00ec2530026115c24584bb035e388c2568cf71c2a00745b681f9051d00762af817f1b5639e41b383ab05a20d8c18e834f1d160ddc21a8357010e032402e83b2802712e400e816b095a195c02484bb08c6393c2b680131d8e01a410e807b012e040463c81190506028e6658cc717b2332419d8446812f346c0f34069897601a403dc453022e346a034c2230426283434f84ad1d5a0fdc5ef843d1d6a04aa024c01d02d2110402481ef018a0082024c01d087611840b58e8b02fe0b545b6401d9c5e007435c800b0a46008c00e816d02b6299425d807f00f615bc00980e708fa312c3ff401d897600742438343059a0884291807b0ade10ac00981d90302000c6298c5106762f1a00ec2c9059a148c12f8221095a123467b85130a1a11bc024842b1a0213941b280a3089e039c0348c4b1435000e4eb88ab012e000c00e8031145e386a069c5431d9d0276245838d009e0272068c82710ae0f641d440cb9e2220040ce8820818f205c43d8195119900e61e4803880f310a458b40718a4634ba02ac7090a9a0a440a586aa80a706d400040398f8a06543dd4013884a049a003c0b302c2038401a4001987a000402a8c7b01a200e46578cb702262f5419c80128003015463d8039195e32dc000845705fa16942c5811317aa0ce41fe805518f600040038cb107ae03440298e4f024d015665a813917aa01540698c81007232bc17e868d1e39015601c8caf196e0154193833906a1015635e8c8105fa199425085a500f2004e17e82e6800f015460b8007002631ea003c0ef061a00e4657800105fa0f9421d8445000e32040758cb480ab32d465b8039195e0cac00084570726035c0648629075d00e665a8039196232dc17e832f00aa192c6fc80c7196601c460b825500f304e45ea407186fe013202ac039196201c465b832f07260154000845705fa04e45ea80cb00f20ebc60b836904aa0c242d2858b0916049c1fe4071996e0cbc1c982e318fa32cc063864b00e204745ea40718002115c065807900e20eba063ccb7065e38e201cc03901fa2f5201cccb50222305c01c8cb70002115c17e80c706d20dbc6598d0701f60e5421d8cb8818f0bf465b833b04aa169c2d680c70002115c1d783971975044665b82fd196a03f45ea80cb067601e43258df91c1a368c64a40fd80aa0cfc6854079996a)))) (q (q (ReplayFast.packedGroup 6 0x12ec0018523007a2564026803f1321013604e87490ae23ae400c80b7044a0fa405f8970807b12b425c84a50056088401281930976000c70885ff0bf216fc678803d133a273442589bb08d60ba43ee804d0a5a138c61a8731092a10a403a404d800600fc4e8404b8a5a029a01ec4b9004a064c7088d690c4208a401580050912068c0d284bb0006148c01f8eb9016e3aac526815c805712e41108025032612ec25680030a4609d413b8001028e129401b88f5001623941148ec5050610dc015842e806f06d4113884b1dc620ea015c02b00a6394c05f402b90e202fa012c025009600bc2568037007a102c00285230d86002c027813b16da0df415c818d1e760884019802b097612e4001804d0b36030435380c501fe03c2026c04d01820c92026c04d0432034a026c2b304ee3342025c1dd007b009404d808b0096123409b84bb007a12b40b1404b801600941c1800516d900f625c80370442051c14182b3097601140128005095a148c65281fd0d6e15bc1c08277198a331c21e8cc3007a2f6201bc00b049609241d080c4804b12ec012822100060bfc0ba40258972088413b84ad09763294026804b0976000c01b84b9095a013400080a302be0bc401282c701a1057e00084a5036a241448883ad02d9009601b8003097212b405184bb044203f4413884b10ba221414b83e90049013625d84ad07a6072c25c822104ee057c022803700021294026817f036a2c14482417f960a03f20afc3d303b9057605f807082431f240e840f59ad6398204ac0550d4616146ca8ed480ab057407a815f084a393c18a8359012a110405e81c500aa0874090415f82fe06140af8d510a9a0fbc4ec85f713f506160ae80030a9a0fbc064417f896a03d60af815d00061524294854d1aa2294452d898b09ae0e240af85490a5235440ae800314a213c4276828500e203d40e98e4e82bf195c0aec15d02bd05be5208ae1118d057e2a685490a5235442a28a4d096a0dea0aec54d0a9214a401f815d07de010425a8a3b148637c4436415d87d615320a0c3ed09da13e46f4413d8a460812006c00d0279005e0068016825b00342ba41238246066c07e4123821211e402081230d463544224854c824719e46b48b8d1c22255a06fcc570391037617c819b09ba05fc27e84ff0906348c13f40bf865208ea057c53507820f8a056ca57147e04cc4c14083887e020c2998ed1141a05ba055cbbb0d0102a606f85388107020c0548409014902a623c808b01222df43c2856d07ce0e2a052c249018901960328e3e8107195c2ae800b084e3492031c07100c6020c02084bf146a28ac6f88866810f16dc6fd8866810712ec25189e080fb08a4219406380c6021c4b5807d010502260cd8840810f08a4042ce0f073d018e00184bb00c50206714828080fb066c418407180e2020451c407180e228b4707807c8107383c11e80af1bcd020625c8071145901f60018a2480e301c443484bf0296278a038ca391c1e02bc0c885490ac201be23986a280d3066c529404f884615ba021ca5701c628fa008c7fb00221f1c26d85570ac6177c23d4011802208843ee403180061fd403480030fea00c43f382170ff500c60a080310f8e1fec26d8dba8063109401880110fba0a34073804f0abe097c0388042809f00443ee80310fd604b470e80711a5e010e3fa8069158100c60a087fb00061fd423384d7032606ea008c14104520af413e82bd02ea039c1d880030ff6135c3fa400d801a0044044808709a500460ec80310f26010c2a680110d45010e1f581d88063076400886a31aa2195c3d640118bf607aa006c1d9001a004439d84ad0f46387c0c58085010e17ec14487348023076429481ef0a91003600681d903160af40a3800f800600fa006c00d0d4617ec0f8400d83b2062c15e81470a921534294873b0cae00342a2806e801b07640c582bd028e1524294873b0a8a029400780ad015202ac04280870086013c0918081001a03dc0188c83190e096413e831718ee04245ca400d83b21524294803103b2062c15e8147047e003405580850112020c0438c0f191231fc0088d31037e32146438c8b00fa1792040c1d903160af40a385490a521cec29e80850112021c05f80c3055a07141ad80551911013e0ec818b057a051c29e8e2d009e020405f82ad06b502060ae8e2d03c6063c0178ecb04d5013e71681d90a9214a439d821103be061c0278d311b7d013e0fa8298808707640c582bd028e1524294873b0a7a010c02781851c5a07846d9855303ee02fc061835b053201566988dc11b7d013e2ae80850112020c043824900622be46078c8903fe36046d7403183b2062c15e81470a9214a439d82490a7a1574044808702ba070406e8f0700620f0c698831f16b21272021c1d903160af40a385490a521cec29e80431b66057c2b481d903160af40a385490a521cec29e855d010202140448083010e303c644804f070201541ce418b83b207bc0fc818b046a07ea0c5c1d9040207bc0c582a103ce354415387ac840307e40ec8201040608d60ec81ef1aa207e40c582a70f45080e0cd819d0316088436f41f983de07e40ec4201854207bc0fdc7170a5615240ec41f9895a380c39d41f1994e1cd20f7c6a30b9a29b20f5cca70e81079e5c6868b14d5062e04280870316079c3a980030eae066c37341e79c1e) (q (ReplayFast.packedGroup 6 0x10a4117401d811e0074029843f00b6015411088b70d4635a44308a9d01390076110843f00b6014c00e80710006028c02a86a31ad218bc165896a814722e444a8b4d1015023e21f8e0f00b5021e25c896a810b0cd4418406f89ae28d202dc22100b501a629685db094a0fa4258802680b7016c25288bf00a625c40348a2b001e01c41e28a3480d3016c25288bf09be067470880870bfd016e45f8971095a04e4515405380b6014c030c2a10872245a02dc053087e24745158867130e28d2029c053087e000c5118221117e247402d8071097614bc01383e9123a089c4338d4d0d0e06542ff86010bce16fc2e984ad0796129421784fb03a20cb424c405b8f12069a029c01d00e2149c2aa8221000612ec0138053044e0212029c9151116246c1fa8bd0808312e43f44039847e051a011c2cf05922b5a004c039059e008c25a80270a4600240d48521162a11dc1f78b76807300e400482b50a4209dc29181a9162a11dc22180cb006e3a7c063829716cd00e628185090a4200e410a82131d9d00e600482228047008c02080090ad2148c28185210a0e1b0c26081a906820f8c0898ac90236091413e838d01f2129423b8c308047010401180390a42002429181a9064609f423b85030a122bdc1318146807300242918521035200e400e81a708ee023c0ea8b128073148429180090352087c01c847700a500e600485230352087c01c8053964a2c5201cc0090046014c29180c7004608fc020805b00720004152806080730024291803907e608fc02085030a120b141358105168e0186004852300720fcc29380f9057a073c03086c70c1e054c10581b90bc239040d5829e80c3073c01d820d177a17946db863b0b3e15a4291852109822a4c19380bb163619ec18d8b9c80b7002410f8b2514e5014e2908523035209e458a847701960d8401c40238a46148426085230012016c0d480531e52069c10f80410a4205ac01184a508ee2c445938b2f1652028c2498459163e2cac18d813080470a8473785230046152202dc053008200242918521035209dc79f800116e62c5423b80cb0076073c2218637006e036415f80c680a7010400485090d3e18d2020c213001207340e4801f005e2c942848ac901d21a7c55a402780b6009c029804100c235944cc40418082009c03089548083009c02984b90082032407e86d11ad2188475584b313ed016e02984b3004e240402d899900de032403489f701fa029e113829703363b12013c05b004e14b4053805301fa12e4064819b1be2266c6c88956814f014c25c80c901fa009c24784e31dce255c0cd8eea804f014c07d806913f6009c26b85830b6e37ec07e409f8a5a06d4113809b852e05e203ac29719fd01be25c805280d3128c02940618966014a02dc43f00a7014c02d80eb004e11e4150804100aa1a8c356858509ae048c4fd812b02d6266c0b2895680b7014c030805b004e01a402a86a30b0a01bc26d8e0f114901be70789e880d3014c06b852b0a921a8c6b4840f1cc20382030c05b000a032202dc053004e0a84037805480a7014c45580fd032a25641da84db13f1014e00289f90192135c0308958805300a4029843f08f2010417b80371492342444080691a05014e01b853b097e220406e8a17017228d4086898c805311e4014805b097e010417b814900a60fa4437405385ee1a1c19a8dde8053016c029856108f200dc4e689351a9a11cc2fc862105820a4437a8273094a28d401483f880b7014c2b080370a7615c403a8a49139a11cc310866f00b60b04008829109ca10a422d83e902e6018c6a0898c80eb11e429d84bf00820bdc0a4886f1092016c26487bc80a7014c03a819b13d6059a03ac239045220e2029c5ff0bbe16dc2b184f50ab611fc0cd8838809709740c84037809600dc0de854b00a9013e709809c809b151411b886b0bbe394c5df403f809600fc01b404b806e012c157853b1a8e0d4c07180bd121e347200bc58f002d012e09381930096000c458814080970074001804b05aa2df2025c0370a76351c15780c4807b049c0c98e00806f00740a3402988ca11ac5294025813e15840aa401d8442007400780e5034d008e3518d691bc1007632b801300aa08843518d691c1e0066406823c802704a40d34005803208840018005007e051a002c0190006088425684b9004a001401f84a5032609d413b8001006e239448880131269006625c8221004a064c256801904ea09dc0a38001094a00dc49c88f51dd6239200cc003044212e400280250912068c0d28193095a007400c83470046129476b80290bfe177c6b485c10ac6188401e804b1436136452f404b809a11c402589a6809b3aac4e6403d931a26442388964805338444c6899112ca11c426c81ec8047064c291802b0d4635a411b8225041e03044b0401d805200b405980b501be0adc00e804d044a034a00ec4a50e921ecc3d5804b0ec100660018221097200140128193097612b400c822504660074186804d0046286c4fe8a4d0239008e25282370bfe16fc01e844709c6285c5248d0900450136347802a807b14b424a846b139a3bac4c64019804a068c24481a50976148c00c81af06d900ae02a81ac800b00f4012819300560014245848903460694291804d044a00640458091070d01363478054807b12e4012802b000a12240d181a50326) (ReplayFast.packedGroup 6 0x9ec0b04021801e007e003801f000e010c22b8028803f292400cc007131a038c044801c800f00d401180071b2a0062003c007003e008c15d84db0745007e01088b0800f001c0118019803e369a003c02306e6002c0038d510d4635a4030801d0a4e384c2cc801902ad001e0038d510d4613a404e4007800e00741f5855f001600f4211802e800f10b40f9800702a100d625d803e8047008c1504033882e0072011c0550d4619446b4804a803f00dc1cc8019800e007c2308441007200dc14281010a86008c00c800b19ea016c1f182511df9008e09381a900160944031401f807200dc00381011b9e2aa4727812704a230640c1821301ed006600381a90042049a003c007003200e401182c90066040473f860b003e3aca019c2a30631008e0038019006e00e40808d0f1d4a3bb40eb803e803f03dc0334007803200dc01c8101023e09b42a180c11a1e2da400381310341001e2a180070a3a0de4784400796d2343c7528543019e03046de8007003e15040b8815b01ee0f92003c543019e04d40038541038600d200cc0330046343c0e480370046343c7528039018200640808c1902621b2a019c039046200cc0118d0f018200dc00c80550d5a17ac35585d90d4635a40858ab50c6a36f402983bf0586007404a82db009e10b403a40238072040404082310045020601c826d03b5006600c800b16f9006601b803900aa1a8c2e68019085232a400e85590102081c15d408180aa1a8c328811500aa1a8c3288d690101006600c8038810309940b7401980aa1aac2ec86a31ad2006403ac3eb08b500e601b807502d60a8401c892f11de00fc04084b51251020670181c711bd01d670782a108722482026cb7d0149010e03a8043130608a451f804d002208e40408601141e17242e985d9022205141e8837708bd0136041808f004e021c4c18229010a270c52b85550abe106c6a7806b05a6108c0268092811f023c080809b03ae0efc041409b811e020c08084a50a86260c0438a57034210a470985f919e230d4529408f810e260c52b892d0a5e0a74056801d011e129443c81b502c1023e4c1808714ae24b414e8229077e390c1ae81d6810b0214043c0091c0a01d2004c083010e0b5400440898a760432043c7a1034d02164c1862314ad010e22b80830abe010c21089831c2617e43008d691bde17243108ed91d5604944e18a71028601340f488ca810700746a08982810308a411c86010bb2172451f8d41027e00740928b170852044422d407b8b46384c09285f90b3a106203acdbb130501ce49a898d053a297a038c44b077209a400e406580e60d140134009801210da031c009094d0186004825e80bf0024097405b801233ca029c00904b501360048d2e805f00242b74007801200bc75c80cd000e346a020c423003900fe20980268063155403a402b844e0a5c762401d8056007432b8070803b00ac0018061007e28ac01884c900a612cc513853110c606d4113809b003900fe00e803f0062018402088670992020c40e8071050e01d2020c03f00c2066c020804d094a02ac6fd404d8296012625a80268083007401f80310992020c25980710aaa010403a8918808300c4264803f02aa017c46e401d807e00c4030802b003a26c426488ed000612cc4d589ad02aa210201fc031003a00fc02084c90092013426f89ab122e03d4431404d807e012401880410992007445c888b113a020c25980711176027c4054049807e12e4020c061005622fc26f804c807f018400e803f1362018c00e84d7135d00fe030803f0092016a01fc4b90056010401884c9007e12cc513891909ba0afc1ef8a00807f00ac020803f10c6135c432403f8062132401f809f11b90106038808300ca27fc26c8a28807f00ac01884c902ca0a5429686c91aae10a4727803f00a61374484403f8a5a0a5411481b502f100c6030803f005600c4020803f00c200ac01884bf029d01be17b802680c300dc030806f00aa01c40e3804912d60154351803700e21554239406f80aa1a8c6b4801d1c2624fa030c02b0006018201fce81007d018e25c89aa80a712e448b403f807e009c25f803f00c600744d8862312e101360018a2a8093000c015403f821200fc193804d009232fc2e38198809b0fec6d3403f8212039c193804d00da0fc401f404d8972218c1f88084807f01fc5e7402b80a601c4026803f0056188c0ac402b80a601c401f8623013a00ac01f805300e2188c037807b004e20c40cd8d2705c901ee25f802a80df188c04340538056013425c85710106018c50e87e910c60ba4043404d807e00ac25c804d0992245c11384b910c612cc5138531036a05e41498086809b00ac264804d1ad21884015808300e200fc0cb8071007e3aac46e404d9a9a02040cd881c807f007401584b91356020c0388555135e135c0448e248057007401589a91c1e26c2015c01d0056288c0a38055007e0134038403f807e00740a380550d46288450e84d70c7e0272026c1c7013900ae0158e0f12e100ae114802b1c22177c356805300aa018425d804c80a700ac02983b500b701bc515402b805601ec029c4ad094a014c0388a350a7601f400288be80a7059414a852d0d9215ec6ab84e31acd00ae02984ad006e00ac0e3807080a7018402a81c700a60fd4031405380aa1ab42f586ab0bb2071c22d82c100e2))) (q (ReplayFast.packedGroup 6 0x1bc23280010012066c03e4031801a0072016c04d0c4620d2015c055159e180c0778d6c802b008400a80050056293c002804712fe00c4262861e805701c40848015000a00ac0218227052e1de45678d39058220dc31085fb020500ae0158005002a00b426b804f014e0052016c0a703ca00142b8822707b6066c2ff85f90b6e33c46f7824308fe018401684690c1a0ac4674402b800a005401580a700820f6c2ff85b7001a01bc30e402b808620440ce802a802b001400a8025804224a200ac0050042208c470829b12610016006803509c60094002882500ea24aa002c00d09c6016c0028035029e1fca002c4e3000a00f40028015006d001602e84e30092007c03c8077036200141868035003e138c03d82950242066c029407b80aa138c4c083e3033600741db806f012d0126145804880f301dc249801d17ad01de00a805b091e00740468beb1d8231f45e74037806e017602d807e802b138c02e8015001a00d44c0807588ca01bc0794015806a138c02e801500a611940cd8e110bfe16dc03d8480802b0a4400a405d852200f60248015107100de00f8036804b14b42aa822700ee119402a8025052e1de403a8ace804b01dc01e802509c6012201ec07900ee138c02a84650aaa00f40bd867700f6099c024403d88ca06d40db800d00de01741dd83bd044e01f40cf812d0bda05f411c85f91bde33a401e407d81b638a203dc00d00dd01e671d807789c601dc0da80d5006a014a03bc077006a013203bc055052e089c29685550ef234e4567849100eb03bc15f84290582188434e83b707c1001612c800480e70464002405b80b60012038c0a1000900ce0f2803280db01bc1af406b95d619d41c2406980020022001c0af000500ce01986b880cf00cc058406580660daa031c03305ad018601982d880b709c400140578a6e000a02ac5350005014e01989c0809f00cc4e3404d80662112025c0330fb501260198848808f00cc4df4045806623ba021c033108d010601988a0807f00cc4e2403d806620aa016c0331289008e636803d18ca00b45e686c3004500f600180230d862f34010803d0186015c61b803f039e310c07b84b91c1100fe019800300460b840108ec118de001416386c3179a00f46388c6d001215dc62d801d083a09c408b402398c20014636802303122f3201ecc6d004600b463086a718c900e621282eb08c5003e01981748013000c0048873097221ec01c8117097e1324009800e8013002442f8035007a21ea004c0030972000c006887b0072045c0048d1509661ac40228aeb00c90026001803309920bc4004403d89ba0be41764039800612fc037801d00d620f201bc01d17c1006600c8002806b12e40014033887e000a010c4b3000500460378148801f20a403783a8801b12fc001400b997e043a002cb4500070004002822100ce000c0404007845a0032002c005000200fc2aa80030ac6177c7098054800b00040338e5f0007000c031800b0007000c01080068007001425d80370006010400884db007213a4362800f095a01e2007c4e3091e003c61a8b0d085201ec0d980328007000c01a8038800700dc25d8003006a012410482fa806f0004023803589b60042013c30f004d00be1988026805b0ccc0134029866e009a011c339004d007e0368026803b0fc4013401b8656009a009c3e9004d003e1df801c80170014039400980e220a2000c0010016003c00484bf0022004c00340098012003c32b84c1003313246b2817480170004002800b05520132009c0751bd9000600981690012086c00d8005001201e400d822104ee0004003801f0032008626b8010803f06d401b829b0095006e008853b003600bc03e8028803714ec0048079003600e401a81b50a62007c7368160803f14ec086844d0039006e0ca801b029a00da00dc00900f214c473085f90c0a1b3c6a44019844200bc00f81070041002625a8f2f0492006c25684b3000e002437a801d0ab2009c14880a9018a02ec03480751a520bd400c401b804e002432b801b005a02445ad801d096612b402d801100c2001c18283ad0695002637a8215004602a429c84b3007a002c256800916fa01dc1d3838707ce004201ec4b3095a002403a8ded0021008e04586f50a720854127401999fe014a008c03d0022013c00c86230045001e00380428013001c0044081800e060203dc00702ed01e600384a480eb001c23b4073800e3812034c0070131019e0038e8480c7001c7334061800e1e0202dc0070f310156003894880a7001c4d3404f800e2732025c0071269012600388c4808f001c46a403f800e274201ec007131900e6003889a806f001c4724035800e2242017c007107500a600388148047001c52f4021800e212a00fc007104d00461108007131a234c00880930086067470885ff0b6e2ec407682f700921292008c0070022399c4c6822900323a146a740118006001c4c6801914be2924008893500e614bc099801d077e108c03d4011800e292400c8011131a297c136854302023504034801d0976157c1df8423004e342403d806b05220bc473984ad08a204f477984008023001c4c680070022001c11482390c0217642e480031492011c6a0813f1b76116c00e812500f2399a00cc007131a001c01089350032292400f84ad09761294013853107d2220415581b5003a) (q (ReplayFast.packedGroup 4 0xcc00c842500fe008c1a48bcf00b200a4017868707a2340c27e84ff044a08ac116864f0076017c1a382df002e009c00dc0210fe1006600c8013800600140038001001e00847058a50801f0014012400b8002007400980210fe228ec528805b007224a2001c0070042000c000800f00b6002600880050012382c41140038042109402a8e4f088201ac0338e4f00e60f8c001841100a1001e003800b001a0042005c0050042010a003c0050042011a002c035001600b400f80071a9a17fc30085bf0ba6000401f8005001a06d4298801a8017007c0168007006a011402d800b0095006e24b849b09f60f2c00d83ce803f00b400380350002007c018805b125e14c40da806302c100c600f8001006a00b400387f7001700c4005401f800e007c6b486511a9a08e470984ff079600f402d8036807b00d446f401f800a14b401a80070d8a15ec14a801f00b60c4a00fc02d003e00de0188158803f0564005c00b001a007a016c00700d200d401640278062007c0054007800e003403a4007807a045c0008009006e0034002852d08ca01bc00e83d10caa193c2db85bf19e2120424a8497033e009c34380070af500f60008009000a14b42aa805b08e61b140324037801a01bc01b8ba3000a14c423286850d8a1254186844b00aa0edc56983dc806f) (ReplayFast.packedGroup 2 0x1a00d400380050006000402d80210011000e00280030602039c0378011022e007463140058016001400d8005004e008443a400b8006001c02d8001001e353400585f900da33c400a8dc88017001c0028d4d089617e41db8cf10c0a00840158a508007001400380030016004c02b805b01ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23652 : (runProg 6 (evenMask 217) (s23652,get4 s23652 0) p23652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h42 h64 h78 h80 h84 h88 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s23652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5058 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1127 u118 118),Z5727,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2308,(R Z6893 u10 10),Z2308,Z2308⟩,Z3569⟩,⟨⟨Z194,(R (R Z5188 u84 84) u117 117),Z194,Z194⟩,⟨Z1461,Z6008,Z1461,Z1461⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7322 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3783⟩,⟨⟨(R u107 Z529 107),Z5449,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1759 u106 106),Z6260,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R u57 Z2948 57) u58 58),Z4252⟩,⟨⟨(R u1 Z830 1),(R (R Z5573 u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1959,Z6580,Z1959,Z1959⟩,(R (R Z3258 u119 119) u128 128),Z4548⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5096 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5819 u117 117),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u126 Z2377 126),(R Z7039 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3615⟩,⟨⟨(R Z296 u72 72),Z5242,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1579,(R Z6062 u28 28),Z1579,Z1579⟩,⟨(R u116 Z2647 116),(R (R Z7526 u28 28) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3858⟩,⟨⟨(R u80 Z589 80),Z5488,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u107 Z1805 107),Z6376,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4370 u93 93)⟩,⟨⟨Z887,Z5601,Z887,Z887⟩,⟨(R u7 Z1996 7),(R Z6638 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352,Z4688⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5119 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1352,Z5842,Z1352,Z1352⟩,⟨(R u107 Z2432 107),(R Z7101 u10 10),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3665⟩,⟨⟨(R u71 Z331 71),Z5292,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6114 u10 10),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7648 u28 28) u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3880⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z5514 u93 93),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u116 Z1854 116),Z6428,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z3059 121),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z954,(R Z5639 u117 117),Z954,Z954⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6713 u10 10),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3427,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5165 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1388,Z5956,Z1388,Z1388⟩,⟨(R u80 Z2484 80),(R (R Z7147 u10 10) u104 104),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3735⟩,⟨⟨Z436,(R Z5426 u93 93),Z436,Z436⟩,⟨(R u65 Z1689 65),Z6184,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2792 62),(R Z7803 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5537 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1920 u117 117),(R Z6480 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 Z3181 62),Z4464⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5685,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6852 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3503,(R Z4845 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5062 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z5734 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2318 u46 46),(R (R Z6897 u10 10) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3575⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5211,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1471 u30 30),Z6020,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2590 116),Z7337,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3803⟩,⟨⟨Z546,Z5456,Z546,Z546⟩,⟨(R Z1763 u106 106),(R Z6276 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z2953 121),Z4320⟩,⟨⟨(R u65 Z851 65),(R Z5579 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6600 u119 119),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3319,Z4644⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5101 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5824 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2401,(R (R Z7049 u10 10) u108 108),Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u7 Z308 7),(R Z5254 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1588,Z6076,Z1588,Z1588⟩,⟨Z2659,(R (R Z7557 u104 104) u108 108),Z2659,Z2659⟩,Z3862⟩,⟨⟨(R u14 Z603 14),Z5494,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1819,(R Z6386 u108 108),Z1819,Z1819⟩,(R u57 Z3020 57),(R Z4374 u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5625,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6654 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372,Z4707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5123 u84 84) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1363 u28 28),(R Z5848 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2437,(R (R Z7114 u10 10) u108 108),Z2437,Z2437⟩,Z3690⟩,⟨⟨(R u7 Z338 7),(R Z5299 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z6130 u10 10) u28 28),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2731,(R (R Z7737 u28 28) u108 108),Z2731,Z2731⟩,Z3886⟩,⟨⟨(R u7 Z716 7),(R Z5519 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1876,(R Z6436 u108 108),Z1876,Z1876⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4416 u93 93)⟩,⟨⟨(R Z966 u84 84),Z5645,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6739 u10 10),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,Z3443,(R Z4809 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5171 u84 84),Z141,Z141⟩,⟨Z1392,Z5964,Z1392,Z1392⟩,⟨(R u57 Z2516 57),(R (R Z7158 u10 10) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3754⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5431,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u65 Z1698 65),Z6200,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2849 u56 56),(R Z4142 u84 84)⟩,⟨⟨(R u80 Z791 80),(R Z5559 u93 93),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1924,(R Z6536 u28 28),Z1924,Z1924⟩,(R u126 Z3205 126),Z4486⟩,⟨⟨Z1086,(R Z5689 u117 117),Z1086,Z1086⟩,⟨(R u42 Z2253 42),(R Z6864 u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3517,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5068 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5742,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2332,(R Z6922 u28 28),Z2332,Z2332⟩,Z3593⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5220,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1553,(R Z6032 u10 10),Z1553,Z1553⟩,⟨Z2626,(R (R Z7358 u28 28) u108 108),Z2626,Z2626⟩,Z3820⟩,⟨⟨(R u80 Z573 80),Z5462,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1787 u43 43),Z6350,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2957 121),Z4342⟩,⟨⟨Z859,(R Z5586 u93 93),Z859,Z859⟩,⟨(R u7 Z1981 7),(R Z6610 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3325,Z4654⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5107 u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),Z5830,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2423 u43 43),(R Z7082 u10 10),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3642⟩,⟨⟨(R u7 Z317 7),Z5262,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1600 u93 93),(R Z6084 u104 104),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2695 116),(R Z7590 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3868⟩,⟨⟨Z615,(R Z5499 u117 117),Z615,Z615⟩,⟨Z1825,(R Z6400 u119 119),Z1825,Z1825⟩,(R u57 Z3033 57),(R Z4394 u93 93)⟩,⟨⟨Z917,Z5630,Z917,Z917⟩,⟨(R Z2053 u56 56),(R Z6672 u119 119),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3384,Z4730⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5131 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,Z5856,Z1369,Z1369⟩,⟨(R u107 Z2444 107),(R (R (R Z7132 u10 10) u28 28) u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3708⟩,⟨⟨(R u65 Z415 65),Z5306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,(R Z6138 u10 10),Z1659,Z1659⟩,⟨Z2741,(R (R Z7749 u28 28) u104 104),Z2741,Z2741⟩,Z3990⟩,⟨⟨(R u7 Z723 7),(R Z5525 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,Z6460,Z1893,Z1893⟩,(R (R Z3120 u108 108) u128 128),Z4440⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5652,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R Z6796 u28 28),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58)⟩,Z3455,(R Z4820 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z5176 u84 84),Z163,Z163⟩,⟨Z1430,Z5984,Z1430,Z1430⟩,⟨(R u121 Z2542 121),(R (R (R Z7166 u10 10) u104 104) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩,⟨⟨Z514,Z5438,Z514,Z514⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,(R u57 Z2940 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u80 (R (R Z808 u72 72) u78 78) 80),(R Z5564 u93 93),(R u80 (R (R Z808 u72 72) u78 78) 80),(R u80 (R (R Z808 u72 72) u78 78) 80)⟩,⟨Z1930,(R Z6548 u28 28),Z1930,Z1930⟩,Z3211,(R Z4500 u117 117)⟩,⟨⟨(R u88 Z1103 88),Z5696,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u42 Z2257 42),(R (R Z6880 u108 108) u119 119),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3524,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5088 u84 84) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1169 71),(R Z5749 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2344,(R Z6972 u28 28),Z2344,Z2344⟩,Z3609⟩,⟨⟨Z270,(R (R Z5231 u93 93) u117 117),Z270,Z270⟩,⟨Z1562,Z6048,Z1562,Z1562⟩,⟨(R Z2637 u52 52),(R Z7497 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩,⟨⟨(R u80 Z578 80),Z5483,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u107 Z1793 107),Z6366,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u121 Z2961 121),(R Z4356 u117 117)⟩,⟨⟨(R u26 Z878 26),Z5593,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u7 Z1990 7),(R Z6628 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3337,Z4668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5837,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u43 43),(R (R Z7091 u10 10) u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3649⟩,⟨⟨(R u71 Z327 71),Z5286,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1604,(R Z6100 u119 119),Z1604,Z1604⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7594 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3876⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5508,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1833,(R Z6412 u28 28),Z1833,Z1833⟩,(R u121 Z3055 121),(R Z4402 u93 93)⟩,⟨⟨Z938,(R Z5634 u117 117),Z938,Z938⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6688 u104 104) u119 119),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3390,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5137 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1375,(R Z5864 u117 117),Z1375,Z1375⟩,⟨Z2459,(R Z7138 u10 10),Z2459,Z2459⟩,Z3715⟩,⟨⟨(R u65 Z424 65),(R Z5419 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1674 1),(R (R Z6150 u10 10) u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2780 62),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4030⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5530 u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1898,Z6470,Z1898,Z1898⟩,(R u62 (R u57 Z3130 57) 62),Z4450⟩,⟨⟨Z1046,Z5662,Z1046,Z1046⟩,⟨(R u107 Z2234 107),(R Z6839 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3495,Z4830⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5181 u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5998,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2560,(R Z7205 u28 28),Z2560,Z2560⟩,Z3776⟩,⟨⟨(R Z519 u43 43),Z5443,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u42 Z1729 42),Z6246,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u57 Z2944 57),(R Z4200 u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5568 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1940,(R Z6560 u28 28),Z1940,Z1940⟩,(R Z3232 u64 64),Z4524⟩,⟨⟨(R u88 Z1113 88),(R Z5703 u117 117),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2261,(R Z6888 u10 10),Z2261,Z2261⟩,Z3563,Z4897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5059 u84 84) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R Z5728 u117 117),Z1129,Z1129⟩,⟨Z2310,(R Z6894 u10 10),Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5189 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1464,(R Z6010 u104 104),Z1464,Z1464⟩,⟨(R Z2585 u58 58),(R Z7333 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3784⟩,⟨⟨(R u107 Z535 107),(R Z5450 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1760 u106 106),Z6264,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z2949 121),(R Z4313 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5575 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,(R Z6584 u104 104),Z1968,Z1968⟩,(R (R Z3259 u119 119) u128 128),Z4624⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5097 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z5821,(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R u126 Z2382 126),(R Z7040 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3616⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5247,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1584,Z6068,Z1584,Z1584⟩,⟨(R u116 Z2648 116),(R (R Z7527 u28 28) u108 108),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3859⟩,⟨⟨(R Z596 u108 108),Z5489,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u107 Z1808 107),Z6378,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4371 u93 93)⟩,⟨⟨Z897,Z5602,Z897,Z897⟩,⟨(R u7 Z1997 7),(R Z6640 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353,Z4691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5120 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1358,(R Z5843 u117 117),Z1358,Z1358⟩,⟨(R u107 Z2433 107),(R (R Z7102 u10 10) u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3668⟩,⟨⟨(R u71 Z332 71),(R Z5294 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R Z6118 u10 10),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2722,(R Z7733 u28 28),Z2722,Z2722⟩,Z3881⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R Z5515 u93 93),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,⟨(R u116 Z1860 116),(R Z6430 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z958,Z5641,Z958,Z958⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6734 u10 10),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3428,Z4772⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5166 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1389,(R Z5958 u10 10),Z1389,Z1389⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z7148 u10 10) u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3737⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5427 u93 93) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1692 65),Z6188,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,(R (R Z7808 u104 104) u108 108),Z2836,Z2836⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z5538 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1921 u117 117),Z6484,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z4468⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5686,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6856,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3505,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5065 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1146 7),Z5737,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2319 u46 46),(R Z6898 u10 10),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3579⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5214,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1472 u30 30),(R Z6026 u119 119),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 Z2602 116),(R Z7338 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3805⟩,⟨⟨Z555,Z5458,Z555,Z555⟩,⟨(R Z1764 u106 106),(R Z6280 u108 108),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u121 Z2954 121),Z4322⟩,⟨⟨(R u65 Z853 65),(R Z5580 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1975 u118 118),Z6602,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3321,Z4646⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5102 u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5826,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2403,(R (R Z7058 u10 10) u28 28),Z2403,Z2403⟩,Z3621⟩,⟨⟨(R u7 Z309 7),Z5256,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1589,Z6078,Z1589,Z1589⟩,⟨(R Z2665 u119 119),(R Z7568 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3863⟩,⟨⟨(R u14 Z606 14),(R Z5495 u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1820,Z6390,Z1820,Z1820⟩,(R u57 Z3022 57),(R Z4380 u93 93)⟩,⟨⟨(R Z913 u84 84),Z5626,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6656 u104 104),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,Z3373,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5125 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1364 u28 28),(R Z5849 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2438 107),(R (R Z7128 u10 10) u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3691⟩,⟨⟨(R u7 Z341 7),Z5301,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u88 Z1643 88),(R (R Z6131 u10 10) u28 28),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2732,(R (R Z7740 u28 28) u119 119),Z2732,Z2732⟩,(R Z3918 u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z5520 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z6440,Z1879,Z1879⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4419 u93 93)⟩,⟨⟨(R Z967 u84 84),Z5646,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R Z6741 u10 10),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58)⟩,Z3451,(R Z4813 u93 93)⟩⟩,⟨⟨⟨Z160,(R Z5172 u84 84),Z160,Z160⟩,⟨Z1393,Z5968,Z1393,Z1393⟩,⟨(R u57 Z2518 57),(R (R Z7159 u10 10) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z5432,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1703 65),Z6208,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2850 u56 56),(R Z4162 u84 84)⟩,⟨⟨(R u80 Z803 80),(R Z5560 u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1925,(R Z6538 u28 28),Z1925,Z1925⟩,(R u126 Z3206 126),Z4490⟩,⟨⟨Z1095,Z5691,Z1095,Z1095⟩,⟨(R u42 Z2254 42),(R Z6865 u108 108),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3519,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5069 u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5745,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,Z3594⟩,⟨⟨Z247,(R Z5224 u93 93),Z247,Z247⟩,⟨Z1554,Z6036,Z1554,Z1554⟩,⟨Z2632,(R Z7366 u108 108),Z2632,Z2632⟩,Z3823⟩,⟨⟨Z574,Z5463,Z574,Z574⟩,⟨Z1788,Z6354,Z1788,Z1788⟩,(R u121 Z2958 121),Z4344⟩,⟨⟨Z864,Z5590,Z864,Z864⟩,⟨(R u7 Z1984 7),(R Z6614 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3326,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5108 u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z5831,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2424 u43 43),(R (R Z7085 u10 10) u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3644⟩,⟨⟨(R u71 Z324 71),(R Z5264 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1601 u93 93),Z6090,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7591 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3873⟩,⟨⟨Z625,Z5502,Z625,Z625⟩,⟨Z1827,Z6404,Z1827,Z1827⟩,(R u121 Z3045 121),(R Z4396 u93 93)⟩,⟨⟨Z922,Z5631,Z922,Z922⟩,⟨(R Z2054 u56 56),(R (R Z6674 u104 104) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3385,Z4732⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5132 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1370,(R Z5858 u117 117),Z1370,Z1370⟩,⟨(R u107 Z2446 107),(R (R (R Z7133 u10 10) u28 28) u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3710⟩,⟨⟨(R u65 Z418 65),(R Z5308 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z6144 u10 10),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2744,(R (R Z7750 u28 28) u108 108),Z2744,Z2744⟩,(R Z3995 u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z5526 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,Z6462,Z1894,Z1894⟩,Z3124,Z4443⟩,⟨⟨Z1023,Z5658,Z1023,Z1023⟩,⟨(R u107 Z2226 107),(R Z6802 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3456,(R Z4821 u93 93)⟩⟩,⟨⟨⟨Z164,(R Z5177 u84 84),Z164,Z164⟩,⟨Z1439,(R Z5990 u28 28),Z1439,Z1439⟩,⟨(R u121 Z2547 121),(R (R Z7167 u10 10) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨(R Z515 u43 43),(R Z5439 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u42 Z1723 42),(R Z6232 u119 119),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u57 Z2941 57),(R Z4182 u84 84)⟩,⟨⟨(R u80 (R Z809 u72 72) 80),(R Z5565 u93 93),(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨Z1931,(R (R Z6550 u28 28) u104 104),Z1931,Z1931⟩,Z3228,Z4506⟩,⟨⟨(R u88 Z1104 88),Z5697,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u42 Z2258 42),(R Z6884 u10 10),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3525,(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5089 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1172 71),Z5752,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2345,(R Z6993 u28 28),Z2345,Z2345⟩,Z3610⟩,⟨⟨Z292,(R Z5233 u93 93),Z292,Z292⟩,⟨Z1563,Z6050,Z1563,Z1563⟩,⟨(R Z2638 u52 52),(R Z7522 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3833⟩,⟨⟨Z580,(R Z5484 u117 117),Z580,Z580⟩,⟨(R u107 Z1796 107),Z6368,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u121 Z2962 121),Z4362⟩,⟨⟨(R u26 Z879 26),(R Z5594 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1992 7),Z6632,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3339,Z4672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5113 u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z5838,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R u107 Z2428 107),(R (R Z7094 u10 10) u119 119),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3651⟩,⟨⟨(R u71 Z328 71),Z5287,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1605 u93 93),(R Z6102 u10 10),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7596 u28 28) u119 119),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3877⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5509 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1836,Z6416,Z1836,Z1836⟩,(R u121 (R u107 Z3056 107) 121),(R Z4403 u93 93)⟩,⟨⟨Z940,Z5636,Z940,Z940⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6692 u108 108),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3422,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5142 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1376,(R Z5865 u117 117),Z1376,Z1376⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z7140 u10 10) u104 104),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3729⟩,⟨⟨(R u65 Z427 65),(R Z5420 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1677 1),(R (R Z6154 u10 10) u108 108),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2781 62),(R (R (R Z7765 u28 28) u108 108) u119 119),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4042⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5531 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1899,Z6472,Z1899,Z1899⟩,(R u62 (R u57 Z3131 57) 62),Z4452⟩,⟨⟨Z1047,Z5680,Z1047,Z1047⟩,⟨(R u107 Z2235 107),(R Z6841 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3498,Z4832⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5182 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1445 u84 84),Z6000,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2579,(R Z7217 u28 28),Z2579,Z2579⟩,Z3778⟩,⟨⟨Z522,Z5446,Z522,Z522⟩,⟨Z1735,Z6248,Z1735,Z1735⟩,(R u57 Z2945 57),Z4228⟩,⟨⟨(R u1 Z817 1),(R Z5570 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1943,(R (R Z6568 u28 28) u119 119),Z1943,Z1943⟩,(R Z3233 u64 64),Z4528⟩,⟨⟨(R u88 Z1114 88),(R Z5704 u117 117),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2262,(R Z6889 u10 10),Z2262,Z2262⟩,Z3564,(R Z4899 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5060 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),Z5731,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2313,(R Z6895 u10 10),Z2313,Z2313⟩,Z3572⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5192 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1469 u30 30),(R Z6012 u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7335,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3786⟩,⟨⟨(R u107 Z538 107),Z5452,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1761,Z6268,Z1761,Z1761⟩,(R u121 Z2951 121),(R Z4315 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5576 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6588 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R Z3260 u128 128),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5098 u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,Z5822,Z1235,Z1235⟩,⟨(R u126 Z2388 126),(R (R Z7043 u10 10) u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3618⟩,⟨⟨(R u7 Z302 7),Z5251,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1585,Z6070,Z1585,Z1585⟩,⟨(R u116 Z2649 116),(R (R Z7530 u28 28) u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3860⟩,⟨⟨Z599,(R Z5490 u117 117),Z599,Z599⟩,⟨Z1814,Z6380,Z1814,Z1814⟩,Z3018,(R Z4372 u93 93)⟩,⟨⟨Z909,(R Z5604 u117 117),Z909,Z909⟩,⟨(R u71 Z2016 71),Z6644,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3355,Z4702⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5121 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1359,Z5845,Z1359,Z1359⟩,⟨(R u107 Z2434 107),(R (R Z7103 u10 10) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3670⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z5296,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u88 Z1637 88),(R Z6122 u10 10),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2723,(R Z7735 u28 28),Z2723,Z2723⟩,Z3882⟩,⟨⟨(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R Z5516 u93 93),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6432 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3071,(R Z4414 u93 93)⟩,⟨⟨Z961,Z5642,Z961,Z961⟩,⟨(R u121 Z2126 121),(R Z6735 u10 10),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430,Z4778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5168 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1390,(R Z5960 u10 10),Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R (R Z7153 u10 10) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5429 u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1694 65),(R Z6194 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2839,(R (R Z7823 u104 104) u108 108),Z2839,Z2839⟩,(R Z4138 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5540 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1922 u117 117),(R Z6492 u119 119),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3198 126),Z4470⟩,⟨⟨Z1076,Z5687,Z1076,Z1076⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6858 u104 104),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3506,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5066 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1148 7),(R Z5739 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2320 u46 46),(R (R Z6900 u10 10) u119 119),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3589⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5216,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 Z1541 126),(R Z6028 u119 119),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u118 118),(R Z7356 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3806⟩,⟨⟨(R (R (R Z569 u10 10) u16 16) u28 28),Z5459,(R (R (R Z569 u10 10) u16 16) u28 28),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,(R u121 Z2955 121),Z4328⟩,⟨⟨(R u65 Z854 65),(R (R Z5582 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6604,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3322,Z4648⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5103 u84 84) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5827,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2404,(R Z7059 u10 10),Z2404,Z2404⟩,Z3632⟩,⟨⟨(R u7 Z310 7),Z5260,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1597,Z6080,Z1597,Z1597⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7588 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3864⟩,⟨⟨(R u14 Z609 14),Z5497,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1822,Z6392,Z1822,Z1822⟩,(R u57 Z3029 57),(R Z4391 u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5627,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2041,(R Z6660 u108 108),Z2041,Z2041⟩,Z3375,(R Z4719 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5126 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),Z5852,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2439 107),(R (R Z7129 u10 10) u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3696⟩,⟨⟨Z387,Z5302,Z387,Z387⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6134 u10 10),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2735,(R Z7742 u28 28),Z2735,Z2735⟩,(R Z3978 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5521 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R Z6448 u119 119),Z1885,Z1885⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4420 u93 93)⟩,⟨⟨(R Z968 u84 84),(R Z5648 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u42 (R Z2160 u10 10) 42) u58 58),(R (R Z6743 u10 10) u104 104),(R (R u42 (R Z2160 u10 10) 42) u58 58),(R (R u42 (R Z2160 u10 10) 42) u58 58)⟩,Z3452,(R Z4814 u93 93)⟩⟩,⟨⟨⟨Z161,(R Z5173 u84 84),Z161,Z161⟩,⟨Z1426,Z5976,Z1426,Z1426⟩,⟨(R u121 Z2535 121),(R (R (R Z7163 u10 10) u104 104) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5435,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1704 65),Z6212,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2938 57),(R Z4166 u84 84)⟩,⟨⟨(R u80 (R (R Z805 u72 72) u78 78) 80),(R Z5561 u93 93),(R u80 (R (R Z805 u72 72) u78 78) 80),(R u80 (R (R Z805 u72 72) u78 78) 80)⟩,⟨Z1927,(R Z6544 u28 28),Z1927,Z1927⟩,(R u126 Z3209 126),Z4494⟩,⟨⟨(R (R Z1098 u24 24) u30 30),Z5692,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u42 Z2255 42),(R (R Z6874 u104 104) u108 108),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3521,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5071 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5746,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2336,(R Z6949 u28 28),Z2336,Z2336⟩,Z3595⟩,⟨⟨Z259,(R Z5227 u93 93),Z259,Z259⟩,⟨Z1557,Z6040,Z1557,Z1557⟩,⟨(R Z2634 u52 52),(R Z7491 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩,⟨⟨Z575,Z5481,Z575,Z575⟩,⟨(R Z1790 u43 43),(R Z6362 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2959 121),Z4346⟩,⟨⟨(R u26 Z875 26),Z5591,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1986 7),(R Z6616 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3328,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5109 u84 84) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5833 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2425,(R Z7088 u10 10),Z2425,Z2425⟩,Z3645⟩,⟨⟨(R u71 Z325 71),Z5266,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1602 u93 93),Z6092,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7592 u28 28) u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3874⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5504 u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1829,(R Z6410 u28 28),Z1829,Z1829⟩,(R u121 (R u107 Z3047 107) 121),(R Z4399 u93 93)⟩,⟨⟨Z926,Z5632,Z926,Z926⟩,⟨(R Z2055 u56 56),(R Z6680 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3386,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5134 u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1372,(R Z5859 u117 117),Z1372,Z1372⟩,⟨Z2451,(R (R Z7134 u10 10) u28 28),Z2451,Z2451⟩,Z3712⟩,⟨⟨(R u65 Z421 65),Z5312,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z6146 u10 10),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2745,(R (R Z7754 u28 28) u104 104),Z2745,Z2745⟩,Z4002⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5527 u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1895,Z6464,Z1895,Z1895⟩,(R u62 (R u57 Z3125 57) 62),Z4446⟩,⟨⟨Z1032,(R Z5659 u117 117),Z1032,Z1032⟩,⟨(R u107 Z2232 107),(R Z6808 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3458,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨Z182,(R Z5178 u84 84),Z182,Z182⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5992 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),(R (R (R Z7169 u10 10) u108 108) u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R Z517 u43 43),Z5441,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1724,Z6240,Z1724,Z1724⟩,(R u57 Z2942 57),(R Z4184 u84 84)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u78 78) 80),(R Z5566 u93 93),(R u80 (R (R Z810 u72 72) u78 78) 80),(R u80 (R (R Z810 u72 72) u78 78) 80)⟩,⟨Z1934,(R (R Z6552 u28 28) u104 104),Z1934,Z1934⟩,Z3229,Z4508⟩,⟨⟨(R u88 Z1105 88),Z5700,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2259,(R Z6885 u10 10),Z2259,Z2259⟩,Z3530,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5094 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 (R u88 Z1212 88) 120),Z5817,(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2346,(R Z6995 u28 28),Z2346,Z2346⟩,Z3613⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5239,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1566,Z6052,Z1566,Z1566⟩,⟨(R u116 Z2642 116),(R Z7523 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3835⟩,⟨⟨(R u80 Z583 80),Z5486,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1797,Z6370,Z1797,Z1797⟩,(R u121 Z2963 121),Z4364⟩,⟨⟨(R u26 Z882 26),Z5596,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1993 7),(R Z6634 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341,Z4674⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5114 u84 84) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5839 u117 117),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2429,(R (R Z7097 u10 10) u28 28),Z2429,Z2429⟩,Z3661⟩,⟨⟨(R u71 Z329 71),(R Z5288 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1606,(R Z6106 u10 10),Z1606,Z1606⟩,⟨(R u116 Z2706 116),(R Z7614 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3878⟩,⟨⟨(R Z651 u93 93),(R Z5510 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u116 Z1847 116),Z6418,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z3057 121),(R Z4404 u93 93)⟩,⟨⟨Z942,Z5637,Z942,Z942⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6700 u108 108) u119 119),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3424,(R (R Z4764 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5146 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1381,Z5868,Z1381,Z1381⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z7141 u10 10) u108 108),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3732⟩,⟨⟨(R u65 Z430 65),(R Z5423 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1678 1),(R (R Z6168 u10 10) u119 119),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2789 62),(R Z7798 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4046⟩,⟨⟨(R u71 Z742 71),(R Z5535 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1902,(R Z6474 u104 104),Z1902,Z1902⟩,(R u126 (R u121 Z3151 121) 126),(R Z4455 u117 117)⟩,⟨⟨Z1049,Z5681,Z1049,Z1049⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z6843 u28 28) u104 104),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3500,Z4836⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5185 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6002,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7310 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3780⟩,⟨⟨(R u107 Z523 107),Z5447,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1744,(R Z6254 u28 28),Z1744,Z1744⟩,(R u57 Z2946 57),Z4230⟩,⟨⟨(R u1 Z823 1),(R Z5571 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1955,Z6572,Z1955,Z1955⟩,(R Z3234 u64 64),Z4532⟩,⟨⟨(R u88 Z1116 88),Z5707,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R Z2267 u43 43),(R (R Z6891 u10 10) u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3566,(R Z4900 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5061 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),Z5732,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2316 u46 46),(R (R Z6896 u10 10) u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3574⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5210,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1470 u30 30),(R Z6014 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2589 116),Z7336,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3789⟩,⟨⟨Z540,Z5453,Z540,Z540⟩,⟨(R Z1762 u106 106),Z6272,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z2952 121),(R Z4316 u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5577 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6592,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3318,Z4642⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5100 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5823,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7044 u10 10),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3619⟩,⟨⟨(R u7 Z306 7),Z5252,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1586,Z6074,Z1586,Z1586⟩,⟨Z2655,(R Z7548 u108 108),Z2655,Z2655⟩,Z3861⟩,⟨⟨(R u14 Z602 14),Z5492,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1818,(R Z6382 u104 104),Z1818,Z1818⟩,(R u57 Z3019 57),(R Z4373 u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5606,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z6652 u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3359,Z4706⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5122 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1360,Z5846,Z1360,Z1360⟩,⟨Z2435,(R (R Z7108 u10 10) u28 28),Z2435,Z2435⟩,Z3689⟩,⟨⟨(R u7 Z335 7),Z5297,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u80 Z1638 80),(R Z6124 u10 10),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2729,(R (R Z7736 u28 28) u104 104),Z2729,Z2729⟩,Z3883⟩,⟨⟨Z705,(R (R Z5517 u93 93) u117 117),Z705,Z705⟩,⟨Z1871,(R Z6434 u108 108),Z1871,Z1871⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4415 u93 93)⟩,⟨⟨(R Z964 u84 84),(R Z5643 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2128 121),(R (R Z6738 u10 10) u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3433,Z4782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5170 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1391,Z5962,Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R (R Z7154 u10 10) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3753⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z5430 u93 93),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1695 65),(R Z6196 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2848 u56 56),(R (R (R Z7845 u104 104) u108 108) u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4139 u84 84)⟩,⟨⟨(R u80 Z790 80),(R Z5541 u93 93),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R Z1923 u117 117),(R Z6534 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3199 126),Z4482⟩,⟨⟨Z1082,Z5688,Z1082,Z1082⟩,⟨(R u107 Z2241 107),(R Z6859 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3512,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5067 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1149 7),Z5741,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2323,Z6920,Z2323,Z2323⟩,Z3591⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5218 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z6030 u10 10),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2613,(R (R Z7357 u28 28) u104 104),Z2613,Z2613⟩,Z3818⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),(R Z5460 u117 117),(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨Z1768,(R Z6292 u119 119),Z1768,Z1768⟩,(R u121 Z2956 121),Z4340⟩,⟨⟨(R u65 Z856 65),(R (R Z5583 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z6606,Z1977,Z1977⟩,Z3323,Z4650⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5104 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),(R Z5828 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2417,(R (R Z7064 u10 10) u108 108),Z2417,Z2417⟩,Z3635⟩,⟨⟨(R u7 Z315 7),Z5261,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1598,(R Z6082 u104 104),Z1598,Z1598⟩,⟨(R u116 Z2694 116),(R Z7589 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3866⟩,⟨⟨Z612,Z5498,Z612,Z612⟩,⟨Z1823,(R Z6398 u119 119),Z1823,Z1823⟩,(R u57 Z3031 57),(R Z4392 u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5628 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2052,Z6664,Z2052,Z2052⟩,Z3382,(R Z4720 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5130 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,(R Z5853 u117 117),Z1368,Z1368⟩,⟨(R u107 Z2440 107),(R (R Z7130 u10 10) u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3707⟩,⟨⟨(R u1 Z398 1),Z5305,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6136 u10 10),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2740,(R (R Z7743 u28 28) u104 104),Z2740,Z2740⟩,Z3984⟩,⟨⟨(R u7 Z722 7),(R Z5524 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1888,(R Z6456 u28 28),Z1888,Z1888⟩,(R u116 Z3106 116),Z4422⟩,⟨⟨Z973,(R Z5649 u117 117),Z973,Z973⟩,⟨(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R (R Z6744 u10 10) u108 108),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58)⟩,Z3454,(R Z4815 u93 93)⟩⟩,⟨⟨⟨Z162,(R (R Z5174 u84 84) u117 117),Z162,Z162⟩,⟨Z1427,Z5980,Z1427,Z1427⟩,⟨(R u121 Z2541 121),(R (R Z7164 u10 10) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩,⟨⟨Z493,Z5437,Z493,Z493⟩,⟨Z1706,(R Z6216 u104 104),Z1706,Z1706⟩,(R u57 Z2939 57),(R Z4170 u84 84)⟩,⟨⟨(R u80 (R (R Z806 u72 72) u78 78) 80),(R (R Z5562 u93 93) u117 117),(R u80 (R (R Z806 u72 72) u78 78) 80),(R u80 (R (R Z806 u72 72) u78 78) 80)⟩,⟨Z1928,(R Z6546 u28 28),Z1928,Z1928⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z4498 u117 117)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),Z5693,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u42 Z2256 42),(R Z6878 u108 108),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3522,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5072 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1167 71),(R Z5748 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2342,(R Z6961 u28 28),Z2342,Z2342⟩,Z3596⟩,⟨⟨(R u14 Z267 14),(R Z5229 u93 93),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1560,Z6046,Z1560,Z1560⟩,⟨(R Z2635 u52 52),Z7493,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩,⟨⟨(R u80 Z577 80),Z5482,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1791 u43 43),(R Z6364 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2960 121),Z4347⟩,⟨⟨Z877,Z5592,Z877,Z877⟩,⟨(R u7 Z1987 7),(R Z6626 u119 119),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3333,Z4666⟩⟩,⟨⟨⟨Z35,(R (R Z5110 u84 84) u93 93),Z35,Z35⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5834 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u43 43),(R (R Z7090 u10 10) u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3647⟩,⟨⟨(R u71 Z326 71),Z5285,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1603 u93 93),(R Z6098 u119 119),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2700 116),(R (R Z7593 u28 28) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3875⟩,⟨⟨(R Z647 u78 78),(R Z5505 u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1831,(R Z6411 u28 28),Z1831,Z1831⟩,(R u121 Z3048 121),(R Z4400 u93 93)⟩,⟨⟨Z932,Z5633,Z932,Z932⟩,⟨Z2083,(R (R Z6686 u104 104) u119 119),Z2083,Z2083⟩,Z3388,(R (R Z4754 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5136 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1373,Z5862,Z1373,Z1373⟩,⟨Z2454,(R (R (R Z7136 u10 10) u28 28) u119 119),Z2454,Z2454⟩,Z3713⟩,⟨⟨(R u65 Z422 65),(R Z5418 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R Z6148 u10 10),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2777 62),(R (R Z7755 u28 28) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4022⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5528 u93 93) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1897,Z6468,Z1897,Z1897⟩,(R u62 (R u57 Z3129 57) 62),Z4447⟩,⟨⟨Z1044,Z5661,Z1044,Z1044⟩,⟨(R u107 Z2233 107),(R Z6814 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3489,(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5179 u84 84) u117 117),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5996,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2556 u117 117),Z7176,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3775⟩,⟨⟨(R Z518 u43 43),Z5442,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u42 Z1726 42),Z6244,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u57 Z2943 57),Z4196⟩,⟨⟨Z811,(R Z5567 u93 93),Z811,Z811⟩,⟨Z1937,(R (R Z6554 u28 28) u108 108),Z1937,Z1937⟩,Z3231,Z4510⟩,⟨⟨Z1108,Z5701,Z1108,Z1108⟩,⟨Z2260,(R Z6887 u10 10),Z2260,Z2260⟩,Z3534,Z4893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5095 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z5818,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2347,(R (R Z6996 u28 28) u104 104),Z2347,Z2347⟩,Z3614⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5241,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1574,Z6056,Z1574,Z1574⟩,⟨(R u116 Z2643 116),(R Z7525 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3854⟩,⟨⟨(R u80 Z584 80),Z5487,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u107 Z1799 107),Z6374,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z2964 121),Z4368⟩,⟨⟨(R u26 Z884 26),Z5597,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1995 7),(R Z6636 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351,Z4686⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5115 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,Z5841,Z1341,Z1341⟩,⟨Z2430,(R Z7098 u10 10),Z2430,Z2430⟩,Z3663⟩,⟨⟨(R u71 Z330 71),Z5290,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6108 u10 10),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7623 u104 104) u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3879⟩,⟨⟨(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),(R Z5513 u93 93),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨Z1848,Z6424,Z1848,Z1848⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z943,Z5638,Z943,Z943⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6708 u119 119),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3425,(R Z4766 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5147 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1384,(R Z5871 u117 117),Z1384,Z1384⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7146 u10 10),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R u65 Z431 65),(R Z5425 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1680,Z6172,Z1680,Z1680⟩,⟨(R u62 Z2790 62),(R Z7799 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5536 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1919,(R Z6476 u104 104),Z1919,Z1919⟩,(R u126 (R u121 Z3156 121) 126),Z4462⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5683 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z6844 u28 28) u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3501,Z4842⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z5186 u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1459,Z6004,Z1459,Z1459⟩,⟨(R (R Z2582 u52 52) u58 58),Z7320,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3782⟩,⟨⟨(R u107 Z526 107),Z5448,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1750,(R Z6256 u28 28),Z1750,Z1750⟩,(R u57 Z2947 57),Z4248⟩,⟨⟨(R u1 Z828 1),(R Z5572 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1957,Z6576,Z1957,Z1957⟩,(R Z3235 u64 64),(R Z4540 u117 117)⟩,⟨⟨Z1119,Z5726,Z1119,Z1119⟩,⟨Z2295,(R Z6892 u10 10),Z2295,Z2295⟩,Z3568,Z4903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23652 ok23652)
