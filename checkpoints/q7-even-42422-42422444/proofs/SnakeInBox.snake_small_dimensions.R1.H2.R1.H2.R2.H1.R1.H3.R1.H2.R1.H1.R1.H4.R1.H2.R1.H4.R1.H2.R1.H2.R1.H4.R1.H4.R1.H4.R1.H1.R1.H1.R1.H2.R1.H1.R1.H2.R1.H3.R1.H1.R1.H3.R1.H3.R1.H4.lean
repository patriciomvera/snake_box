import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s11956 : Store4 := (node (node (node (node (node (lf 155653) (lf 8120901719) (lf 13422362648) (lf 963880277192015936)) (node (lf 1802397) (lf 129757741858980) (lf 125358016593996) (lf 138002668585002)) (node (lf 12349489300) (lf 2023603) (lf 963880277192015896) (lf 101166881308680)) (node (lf 57730333810761) (lf 3195163) (lf 963882476215304232) (lf 91264163037210))) (node (node (lf 79791760605864921497911300) (lf 52232909840411) (lf 119857237147676) (lf 1053967664244621376)) (node (lf 56628540153895) (lf 66527500755017) (lf 128658162139236) (lf 138004682096714)) (node (lf 3959775259) (lf 16577781975) (lf 85765799608348) (lf 122052099489800)) (node (lf 1062970472298815684) (lf 3260743) (lf 900814488306450476) (lf 8781442903887011250214))) (node (node (lf 1543675923) (lf 14832853205) (lf 116559775957036) (lf 16844423176)) (node (lf 57727649128457) (lf 7315742765) (lf 128649974317080) (lf 82465117093896)) (node (lf 1613893) (lf 1711431637323710524) (lf 900805692213428252) (lf 107756703137804)) (node (lf 14027432137) (lf 3514795) (lf 1026920777309962294) (lf 101166881488944))) (node (node (lf 1677910025) (lf 1859683) (lf 15301640250) (lf 137999715434522)) (node (lf 11812577444) (lf 16040960177) (lf 4295442456) (lf 114354578210824)) (node (lf 1646665) (lf 3178761) (lf 116553870164008) (lf 675621309711040532)) (node (lf 121510599237781) (lf 3506553) (lf 117653516058682) (lf 972885277557702724)))) (node (node (node (lf 548883) (lf 8120901717) (lf 15301640216) (lf 963882476215304256)) (node (lf 237593) (lf 57731273252903) (lf 125358553464916) (lf 138000521019440)) (node (lf 3691307031) (lf 1728691) (lf 963882476215304216) (lf 114361557975048)) (node (lf 119311039013061) (lf 3244321) (lf 1035953265466703912) (lf 118754235842586))) (node (node (lf 42334217805837) (lf 137453719216338) (lf 136349911810076) (lf 9150539933640156676168)) (node (lf 1884327) (lf 66527500738601) (lf 85764591550488) (lf 1130534363252768862)) (node (lf 4362575917) (lf 13872496543863466164312) (lf 1053928081825529884) (lf 972891874627551240)) (node (lf 129757137707204) (lf 3293515) (lf 1026915279751872556) (lf 101166210678822))) (node (node (lf 10182728842672787832836) (lf 14832803997) (lf 136350985551916) (lf 16845832200)) (node (lf 58827831861283) (lf 1941739) (lf 963864884028997656) (lf 82468069883912)) (node (lf 125907840344261) (lf 2105581) (lf 1035913683047809052) (lf 90166933094412)) (node (lf 6107603027) (lf 3506533) (lf 954863182198341686) (lf 107764488126532))) (node (node (lf 50031738724379) (lf 15772459235) (lf 13690830912) (lf 16844898330)) (node (lf 3288719399) (lf 15906513073) (lf 125351036928024) (lf 90164919828488)) (node (lf 40136939708425) (lf 3260685) (lf 128649974464552) (lf 882786895388688404)) (node (lf 990909030104334484) (lf 3391869) (lf 128649974513722) (lf 972891874627551302)))) (node (node (node (lf 1409392645) (lf 5973286937) (lf 10469310492) (lf 963886874261880896)) (node (lf 2885984291) (lf 135255904018658) (lf 119861129461846) (lf 1130534360165761072)) (node (lf 135802102669463) (lf 958549) (lf 1117009263874179096) (lf 107757106135048)) (node (lf 12175256455500821782594) (lf 3195179) (lf 819749694476828716) (lf 792723701350400036))) (node (node (lf 1140957193) (lf 6241869909) (lf 524328) (lf 9150611991234194735176)) (node (lf 22542605918217) (lf 59930564976683) (lf 918820090991050776) (lf 2818670600)) (node (lf 4362559535) (lf 136905775325369) (lf 8412490002516081475612) (lf 81366679191564)) (node (lf 6376005711) (lf 3424597) (lf 8633995055385167888428) (lf 96761721258026))) (node (node (lf 47832447000599) (lf 778327) (lf 119858981978166) (lf 138003608223752)) (node (lf 1417261) (lf 1941709) (lf 100059450884120) (lf 999881586956746760)) (node (lf 125358017413317) (lf 974959) (lf 94561892663336) (lf 6979665932)) (node (lf 14698602707) (lf 3285391) (lf 1053942375476887606) (lf 107764488405060))) (node (node (lf 1270064576834265106) (lf 59930430971973) (lf 15435874368) (lf 16845176858)) (node (lf 385063) (lf 140753327751344) (lf 112155286831128) (lf 792724797103849480)) (node (lf 57730333745223) (lf 3244303) (lf 117653516058664) (lf 972858890352525332)) (node (lf 103367511432038939215151126) (lf 3506557) (lf 1117002666804314170) (lf 118754235842634)))) (node (node (node (lf 319495) (lf 136903762043081) (lf 10469507100) (lf 1117009263874179136)) (node (lf 1351717) (lf 1108016365720846502) (lf 126458467762266) (lf 138004682096710)) (node (lf 1107986675685179542) (lf 8121147447) (lf 1117010363385823256) (lf 107759119400968)) (node (lf 44535388921925) (lf 3350935) (lf 981879282807029804) (lf 91264431505446))) (node (node (lf 139273) (lf 761933) (lf 15704342568) (lf 8486529211176512684116)) (node (lf 57727112241161) (lf 137454927315179) (lf 1053928081825431576) (lf 81365605449736)) (node (lf 532541) (lf 2056427) (lf 900805692213379100) (lf 81370839941132)) (node (lf 6375989319) (lf 3440987) (lf 900819985864540214) (lf 12348882986))) (node (node (lf 1491095) (lf 1827030) (lf 13422362682) (lf 138004682096652)) (node (lf 24741897609229) (lf 15906480301) (lf 963870381587218456) (lf 2818785288)) (node (lf 98530627489893313900199942) (lf 3187075) (lf 100059853537320) (lf 12348637196)) (node (lf 102762974726248130400518164) (lf 3375481) (lf 8412697182392592056374) (lf 114361557975114))) (node (node (lf 15944730714125) (lf 107598678076771388835266596) (lf 126457259802696) (lf 138000520839210)) (node (lf 1450156) (lf 13651122103079349665842) (lf 125351036977176) (lf 4697964552)) (node (lf 44535120437257) (lf 3211543) (lf 1026930672914726952) (lf 82470351978518)) (node (lf 1108007568553951382) (lf 327704) (lf 1026940568519524410) (lf 1108007568553951382))))) (node (node (node (node (lf 286725) (lf 5973401625) (lf 13690830872) (lf 1026930672914726976)) (node (lf 14765236372) (lf 1892455) (lf 128656551526476) (lf 138003608223786)) (node (lf 11946721428) (lf 2056419) (lf 1026930672914726936) (lf 96764002959368)) (node (lf 48933703852041) (lf 3244315) (lf 963886874261880872) (lf 91264431472666))) (node (node (lf 24740957921293) (lf 50033349713947) (lf 125354795368476) (lf 1053968763756265536)) (node (lf 88858040197222780681601030) (lf 66527500754985) (lf 136354743648356) (lf 1130525566220091472)) (node (lf 4362575931) (lf 16577781943) (lf 85766202261532) (lf 6979895304)) (node (lf 120960239378628) (lf 3342663) (lf 918828887084367916) (lf 101166210400294))) (node (node (lf 1812111379) (lf 14832853197) (lf 119858310889516) (lf 16844537864)) (node (lf 10920940892388331913224) (lf 7315693645) (lf 94561892663320) (lf 82466190835720)) (node (lf 55530505183301) (lf 2105595) (lf 918820090991345692) (lf 4697833484)) (node (lf 14027423944) (lf 3391845) (lf 1116992771199549494) (lf 101166881767472))) (node (node (lf 5972893719) (lf 6913040483) (lf 15435874362) (lf 16844668954)) (node (lf 15839133869) (lf 17248936145) (lf 109955995090968) (lf 122052099129352)) (node (lf 44535120453701) (lf 3227913) (lf 117653516009512) (lf 7969669061156398088212)) (node (lf 119311307415701) (lf 3187075) (lf 119852807749690) (lf 107759119417412)))) (node (node (node (lf 548899) (lf 5973385241) (lf 15435874328) (lf 981896874993221696)) (node (lf 532509) (lf 61029808136231) (lf 126458065109076) (lf 138000521052208)) (node (lf 101717107957911) (lf 1126035161941164210) (lf 1026932871938015256) (lf 118759604551688)) (node (lf 13960290500) (lf 3227943) (lf 1117018059967332392) (lf 6494001601647080685604))) (node (node (lf 9887652997286160605188) (lf 137453853434066) (lf 11543085096) (lf 9150548940839411433544)) (node (lf 15436529831) (lf 57731139051561) (lf 774704900767711256) (lf 81365202731016)) (node (lf 4362575901) (lf 1693419988264583272) (lf 774704901707366428) (lf 114356189265928)) (node (lf 1062970472298815684) (lf 3342667) (lf 1035922479140831276) (lf 1071957877524906022))) (node (node (lf 14295474325) (lf 14832738461) (lf 12214288438) (lf 16844898312)) (node (lf 10994520702001000833058) (lf 15906726093) (lf 1026915279751708696) (lf 82468338319368)) (node (lf 125908377215173) (lf 2105565) (lf 1053928081825726492) (lf 101166210138124)) (node (lf 5839151123) (lf 3539301) (lf 981884780365217846) (lf 107764488159300))) (node (node (lf 1270046982634954770) (lf 15772475619) (lf 14227767360) (lf 16844931098)) (node (lf 401455) (lf 17248690353) (lf 128649974464536) (lf 999889283538255880)) (node (lf 48933703852103) (lf 3293453) (lf 109955995140136) (lf 81368558288916)) (node (lf 1761367) (lf 3416479) (lf 136347495432250) (lf 114356189265990)))) (node (node (node (lf 4630683653) (lf 8120901657) (lf 94568469331996) (lf 981901273039798336)) (node (lf 2886000675) (lf 130857387704486) (lf 126458199326806) (lf 16844931142)) (node (lf 828762948696850582) (lf 991351) (lf 981902372551442456) (lf 936856480001851400)) (node (lf 12175328513094859710530) (lf 3244331) (lf 94562295431212) (lf 972867686445547556))) (node (node (lf 139277) (lf 6241869901) (lf 13690830888) (lf 9150620998433449492552)) (node (lf 57727112241189) (lf 61030076604459) (lf 963856087935844376) (lf 12348129288)) (node (lf 532539) (lf 140754200477912) (lf 819740897981153308) (lf 81368558239756)) (node (lf 5302214727) (lf 3490133) (lf 9150548925446248644652) (lf 96761989693482))) (node (node (lf 10256632912558071889926) (lf 6376087639) (lf 125356540198966) (lf 16845176840)) (node (lf 26941055131685) (lf 1941677) (lf 100059853537304) (lf 82470351585288)) (node (lf 125358554284229) (lf 909407) (lf 94562295316520) (lf 96764002959372)) (node (lf 102762974726248130400632900) (lf 3482023) (lf 1116992771199598646) (lf 114361557975110))) (node (node (lf 1286173) (lf 107598678076773038304280644) (lf 15704342592) (lf 138004682096666)) (node (lf 909359) (lf 974947) (lf 116553870213144) (lf 91264163037192)) (node (lf 48933166964745) (lf 3326223) (lf 119852807749672) (lf 747680004065935382)) (node (lf 119311441748119) (lf 3359103) (lf 981896874993221690) (lf 972891875701358672)))) (node (node (node (lf 581639) (lf 136354006221012) (lf 109961632350236) (lf 1026940568519524416)) (node (lf 55528357437477) (lf 66527500755045) (lf 128657491050586) (lf 138002668585034)) (node (lf 1107986125593821334) (lf 16712130791) (lf 1117012562409111576) (lf 4966629384)) (node (lf 44535388921869) (lf 3547567) (lf 1026915279751823404) (lf 999890383049932838))) (node (node (lf 3288473609) (lf 761885) (lf 16643981352) (lf 9150566962934502342742)) (node (lf 26940786647049) (lf 137454793089250) (lf 3892641816) (lf 81368826675208)) (node (lf 532529) (lf 2056411) (lf 918820090991296540) (lf 82465117093900)) (node (lf 7449731143) (lf 3318163) (lf 918834384642457654) (lf 107757106135082))) (node (node (lf 1753239) (lf 14967062742) (lf 13690830906) (lf 137998641610772)) (node (lf 26941055082509) (lf 1957999) (lf 981884780365135896) (lf 96760244682760)) (node (lf 98531217785703672605851654) (lf 3195139) (lf 1035927976698888232) (lf 114361557975052)) (node (lf 119311307530437) (lf 3408249) (lf 109955995140154) (lf 12348883018))) (node (node (lf 1946329101) (lf 107598678076773038304034852) (lf 136352864600136) (lf 16845832234)) (node (lf 1499315) (lf 2056439) (lf 126450682822680) (lf 4966400008)) (node (lf 57730333745221) (lf 3227927) (lf 1035937872303685672) (lf 972859989864153110)) (node (lf 1777753) (lf 11543085080) (lf 1035947767908483130) (lf 1777753))))) (node (node (node (node (lf 548869) (lf 66526426882073) (lf 14227767320) (lf 1117002666804314176)) (node (lf 14765236372) (lf 61029942616135) (lf 136353133035596) (lf 16845176874)) (node (lf 12349374612) (lf 1859795) (lf 1117002666804314136) (lf 107764488110088)) (node (lf 57729796874249) (lf 3277083) (lf 1026937269984591912) (lf 999890383049900058))) (node (node (lf 42333143965709) (lf 12765570287955625001034) (lf 126454307012636) (lf 8412634141893413404744)) (node (lf 88859811120685952352403462) (lf 57731273269289) (lf 136354877866086) (lf 138002668781648)) (node (lf 4094124077) (lf 16577650871) (lf 918820090991149084) (lf 130849266253832)) (node (lf 129756332400836) (lf 3195211) (lf 954857684640202796) (lf 101166210433062))) (node (node (lf 1812127763) (lf 14832853149) (lf 125355869110316) (lf 16844668936)) (node (lf 58827831877675) (lf 7315693613) (lf 94562295316504) (lf 101165136265224)) (node (lf 55531042086981) (lf 2056429) (lf 981870486714056732) (lf 4966268940)) (node (lf 1728595) (lf 3424613) (lf 900819985864589366) (lf 96764003139632))) (node (node (lf 1677893641) (lf 7181475939) (lf 15704342586) (lf 138000520839194)) (node (lf 15839109284) (lf 17248936113) (lf 116553870163992) (lf 747687700647411720)) (node (lf 48933166964805) (lf 3293449) (lf 119852807700520) (lf 747678904554307604)) (node (lf 990910679573217476) (lf 3219847) (lf 125351036977210) (lf 936856481612562500)))) (node (node (node (lf 9518817198302440767492) (lf 66526426865689) (lf 15704342552) (lf 1026932871938015296)) (node (lf 532505) (lf 131407143526567) (lf 128657088397396) (lf 1130525564072607792)) (node (lf 101717107859607) (lf 991349) (lf 963886874261880856) (lf 12348882952)) (node (lf 58829979623499) (lf 3309863) (lf 1117019159478976552) (lf 747687705076613156))) (node (node (lf 9887797112474236461060) (lf 1810525) (lf 12214255656) (lf 8486529204579442917448)) (node (lf 15436529831) (lf 66527500509225) (lf 819740897712504856) (lf 82464848576520)) (node (lf 4094009373) (lf 1693419988264583256) (lf 774704902110019612) (lf 999917870841004040)) (node (lf 5436465227) (lf 3375445) (lf 1053936877918748716) (lf 91266445000742))) (node (node (lf 14228357269) (lf 6376087639) (lf 12214337590) (lf 16844931080)) (node (lf 10994736881380318609451) (lf 15906726061) (lf 1053936877918584856) (lf 936831191234035720)) (node (lf 125908377247941) (lf 1941725) (lf 1116978477548437532) (lf 96760244813836)) (node (lf 14430150867) (lf 3359083) (lf 1026920777310011446) (lf 936856486981271620))) (node (node (lf 1270064574820999186) (lf 128658297356515) (lf 14630469696) (lf 138002668584986)) (node (lf 3154468903) (lf 140753462198480) (lf 136347495383064) (lf 90166933094408)) (node (lf 57729796874311) (lf 3162383) (lf 112155286831144) (lf 81368826724372)) (node (lf 48934106488855) (lf 3441021) (lf 954873077803057210) (lf 999917870841004102)))) (node (node (node (lf 73735) (lf 119311441764553) (lf 100066027552796) (lf 1026937269984591936)) (node (lf 3422904355) (lf 135255434215590) (lf 136353804124246) (lf 138002668585030)) (node (lf 1107986675685277862) (lf 8121147495) (lf 1026938369496236056) (lf 972885277557686280)) (node (lf 12175328519692063694914) (lf 3260715) (lf 918828887084318764) (lf 792724797103882278))) (node (node (lf 3288473613) (lf 6241869853) (lf 15301640232) (lf 7896161338824648720460)) (node (lf 26940786663433) (lf 13355929156955920744490) (lf 981870486713761816) (lf 4966154248)) (node (lf 532535) (lf 140754200477880) (lf 819740898383806492) (lf 81368826675212)) (node (lf 6375989323) (lf 3359063) (lf 8634103141776224976940) (lf 96764002959402))) (node (node (lf 10256777027746147745798) (lf 14967062742) (lf 126456051843126) (lf 138004682096648)) (node (lf 26941055131661) (lf 15906676941) (lf 918834384642424856) (lf 1071939182068416520)) (node (lf 125358554316997) (lf 210014640652382) (lf 954857684640038952) (lf 107764488110092)) (node (lf 102762974726248130400632852) (lf 3359091) (lf 7822338321638029361206) (lf 118759604551750))) (node (node (lf 1946378261) (lf 107598678076773038304280612) (lf 16643981376) (lf 1130525563401519142)) (node (lf 1450033) (lf 974931) (lf 117653516058648) (lf 91266444738568)) (node (lf 57729259986953) (lf 3227925) (lf 125351036977192) (lf 828753600967917590)) (node (lf 135804250415255) (lf 3383707) (lf 1026932871938015290) (lf 999917871512141912)))) (node (node (node (lf 40134926082057) (lf 136354006221000) (lf 112160655638556) (lf 1053962166686400576)) (node (lf 15369347237) (lf 57731273498697) (lf 136354072559706) (lf 138003608223818)) (node (lf 16711622839) (lf 16712130775) (lf 1053967664244621336) (lf 114354578571272)) (node (lf 42336231399437) (lf 3211591) (lf 1035922479140782124) (lf 792724798580326438))) (node (node (lf 5435957257) (lf 6241820749) (lf 11543199788) (lf 9150621013826612281444)) (node (lf 57727649128485) (lf 7315742821) (lf 4295295000) (lf 972858889278226440)) (node (lf 4765294659) (lf 892989) (lf 981870486714007580) (lf 91262015455244)) (node (lf 7449862223) (lf 3440993) (lf 954863182198292534) (lf 118754235842602))) (node (node (lf 14362787991) (lf 778321) (lf 14227767354) (lf 137998775959574)) (node (lf 33538393350157) (lf 16040943847) (lf 1026920777309929496) (lf 4697833480)) (node (lf 98531217821735768226848774) (lf 3252619) (lf 4295442472) (lf 12348882956)) (node (lf 117112149942421) (lf 3424633) (lf 112155286831162) (lf 118759604682840))) (node (node (lf 1286292) (lf 125909316706469) (lf 116561923440716) (lf 16844898346)) (node (lf 12416491669) (lf 2023651) (lf 128649974513688) (lf 114354578341896)) (node (lf 48933166948361) (lf 3277079) (lf 1117002666804314152) (lf 91262283989018)) (node (lf 66526426882133) (lf 12214255640) (lf 1053962166686400570) (lf 66526426882133))))) (node (node (node (node (lf 286739) (lf 5973385289) (lf 14630469656) (lf 954875276826345536)) (node (lf 4362313753) (lf 61029942616103) (lf 119860995244116) (lf 138004682096682)) (node (lf 1499191) (lf 1859763) (lf 954875276826345496) (lf 12348604424)) (node (lf 57730333745161) (lf 3293467) (lf 1053958868151468072) (lf 12348882970))) (node (node (lf 42333143932933) (lf 137453853442267) (lf 128653330300956) (lf 8633995070778330677320)) (node (lf 1491111) (lf 66527500738633) (lf 136355146301546) (lf 138003608305758)) (node (lf 4094124061) (lf 2039929) (lf 954848888546983964) (lf 122052099522568)) (node (lf 129757137731789) (lf 3260747) (lf 981879282807078956) (lf 999900283486847014))) (node (node (lf 1220629) (lf 14832804045) (lf 128654404042796) (lf 138000520839176)) (node (lf 58827831894059) (lf 7315497005) (lf 918828887084204056) (lf 882787994900283400)) (node (lf 117111747322053) (lf 2056413) (lf 1026906483658850332) (lf 118753161592844)) (node (lf 5839167571) (lf 3457381) (lf 918834384642506806) (lf 972874283515314224))) (node (node (lf 5972893705) (lf 15504023779) (lf 16643981370) (lf 16845832218)) (node (lf 3288719403) (lf 16040730801) (lf 117653516009496) (lf 792723697592205320)) (node (lf 57729259987013) (lf 3178765) (lf 125351036928040) (lf 81366679240724)) (node (lf 990910679573217428) (lf 3375485) (lf 126450682822714) (lf 972885278631592004)))) (node (node (node (lf 1409359877) (lf 8120901705) (lf 16643981336) (lf 1053954470104891456)) (node (lf 1297071878934036496) (lf 135805726941351) (lf 136353669906516) (lf 138000521297968)) (node (lf 135802102669479) (lf 958565) (lf 1053958868151468056) (lf 107756837699592)) (node (lf 58829979607107) (lf 3522857) (lf 819749694074175532) (lf 90166933143588))) (node (node (lf 1216014783430656006) (lf 761947) (lf 475176) (lf 8634103157169387765832)) (node (lf 26940786663461) (lf 1925227) (lf 85766202163224) (lf 1744928776)) (node (lf 4362559543) (lf 1693419988130267224) (lf 7527046286976412385308) (lf 118754235842568)) (node (lf 5436465223) (lf 3391829) (lf 8412634126500250615852) (lf 972868785957175334))) (node (node (lf 30238247673875) (lf 778331) (lf 109963377180726) (lf 138002668584968)) (node (lf 10994736881380318601250) (lf 1941733) (lf 1116987273641295896) (lf 972859988789870600)) (node (lf 116561924391109) (lf 140754267504860) (lf 8412634117704157593628) (lf 4966400012)) (node (lf 14698586323) (lf 3457387) (lf 1035927976698970166) (lf 972885284000301124))) (node (node (lf 1270064576834273307) (lf 1876069) (lf 15301640256) (lf 138003608223770)) (node (lf 385067) (lf 140753462198448) (lf 109955995140120) (lf 91262283989000)) (node (lf 44535120453641) (lf 3211535) (lf 116553870213160) (lf 972858889278275604)) (node (lf 52232641372183) (lf 3473789) (lf 963880277192015930) (lf 118754235842630)))) (node (node (node (lf 188423) (lf 136903762043093) (lf 10469457948) (lf 1035944469373550656)) (node (lf 6644129827) (lf 135255904018598) (lf 125358956118106) (lf 138003608223814)) (node (lf 1107986675685277846) (lf 8121147479) (lf 1053959967663112216) (lf 999906875724562440)) (node (lf 1679437) (lf 3309867) (lf 954857684640153644) (lf 101166210170918))) (node (node (lf 5435957261) (lf 761941) (lf 15435874344) (lf 8634103159368411021388)) (node (lf 57727649128487) (lf 1126030764565946594) (lf 1035913683047514136) (lf 122052099014664)) (node (lf 483383) (lf 136905708208312) (lf 85766202408988) (lf 972858889278226444)) (node (lf 7449731147) (lf 3359067) (lf 100059853570102) (lf 12348637226))) (node (node (lf 10256777044238822162438) (lf 1827034) (lf 524346) (lf 16844537868)) (node (lf 33538124898341) (lf 15906676909) (lf 954863182198259736) (lf 91262015455240)) (node (lf 56630687899719) (lf 2105593) (lf 100059450884136) (lf 12348604428)) (node (lf 102762974726246480931749908) (lf 3252619) (lf 8486457137089800208438) (lf 12348883014))) (node (node (lf 1946378253) (lf 107598678058756990325784612) (lf 112163608428616) (lf 1130534359494672422)) (node (lf 35737416605737) (lf 811091) (lf 119852807749656) (lf 96760244813832)) (node (lf 57729796874309) (lf 3162391) (lf 128649974513704) (lf 972878684648833046)) (node (lf 1108007568621101266) (lf 10469212184) (lf 981901273039798330) (lf 1071975465952804952)))) (node (node (node (lf 79790579942186610048679940) (lf 136354006204616) (lf 116558702215196) (lf 1117012562409111616)) (node (lf 15302230181) (lf 57731273498665) (lf 126459138850916) (lf 16845176906)) (node (lf 16644513974) (lf 16712130743) (lf 774704900767809564) (lf 118753161953288)) (node (lf 44535388872717) (lf 3227975) (lf 1053936877918699564) (lf 792724800862027814))) (node (node (lf 663569) (lf 6241755165) (lf 11543248940) (lf 138003608412254)) (node (lf 57727112224777) (lf 7315742797) (lf 109955994943512) (lf 999880487445102600)) (node (lf 5033746499) (lf 761917) (lf 1053928081825677340) (lf 2818785292)) (node (lf 1712209) (lf 3490145) (lf 981884780365168694) (lf 882806693846089776))) (node (node (lf 1677910037) (lf 1585318752055656528) (lf 14630469690) (lf 1130500273559961622)) (node (lf 59926672416781) (lf 16040935654) (lf 1053942375476805656) (lf 4966268936)) (node (lf 98531217821735768159698950) (lf 3350935) (lf 112155286781992) (lf 118754235842572)) (node (lf 121510599237829) (lf 3449251) (lf 116553870213178) (lf 936856480001867844))) (node (node (lf 14765236372) (lf 129757741859012) (lf 119860458373196) (lf 16844931114)) (node (lf 12349489316) (lf 2023635) (lf 136347495432216) (lf 122052099260424)) (node (lf 57729259970569) (lf 3293463) (lf 954875276826345512) (lf 101166210138138)) (node (lf 5973401673) (lf 475160) (lf 954873077803057216) (lf 5973401673))))))
set_option maxRecDepth 524288 in
private def p11956 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf4c1e3433387ea0f3217dc3f106810be61f4834085770f9c1a042b987de0d0201cc3ed0681007e01c8015003d0a6600c8298856f0ce415d42278676089a114c33b0451097619c82b884ab0ce415b422b867608aa126c31b10150016002864a84470014329408f8712023a0dec0fd0f6d007e1b0801e83771aec03c86b4836f086418e833281e701dc03a8734819f048403580f3019d06be12b825903a208a20d6c2cd01c503ce1ca838481e30e641d540958382068201ec0050c9100be07981b7000a193401780050caa0d7c322402f867203c416f828305ce0cec01e867f0d360254349869f01de006c0d7816d005e0dc41eb839f04aa057201ec33905be0a0c17380050c8a00f4327864b0ca603bc0d6801b027e03d60b6882281e303c417380f4836f0d1407180050c8a191c00285570c8106c61c6855881eb0014328825d0c9d03ce002864281e3001432a83530ca1028e29981350a6d025601f869a807b001401f864e800b0014051400b8aa604cc2a84005812a002c00283390cca19ac07582df050618fc338400b8676095c005803c814700141b34095800a19a201ec00506d9002e17380050cda002c1738005068e0cec1a28657034e0ddc335400b85ce001433680050cd20ce401c82df0506002c0778005002a06bc0db802f06e20f5c1cf824d0cdd002e331800580720012004c819073900160028009007a0cec090813b0bc500160058689000a002c0d9868a8013001404a867c800b028c33d80f1000a0024075803d01e60dec1bf40f38676041c08682f90cba096c02280f2800b002407580a306720b7c141867d000a1a12051c03d044500260058009036e03d2004c00b01460d4433c800902ea1a3a07ac5cb0d21028e0df800b0685002600a800b01de00bc1b883d7073e0dbc1f28381007a0f8c0388009008a05641b9865e801703d400581b101460d440de83a4814706c40dc80a305ce06ea051c33b04ae1a8a005c0a3001603d401e835105f60e92111c33b0b7d028e00580150446028c017838b0016088c01e82fb86760bec2dfc12108bd088e07a801506720b7c17382230506196c35280ef02ea208a005c00b04ba0e960db86968017005412e800b014600bc1c5c36f07ca0e9419d8257007a1aa4341818f0d39002e0db800b0d050dde0cd847e831f04fc0c742fb86a61a1a0d8c1af036e06c214cc0ed102903c60db83770cce00541bb80f1005e00f419d830305f60a641c58659051617ec09085be8cb30dbc1f28381007a1a1c090865900dd19d61ce867387ca0e920d8c1b10d2d199e33a83530ced00f60db803c8cb704fc34d437786060bec19c837687230424225435f82420ce41598464836f0cec12b40f383d60d7a029c10900a502560d9867e807b00e4127869d007a093c35481b7002a03cc017836f07ca0e041c883a50d060acc0908095019e001c035403d807a093c34e82e70d1a1a9c34180e706720b7c14186970c7f00ec0d98004807b093c3518683049e002e34e833905be0a0c0d6803d002a03bc017836f06e20f941eb838107220e7c0058697002a05bc0ad434386860d14178455781aa155a126c1b1002a05bc126815c86e707ac02d43518d120b9c34a42238cf20b9c34040cd86e600ba04ac23502420acc11082230016033406781930c7e0d44096809487171a5c1a9869885f316fc343409783c6087a04ac097012a0b1c17c436787160d9c339418f85660652051c0ef0145002e07781210012002c038818f019d172e1a9868c800b03040ba8015000916fe1a98682837706ec34c81b30d41155e09d81210b2503c607980f10ced0eee02581e8871b04cc2ab437b826a0dea1bfc33b0b9604dc2f1425583d609521bbc29505bd0d960308039016a03a402940a381e61a1a029c01500a60eec1c680a3000e000c1bb4053802a0d941bf8052837b06f4409437b867604cc2df435b86f60e0a006c00d005e205c1ad439787760e5a1d1c39907450f8e090867886c30d8404743dd8242032a1e8c30d07b90e561e883948717190c1c5867086d70e5c1dd836a8717200432d838b017e0f8c33348018c860ce40328800903b0264081480189d604cc27e4661865613061a083db07d60fa21f1c0fd0cc10f76189832a87ab0f7c1ee438b86720e2c04684c0875f0fac1d7438b867215da1b6c67306a619ba1b3c663056619aa1b1c3d707150d861c483d706c50d7e00b802f103a015a17cc2f9068220041ea435d87ca0e42016c077005e00b41b683e306cd06ee0db81bb0d250d661d1802f06be0dca010c371005d0016017836d06e20d641ae8361073e00140104823805e056c1b8882187ae0e7a40fc13f03de057a029c01f0002014a1bdc3d706f520761bd83d706e10016002815a90370f441c2481987ca0e0240bc3e506dd196603b865886ef014c00f837707c60d8240ac0930145204e0dc86989023047419a480f828e091c0f2480d81f60402405c357066520260e682490096079a196c30d06591ca6168834e87630f7c1d843b787ea0eda1dac3f507690ef612f83dd07be0ef20c0c1810e5205b438f418182d61cac0b8871c82d706040b58722900f0e841bec3d106f920161a083c507be0fb2401c24b069d20061fa83e68fff0c3419582750ffb0f6c1e1c3eb07850fce1fa83f28ff70c1417f87f9814e0a52194c30d0651) (ReplayFast.packedGroup 6 0x82c3148510820b012c08245b3820a040c07d811e840f16cc30282070c3116ce10485b28b93177c09b85c88b8704d409985c28caf092c1b845158626195a0a3c2010426145204ac2d1028e025232bc2bd013619b20ecc265057a07622b8c65704e90fbe15e83ee8a270aa42b843c98402084c289438d842a0e320ecc2a9079106ae16881aa837f05140ec81be8cdb0aa41f745b1861e16c21f7c3290ffa0fba335c11f020119a608e83aa84330c7410c880a8ccf0d5c18f88108b6b093c12885128b6316d401c45af8b5e16c22b9c5a7013615ca314c2110c51199616780ae8c9f023428343bd877a0cb21d9c267076518ee0c681808417082c28845b3841e17fa288c505040e14421ddc2370c9d0dd6186837484ff0924167827f060a0eea267c4cf040616ca28dc51b040618ea280c2130402083c280465585aa19521bbc1cd042e0dda331c22f0a89197e0a081e887db0c341f6465d86420c2a1e0c2bd0781196e11c823b0a9d0dae15e836b0b7d19660e483108c6f05141c943c981361ffa1e0c2c10b5107660ec83c886230c441e045af857a16ba2dac361037d16c62da82c5058616c22dac5b5058e18da2d7c2c1057e16ba32bc7fd065d07661a281d885230c841484589900a09d2150c2ad0542162225cc08b09710dfe104832f04960f6c1d7837e86ef0c740fb4181862608241bb818085fb0c1417e81f68cab05242ab465387b60caa1c4c181039208241c44181839208920b5c18102d5193e10481d8831707040a4818a89eb0be41ed83d082af13d40ab84fa8c9b0c4c3ff450d87b60ca2075c2010a190006075800084c70a6c13141bf857a19320c1c1bf030507e60ba81f8830f193c0c34651848606a21eec0ef07b9063e0d9818e84f3006c13c46438496190a17fc31d05fd057e15e815e87eb0b1c1fa401f853e026c16283b0801f0194007801e8033024c00c464d828a057a0c1c16f02f106060c1818082d7060c395816b0e5d060e326818285a70b4c07c463f858609ca131c31504c618fc1954649846207240e9418582d21f920bfc07b00ea1d1a0bcc18502f205fc3f54297843e087412381cd03d107e60b68296830b1f7c0c287e282fb0c1417e81f882cb0594383817d0f9105960b981650e0905ee18b832c82e305c40bd870e830f19243f081870fc519260be86488c9f05a40ba81730fcd19360b9816f02ea1fca325c72302ca1c62324c17f0fdd060e3248183030a1fba324c7e9030e1faa14bc1670e2503a613282bd04e902be133828080a702bc37a403b807602d4074806100a50a4e14b82fd0525191e0b487cc8c8b01ec03a874286ab0c4c1aa464385b206aa320c2490775124624886ab00ee1ae2248c07b00ea1aba1c3c34f0e0d0da6167827e809f0b14248400d809e00321a7c16f02f21f22076c1c703a5039e38580630d89032e18d83aa815f02bc381402b848a0d3a001c2670529000609080d5000601ac00080070195000e1c3881b072e0da41ee8003005501c611080708197039c0654057808a015a00cc0ed003118fe1ed83c304e517ee0e685cb864a0c2a2acc2c30ab116fe13282728ab3050c15382728aaf099c13f4225845e093c11245338f721d7406a87c2860f0bf40dd40ff85020c1c07f4491813609ea1f5c24f09210bfe17f825904550e661cc83ea89830b04162842706ce108a241c24b034d0f3616383cc888b0f6c19743f585860afc2228367088d0f3e16b83ce87c70f5c09083e281070924025808287e30fc421a829b086d0fc615182a9093d0dd61ba8038878f0f1c12c822687df099413a43d787ae01dc1eb80750e610e0611b838087db00e41ea838487030c3410482fb00720d141c043cd85820b141e643eb841607240ea43e784820f9a1f4c0fd00f90f9e0e7822887cb0d3404043e387c604243b0807b0e750f8e3b2807b0e790f7e16980e287af1cfc03d876687a704dc099844c879f027407243cd89060d9c24043c783a208a21e2c20909190f061cc81d286f70c341bd43bf836604fc0ae867503290a2e15087f70f5e0a2c3f7436b8ffa0caa0afc26502bd032e06a802b06d6032a1dcc04500d5024604880d901950ece191830a8763098c13a43ab86ae0cd21d2c1cf101d0e7e0e781e487370b4c1a74399868a0bea1cac241039e079a1c9c3af078609cc17b81d2871f0274081434385720d0c15a438d839a079a1c5c34507c20cb21c4c3b9076207521c2c31306590e061ea81d505ea0cb2199c33305750dfe10481d5010b011c042437b89820ca21bbc3b906eb0f541964373802e07bc13c880700ad0dc616c81a8803f04ec00f42e185c20d3a136c26d06150dbe124834e86db03ec07f436785920a62175c26904fd0ba617582e9069d0c0616980e4853309a415b41bb85920ada089c1130725033e03c80ce823303f40dd411386c60a62067c043019d00ce0898301023100b6019802c819f03bc0674279836a207a0b5c18302d509de187827682bf0c3c13c415b8036056a0acc01b02b1057600d815e814b006c0ae40198032029202bc01700ad015600b805483b30c440ec41d78622075a0eac31103a90cae186832a865f0c3419741d38622074a13dc30f04f509ce187827284eb0c3c13a436187be0f1217cc3eb05f10d7e1eb837486a70e6c1c7435187820efa1a2c3c107650d0e1e983ce8683)) (q (ReplayFast.packedGroup 6 0x494260823080db070403680cb8802022420d406d800a07043388327055a0a9c03680c988460224204406d85a201b4026821f082201de0bf8076818f08b4060823b010208bc21040c187ce008403e823b046e107a038c0f300e201ec3a240b988460aa420840ad8816083424540a587ee083420f407181e61db2037c409041a1222036c247029a06a202ec45f08b606342324055847208bc23f4045800a1204154843280630fc40024027879a0fd4328402588de0aa4218402187ce013400dc245010100561a480e480230f4c010400d85b2200a003c17502f1001600280270cce001c2178007085a04bc2184007814e0164006825707ce005400887fb004a08a41ab824504b206dc02680070556113c22c83e30835005612b83e700b2029c14182a5002a08a41a5824504b206dc2278459003601341f1401584ae074412c400d818202e400680a7008a00541158227060a0c243fd81d1069a06ec16f8031053e01543d082850f39015602c80a701f2039407e838f000d00c61288492802b029c05c8045002a1df43cc82210047117c236812f08a1005605380b9008a016400a80230f061e0439e8773036a05d401881ef01de0d640ac40458f36008c3c2400d814e032c1ab8335063a0c1c17f805d04b60b7c0d880b90f2e1e9c3ba87a50e961dfc3d187ab050a003201bc0b9018202fc3c5402788ea170c23a80350876009c2538005018202e400a8467006e03e422480c50f2a1ecc3d8874d015205d40d9813f006204c41418822806f11d423381230876009c25380bf07be0b4c07283cf07d2128c15e880d0102012c116824b091e16c424240358852022c23a402786ce128c14f8255094900160028027006a0f3c1b38667094e10ec2338449018a1bdc07b8474804f009c01ac0f9079e0012016c6450ce9009e288800506ce009416f8357059e0bba012c26706361fe200dc411084a0a9420d400780fa114c21183e308c1001600280070036199c252401b800a006c14f86670875006e230813308dd00160038005003602b437786d700470484010c457026a112a00dc2890023115409b84628013078c0a940078506001400d80510432016400880090d821ab436186d10d96088407781b9027e00843668007031e06540c886d5055e065c0ce824d0d8e06240a8400781de088409083a9074e03c41cb881b019a01c40378023000e0f72010c01b006e03d2008c02f04ae0f9c00880210d621bec0d782590696090c0db81c302aa009437e4021850603bc09086df027e06cc12b801b035e09641a5824303d606dc0e1815d0dc20e8c33c401184ae0f9c01781af04b20d2c12181b7038605540fc84588013086406580590506002435b86e30dfe04840778011073a0d7440c809107721bac03c80fd0d7d0046393813f03661b8c35b801b02ba056c0f6816102ce196438b815102a6065c0f186bf002200b2004c283037207bc00486df0df60484077802102ba029409e81610e22054c1f3837707d5008636f86fb0d6a0e741ae881901220ee408c86e880130a0c13c839d1032002401086af02420114038400984f20e841be81ef0db2011402b8137001100861418279104206e400d80ef001a008401a80370db61b8405382e7052500960fc819b08ed0036022813f036607bc110837304f20efc1ce83a1103219cc1be807100da064402a80c701920094013800c84330c6c3344051881e023423a40098db21b0c37f8279001201c2002c051000a0c6c1d5811d014e1bcc36e86f900b21b24090839080a301441438219053e10c4198c08d07f1086610c843501521bcc050811d08a50a1e251829f087500162518005050e06bc12b824307ce12140aa848f028a1c3a143c6dd0e421524128849d092a0744115421987560c1c18f82df015a1c9414386f280a31294028871f093e10dc15584790432124c101840a80a310dc24f82ab08f2086402d849308161c1c3648051066219a422a424d849a0b7a29ec22f047614f20f2c23b0cc502ee1c9850c816b091c0a681e4816316ac31180c50bcd014e05880530dd902c605d80b501621e4205dc78d01761e7a1aac24f06a9095613582548cf300fc066407580ea01ec3a046758cea1cca03bc73700ee1dba33bc0770ed119d603b876a81cf039c03380610eed152639082210e3512de25b808d0a9118e631c82090c7919462d185bf811a131a215c12705f10386070842a82b306cc09f8158873f08e41618374839708e417c40418082072c0f842558592095204ac2470129090615e85be834b0b2c328401784820e7a006c0170019068e0d2834d034508ce11980388c33061c38a86190e5d19663fa87ed02ea1cb2000c035000108c611886588ce3083c1098400851f0a3c18544d18266134214ac3230529082e1e7820a8c1f1e4c39780b10f5d095616e82548bdb0b1c160860e841719c40404207840e17b410542f186960bc2338c0f904960d2c16782f08bdb04cc10485ec8cdf070c17646298c521af403087628cdb0824272462980be0194367400f816a003a1b2c72f0f8e1dec1b287ae85d70b3c17545cb81f6172a30cc1670e3d0bc60e182f08c0b0b3c04e80ae8a23170c28845b9826a04cc2dc45f18c0a04cc2f841b18c3206c22f6c20f0bd9042e085830a8c3304d409b855c8ba71ef409087888a2317ac09b85d28417) (ReplayFast.packedGroup 6 0x2641f741f3813203f432f827a83e308bc2fb41ef800a05520e4c1410cad05de12481c8814f029c0bb41ed8a0e081431a4159842a05620dfc2090426135a0d8c1b10252048c2ce41b3837e06ca0e4c04b071906d60da81c90a8d07160e285230252147a0f3c525057e14a20cfc04b033d036606c84d283b704942624013802617820eac1d50252048c2c741d58b6e04942c841d3847208ec29241d1826e17720e5c14907821882062c0c50aa505de190800281ff047c07f4007800e07e438781770e39072609685a8838f08e42fa41c5825a04ac2a941bf824604a42cd41bd854e00c20dbc27d036d06ee2f68651057e16b20dcc08b096d06de0ed830a80b7016c08b41b5825204ac29841b38b5204942f241b18b5604942f3419d86260e7a0c4c2c30395042608481b3024e04b42c9405f80be062402f819d0af1002e092800a832b06c40ca862e836704ac08441b1832a0afc31241af862608bc12783bc8027094400941a186720e6a0cfc1af03cd0676151862c808b01140d085da827704ec381419b833a067c0cd81990ea9067e3e5819f0eb106763ad87d9033a1f320d7c04b061219aa0d0c123024e15020cac2c3057a189a0c9c08d0a05064618882f506e903ae075850c831f08340c240e585b203920c6c31902d90626154829b0af50616075844482cf05142ff416182ce058207fc09d05ae03fa0c1c2c3046505fe189823f02d905e607e862880730b0c01c417584760dea0b7c16f02ea18f4155863282eb0a9414f863082df15f42c5829d0b1900a6014872b030a1faa014c18300521c8a057c153029e0b54057416d861a19820b3c1eb0a02080c28241618a021464108862a80430a9c161802082bf0c54151832a8147057c051400180f200020afc133026e14d20aec23b0a75056e123872881d70b0c0ad40bb842603aa014c16d0051023e1e4851a80bf0a9c1504049870e1f4a020c81d04f500fe01f8089011a152a01fc4b909f900e611c8145041202ea010c30d00720dec1b082f30ab1004e0e38317041208dc19683db07b20f841d783b506a2008407681f10082097c009805f009200fc1af808e82b708f431b4159864207340fb4155861a13d20a4c2bd058a16b209fc09d0b6504f6134820b026305241b44121823a0db208cc20102f5042e17282e08213042429681230a55042609481250a6d03d60a2863e81870aa404d82c501ee09d42b883cb06a6019c06140d58f7204843c340d381aa1d4c3a480d30ea103ae10480ea816b073405a40f38f5e04243bd40db83fa071c0a2823d03a501c6038813501b304dc27040d581aa1ed406c879081ab036c06a878e80b3016c02c81f303ea042a06bc28d051d03360028738817f015c1ad83b8817b132c05bc2c70a1502ce16184c6815b082430a4087810e173409b85e4810f04d409985c080fb092c0d0407189a2134a036c06d011a0224291406d897a022c2544053878e095a01bc05300e200dc036805300e200dc373407180a602f405f80b30de101b605b86e4808b04ac0918538806316e42e281370bb500a60b781630e3100960e6865c8043071c0fe81d4800b0014014807d00420094018849b06ce095424b829b093100c6002802901020094125807d0096011c063830d00620d9c1e78465091a10340138447024a0e62018c025000a00c412a84a1055210e2012c06d0052020412580c7000a0094022807d008e008402580810496021c09182bf00e20afc03e80470042012c040824b010e048c03e804b061a0bec1a280ad0173023420240ad808e072410481d4810f055422e83ff08be116c230820d0392051416181bf031a1eec188809901ae0c0421e406d80520204125807d0096008402380c7000a01b422e845f010e116a036c0290102092c1e7807d0096008402380c7000a01b422186510882021e0c6838880db00a4040824b079e009c03e804b0042011c0638005061a0494038806d08060e6423e40718702121a036c0c5024a00a4040824b079e009c0638005061a0ccc0c680290102092c1e7802700fa0f9415a8261037a0a02014c029004200140368071015a02e404383f9055210241b383cf081a03141fd40b9810e0ffa056c029004201b4052c08d07ed01c60028029004201b41f380c707ae0fdc20b841f02460834038812f082901c61f3841f0676104407d800505520ab415184230836109416783cf0766155c32a81c50282009c188406d88320f5c22b802506ce0f3c23980c5087d00a6014806d004b0094002406d8052001405c800500da0aa404383f880db021c204402986ce01b40638005061a0f3c01380f10052105c20e8427082603140c6812505760d0c1db82f7044900a6014808907f500a6014807101120ffa038c0c501121032014c02900d30224201402980521d3c39f818d00d21192036c2d1000a01b40d381a3048e050402680cd029201c403780a5000a0a6c0568255078a0af4063830d01e60ae41a0815f0132040c07d801080e301b40d182d1034e091c066807101e3101c044842080e3068c0b082d1034e091c026834b05da05040cb8005064e03c403b83d700e2086c01681eb036604fc0ac839d0ce6064c15880f30462022420240f38256049c22b40f185b6001420f8649075a0fcc1aa40cd809a050400283270ce2087c0a98077079e108420b8413083e))) (q (q (ReplayFast.packedGroup 6 0x56200ac083000e03ec1e78301005a005402485fb04c20264029404980be088a016c02f005a011616c8247034e0ba4071402d8092073407d832506020f3c0a8802d008a07a2029c035019208a410d402d81f601241808325005a011607e8114805b001c01780fb049208b41e781510bf609841808099000a011401680a5083101160c98195008a0582024c1cd005e03ec024824706960d3406b866e80930c040e68007009207a407e83e706e20172024c02f064a073407d85fb00a6078c02481f680a703ec080810d00a605f200ac11d00b5001e19c81cd0b9609a40418339039a172c166804905fa0ddc10a8015035a0974173810b048e077c0038211032611dc022819d046d01261f38256802b0ce410a81e103c6005407e818d03a2012200ac1e1002a0682030c06100c6019a00cc005043e0062035c00501aa14cc21e4019840e006202ec00501aa01743ed406780ce1b4a02bc0f505ee06ba021c043000a0c9c05d8057019a051c04183cf014e03ac160811e80af033405d8083057a010c0028155014e049c0c24043818207ec1938213047208bc1078201042e14241d2808e805300a4255808b098900a604680e080331f740f581070f121ef43af80570ef604343d785d3012602443b8804300f2033c03582af00520e0c1b182df05060062048c7dd03d6015c3bd87bd021a03bc2e9875f020e03f43d787930c1e044c04840578ebe1ef43c487dd020e015c1bc835d01421dc42e980ef012203f43c940a1820e1e243af80790ba602fa000c0f90001010616183c3047a0514050804084770c4c0028652846f13bc09984e2846b12f409984ba835f08f40d74039807203020cec213033901ee00283d0801f1dc43e387af0e5e1d7c03d800e846713b409984fe8463020c038422189f204cc274414b82960baa108c47b005a10a20f8c2c102a900ee3e287ad0ef200ec391412f825e054a073c155018303040738133046e07c20adc21102b5064e0c986028437001432642178c0204cc2f74211811212da0ffc08b0b5101fe124807e83f302642d941f5829609fa01bc037060203e20f6c4bf011a15aa0b4c7570d6605a43aa41d7813a0db20c4c30f0311016e18f805b042e0cda02dc31f00b5039e11b80e680b703ec02d41d185d206b20bcc07104960202073c22f0c25028e0bc80e680e3028c04480708393090c1e341bf847605520dcc60d0116153a034c1a9019201a41808108835f05140eb4069837206bc03441b9835e150c04684b0835f08e416181ee833307442e3418185860552010c20f0041028602380a0819b08041098516817b06040d781990c9102de0a2827a816702f405b80b280930124066414383da050c0fe850883530f3c33280f9006d067e1b3801682bb08e40ae4037815200da0cdc553058215da01bc005006d0386044852c806f034c01b80e0831b0b2c0d440eb81d6133a0c3c2130cd9029e10980a6830b084c10084e682ff04d430d40eb842603aa0bac7d704621f420b8c2dd04d60a420b3c4ff011215320b2c165026e04d42ee41658b7604cc2e3402b867600aa0b1c23f046502de16280b682c30c3c2c4415b837213ea0a1c20d03d903360cd8476818b073432040298fe200a43de40758c32061c0b880c480031f1c3c487bd0ee200043af402d805a12440b480750cee0332097c15b02a1047e096815481e703cc1b241058fba03660b0850101b102d60b280b480ef01dc32c84b304a612d2030c72f00c21dea07fc7c10f7e05a4380402985661fda003c007005103160c3864a8093012406286470e11036610881ff0a3102d605a87ce818b0d3c0b18704816b1c2c0b487d48157084c05540b18b7a17040b785ba81430f0c1d7827305ee075a04dc1c90c9101560c280e8807f050c0b3403987ce015200bc0170072028401f82090a1d00fe00b803903f60c9c04d803e802f00e406c81bf01b20284269803903f6001400b80b1016a135415f80c5095a04ac0bf40b181b2028401c820109b1005e06c80a109a600e40fd800509ba02c4256812b06260af41b5816d028208d400b40d9826a028406c40eb84021322062c1fb01630c9c04d40ab841213ca053c201096502861098038813709240cf40398072026c2e8808d09bd026e01c809b09fa04bc275409b811a00e409b85e8807300e41fe808d00721132012c267004900e609a80050072026c1e783190146022411084c5058205d204dc327023e00e404180ff000a1f743dc821b014e02ac3d4813501620284062855c8073021c15e80050072026c08480c70319026e18c800506520f6c1e180e901320c0201cc13506320c9c08f8005065200e41ed83c301d2026408281f5049e026c2d280eb0b4507d600282410282092c16881a880730014193811f063207d419483db078603a404c80e503f213c401c84f283f30c640fc80eb03a107d60fa8104849f15bc075856c849b0234266423f824604a42ca42338b4604942ee423182d21c320c2c09901c901963b880650e5d005e00b84da82df08240c2405f80be05ba115c23706fd08a601f82bd0191089e09481230985089611285a5024a177a112c1290246165a110c4af025a131210cc2190b5a04942f442198252048c2cf4205840a150c09685a2840b04a4095852e8407080c2f481270a95080e09581230a7d07e604685c883eb) (ReplayFast.packedGroup 6 0x22c041853a8027006404c8013000a01ec1ed83c30046001c018846880330c040004013800e01ec1ed846b0032048c0094019811a1392009c1890c9d001e00181c10346000c04a81410392003c0038187026602aa003c07b07b60ebc32480b908d50006000826f003d000604180010476006418680130292001a009c0130106000411d8019061a030417c82bd04990006000801d0476006400981890b7d00061648001004b070424140018002005200ec019002601ec2d1818907b5006600c807b07b603ec0028003003a0cfc19e8109044a01040b18025041a0e4c0a082d1038201f2012c3ff044e076a00cc01903a900761378003012a020c00e4023858602da00cc1070029005e0fa80038002000c00a8086801f003c3338022801f00bc007801700320d9c0bf85d8803300bc00a800f805e0c4c019800f004a0764017801904690096019800f005e03c422f8029004a082c0fa80c0801f003c01a4033801e00cc01ac5a702661662019c02f00660d9c00980248067187409985fc801f003c04180f0801f00cc1e780350bf203c4017807b07b60ebc1e18005000207042fb8643001e050417b83bb04ee011c0fc403580660f3c2fc802f000a00cc07d807b07b617cc02085f680670f3c078802f00f60f6c1d78005000204cc30d846b0066092c0e08643028202141dd4033805e13dc235818f0c1500be30f808d0465009601285f88053001409281f0804b04cc30d4019857a00640128029005e02342a2402f800a0c4c19583db078603a415e8055010615cc09180e680530014189832b07b60f0c074809906d601a40418029028a02343054029811a11aa012c2af002e0c4c002832b07b60f0c074809901f60ebc01280690106040c02385f300ae17da012c313000a0cac1ed83c301d2099402a85990ae6030c2b24019855e0c4c002832b07b60f0c074809906d6050400c830d00e601a4012822d02aa10ac09585e2804b07040d5401d805a081200cc001002d003e002822a8013132c160851c800f030417c4003833e000600080cb0cce001c0028002800f0c0409080010be200040d48193046e004c04685a08007000411b8007000603644048206800f020c10f40038fba03f403240018006000403a400380060474000821d043e0314003800903520092004c21d043e03f414b81cd03d20d3407c82f0800700040b4880d0006012c00080b50cce087a001c001016a07ec036800303ae00a407c80ff01ba03dc06f866702ce031c1f6400380da000406482ab02e90006000800f0646002400c810d000500660eb80f900d5002607d8009000a00ba004c01d006a002400c8152801300d40048032806b003c000810d05260a54181816b05c604ba019c0fb006500be3eb870d02e61f740048100803b047402d8152801f003c333802f00be00740258152803b0004333802f001203ec00e83250222041200ec15303ba0024111830b07ce095c17e80d90e5e1964036801d0b6900be1058097009a05ac0a681c2801f000407d802f0352040413e8667041604fc0868035000a088c07c867100b2003a017c1530cce03ec01780070067027c081402f80fe017c10e839501b2095c0328076804b00d400fc02900260322000c00101f6007c0028025020602bc0f180f901a601841fd40258c0a03940a8401f806e0006019811d00020c8c0878325003e08740b582e70049007e01980010646043c192801e804b001401d401f823a087406c80a304660a2c00f4001800203ec054811a8033001c10e40018002054c0008151013e00bc0224001806603f408e80fb013a00640178025036e001402885010001006613e809d006603f408e8005029e00fc00c821d000100ce07d80330646045a019c0a9006500fe098820680770184079803b046e05cc09d8156806304cc04683fe803f007c1ff402188e20234205401f826611c200ac231002a008400f816f05520a9c0f64021807e00840bc80488043008400a8030804300fc0608139004100fe00a8179002e013c30382c3007e098c12a8616809f05e40cc81bd02dd00560278231002a05e40cc80530b91005600a804f02f201c430480830c22144c0b7404f80e2020c00a8179009e0aa402e81430b0205ec1ed83af02f20aa4060830d00c6048c17c827101da15fa031c1790552157a02ec2a901820c34161805d00a604641ed82f90246158202ec583058603040a28563024608240c84053862e036c0fe838a809f030409c8181003d005600b801f009e005402e817100a50176161829b018205e41378155024604d40584053802a013c00f81350bae05bc154855a809f01c4041846b003e0b0c0a28263002e05bc154855d026e05c42e74049826a175200fc17902c9004e00f80830025007e03d83db07860b14189800501a204240b6804904de00b402985230a8607940ec804f003e152a029c04900a604cc290405380f60f6c1e180050626012409981d9009e14f40ae853f003f05040d24013803e01240688053025204940098224803f014c09480ab00a60494094855d00a6001419783db0786034428a801f043205c40d84053800a0304162815480930b140968005037d00b6016800505860c4c11c810902d900b601681ff0a6100b616381970cb606d40f7401582ee01c2003c02f000e03ec1e78015064a073413683e704ae)) (q (ReplayFast.packedGroup 4 0x26c31d860c801700041104009800207ec021880900dd001e001800100f60f6c00480950366001a004c00900f60f6c000830d018206cc17c40098002002404681ca800f000418685af05f208e40e381330c1900160058007079e005c0e28003012a005c0e9800502aa052c11a808903cd001e003800b80020cc42ba4007800e03041e78013001615842a88209002a0fb416082c70ad204f42af401580160f3c2a881290ab9002e0038013079e002c00a40198c76003a00ac3cf0182005401381ee802b0c4c060800502da0f3c09e83310335004e1e780030182148429381c50a3e082401483ed0a520b1c13481310a49001e0008073000e071409383cf0acd001e0608001000e159c2b08003079e08241f68551058e062c2af40078002001c0458574800f001c045820901820fb41e783670335001e06080010b0a0b3c1e7855500520a642c34001800200541828007059a0ada003c00500f60f6c1e18007003a01a404c80e907aa004c00a81cf001e00641868203030500760418012802b005400c82c30026001c002807b07b60f0c07d808300d2026413a83b104c2007c01083230039007e00980190586001403d83db0786020c0038069013209d413083b101f607cc1a3830b0646056a00ec03d0615006600c800708d1006609980070026) (q (ReplayFast.packedGroup 3 0x341b78001000a0f6c01883af0c1a11ac05680bc800b002c0018007059a0ce41b78009000a0004193815f0c720e12001c00706ce002c00382c9002600940014013800206cc009807b07b60c3406082f901660054163808d0b510056000808d0c19004e041800b8016004c0008015005a06e200ac367000d004e000800303160322005c001079e0322004c255000f001c1e78013045a002400581ef079e042410c8163002e091400c82248027001c001818b0102001c1e7803902120f3c0f7800b806206ea004c18b0005001e00380010191001e00380090036003a004c07b07b60ebc004808300160234000846b0c42) (ReplayFast.packedGroup 1 0x44333800302660002001c031000500060008474800717ac000c003079e00041a58081001500060058003000e0b34015800f0672)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11956 : (runProg 6 (evenMask 217) (s11956,get4 s11956 0) p11956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h31 h48 h63 h64 h69 h76 h84 h90 h93 h94 h96 h99 h112 h116 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u15 := (R u31 (R u16 (R u7 Z713 7) 16) 31)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u68 := (R (R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76) u84 84)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s11956 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u48 Z2248 48),(R (R u69 Z4004 69) u76 76),(R Z5589 u96 96)⟩,⟨(R (R (R (R Z702 u70 70) u77 77) u80 80) u94 94),(R (R Z2608 u116 116) u122 122),(R u69 Z4532 69),(R Z6476 u85 85)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R u121 Z2957 121),(R Z4840 u76 76),(R (R Z6829 u28 28) u68 68)⟩,⟨Z1835,Z3443,(R Z5139 u84 84),(R (R Z7325 u77 77) u99 99)⟩⟩,⟨⟨Z164,Z2310,(R u69 Z4092 69),(R Z5639 u96 96)⟩,⟨Z926,Z2674,(R u69 Z4680 69),(R Z6672 u101 101)⟩,⟨(R u31 Z1461 31),(R u121 Z3058 121),(R (R Z4907 u84 84) u93 93),(R (R Z6866 u68 68) u99 99)⟩,⟨(R Z1971 u101 101),Z3647,(R Z5235 u96 96),Z7587⟩⟩,⟨⟨(R u1 Z389 1),(R u126 Z2380 126),(R u69 Z4216 69),(R (R Z5956 u68 68) u70 70)⟩,⟨Z989,(R u62 Z2781 62),(R (R Z4764 u76 76) u84 84),(R (R Z6748 u68 68) u77 77)⟩,⟨Z1712,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4979 u96 96),(R (R Z6924 u70 70) u77 77)⟩,⟨(R u120 Z2068 120),Z3763,(R Z5425 u93 93),(R (R Z7690 u28 28) u99 99)⟩⟩,⟨⟨(R u16 Z551 16),Z2507,(R (R u69 Z4400 69) u93 93),(R Z6240 u77 77)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R u120 Z2908 120),(R (R (R Z4813 u76 76) u93 93) u96 96),(R (R Z6774 u68 68) u77 77)⟩,⟨Z1818,Z3351,(R (R Z5105 u84 84) u93 93),(R Z7037 u77 77)⟩,⟨Z2175,Z3863,(R (R Z5512 u93 93) u96 96),(R Z7799 u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u48 Z2254 48),(R (R u69 Z4028 69) u76 76),(R Z5599 u96 96)⟩,⟨(R u48 (R u16 Z771 16) 48),Z2623,(R u69 Z4568 69),(R Z6508 u99 99)⟩,⟨(R u31 Z1358 31),(R u121 Z2963 121),(R Z4850 u76 76),(R (R Z6843 u28 28) u68 68)⟩,⟨Z1855,Z3471,(R Z5178 u84 84),(R (R Z7393 u77 77) u116 116)⟩⟩,⟨⟨Z267,(R (R Z2346 u77 77) u101 101),(R u69 Z4116 69),Z5670⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z2681,(R (R Z4733 u76 76) u84 84),Z6708⟩,⟨(R u62 Z1515 62),(R Z3092 u64 64),(R Z4917 u84 84),(R Z6874 u68 68)⟩,⟨(R (R Z1975 u70 70) u101 101),Z3668,(R Z5241 u96 96),(R (R Z7595 u28 28) u116 116)⟩⟩,⟨⟨(R Z461 u26 26),(R u126 Z2393 126),(R u69 Z4248 69),(R (R Z5992 u28 28) u68 68)⟩,⟨Z1041,(R u126 (R u120 Z2800 120) 126),(R Z4775 u76 76),(R (R Z6757 u68 68) u99 99)⟩,⟨Z1750,(R u126 Z3201 126),(R Z4986 u96 96),(R (R Z6957 u70 70) u116 116)⟩,⟨(R u57 Z2089 57),Z3782,(R Z5433 u96 96),(R (R Z7741 u28 28) u99 99)⟩⟩,⟨⟨Z609,(R u121 Z2538 121),(R (R u69 Z4428 69) u96 96),(R (R Z6268 u77 77) u99 99)⟩,⟨(R u7 Z1135 7),(R u120 Z2920 120),(R (R Z4820 u76 76) u93 93),(R (R Z6800 u68 68) u101 101)⟩,⟨Z1822,Z3376,(R (R Z5111 u84 84) u93 93),(R Z7060 u77 77)⟩,⟨(R Z2187 u122 122),Z3874,(R (R Z5517 u93 93) u96 96),(R Z7823 u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u48 Z2260 48),(R (R u69 Z4052 69) u84 84),(R Z5608 u96 96)⟩,⟨(R u1 Z817 1),(R (R Z2660 u99 99) u116 116),(R u69 Z4592 69),Z6532⟩,⟨Z1377,(R u62 (R u57 Z2971 57) 62),(R Z4866 u76 76),(R (R Z6857 u68 68) u101 101)⟩,⟨(R Z1893 u5 5),Z3519,(R Z5209 u96 96),(R Z7520 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R u62 Z2354 62),(R (R (R u69 Z4140 69) u84 84) u96 96),Z5696⟩,⟨Z973,Z2729,(R Z4740 u76 76),(R (R (R Z6719 u68 68) u70 70) u85 85)⟩,⟨(R u31 Z1555 31),Z3107,Z4931,(R (R Z6889 u70 70) u85 85)⟩,⟨(R u7 Z1986 7),Z3710,Z5264,(R (R Z7636 u85 85) u99 99)⟩⟩,⟨⟨Z503,(R u63 (R u48 Z2407 48) 63),(R u69 Z4340 69),(R Z6020 u68 68)⟩,⟨Z1076,(R u126 (R u120 Z2812 120) 126),(R (R Z4799 u76 76) u93 93),(R Z6761 u68 68)⟩,⟨(R (R Z1761 u66 66) u97 97),(R u63 (R u31 Z3229 31) 63),(R (R Z5059 u84 84) u93 93),(R (R (R Z6980 u70 70) u85 85) u116 116)⟩,⟨(R u121 Z2121 121),Z3823,(R Z5439 u96 96),(R (R Z7746 u28 28) u116 116)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z2572,(R (R u69 Z4452 69) u96 96),(R (R Z6288 u77 77) u116 116)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R u120 (R Z2930 u116 116) 120),(R (R Z4827 u76 76) u96 96),(R Z6807 u68 68)⟩,⟨Z1826,Z3385,(R (R Z5118 u84 84) u96 96),(R Z7168 u116 116)⟩,⟨Z2212,Z3878,(R Z5530 u93 93),(R (R Z7838 u101 101) u116 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2276,(R (R u69 Z4072 69) u96 96),(R Z5615 u96 96)⟩,⟨Z864,(R Z2665 u99 99),(R u69 Z4632 69),(R Z6652 u99 99)⟩,⟨(R Z1392 u95 95),(R u57 Z3022 57),(R Z4874 u76 76),(R (R Z6861 u68 68) u116 116)⟩,⟨Z1925,Z3613,(R Z5227 u93 93),(R (R Z7572 u85 85) u101 101)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R u62 (R u48 Z2362 48) 62),(R (R u69 Z4176 69) u84 84),Z5774⟩,⟨Z980,(R (R Z2769 u85 85) u101 101),(R Z4747 u76 76),(R (R Z6732 u68 68) u77 77)⟩,⟨(R u31 (R u16 Z1609 16) 31),(R u126 (R u121 Z3155 121) 126),(R Z4967 u93 93),(R (R Z6899 u70 70) u116 116)⟩,⟨(R u7 Z1995 7),Z3737,(R Z5419 u93 93),(R (R (R Z7650 u28 28) u85 85) u116 116)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R u69 Z4376 69) u93 93),(R Z6100 u70 70)⟩,⟨Z1082,(R u126 Z2818 126),(R Z4804 u76 76),(R (R (R Z6767 u68 68) u77 77) u85 85)⟩,⟨Z1787,Z3318,(R (R Z5089 u84 84) u96 96),(R (R (R Z6995 u28 28) u70 70) u101 101)⟩,⟨Z2162,Z3858,Z5482,(R (R Z7754 u28 28) u101 101)⟩⟩,⟨⟨Z657,Z2585,(R u69 Z4496 69),(R Z6452 u85 85)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R u57 Z2948 57) u61 61),(R (R Z4832 u76 76) u96 96),(R (R (R Z6822 u68 68) u85 85) u99 99)⟩,⟨Z1831,Z3424,(R Z5132 u84 84),(R (R Z7276 u99 99) u116 116)⟩,⟨(R Z2241 u99 99),(R (R (R u69 Z3980 69) u76 76) u84 84),(R Z5560 u93 93),(R Z2241 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u48 Z2249 48),(R (R u69 Z4008 69) u76 76),(R Z5592 u96 96)⟩,⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z2613,(R u69 Z4540 69),(R Z6484 u85 85)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R u121 Z2958 121),(R Z4843 u76 76),(R (R Z6837 u68 68) u116 116)⟩,⟨Z1836,Z3445,(R Z5148 u84 84),(R (R Z7326 u77 77) u101 101)⟩⟩,⟨⟨Z261,Z2313,(R u69 Z4100 69),(R Z5643 u96 96)⟩,⟨Z938,Z2675,(R u69 Z4688 69),Z6680⟩,⟨(R u62 Z1504 62),(R u121 Z3059 121),(R (R Z4908 u84 84) u96 96),(R (R (R Z6867 u68 68) u99 99) u116 116)⟩,⟨(R (R Z1972 u70 70) u101 101),Z3651,(R Z5236 u96 96),(R (R Z7590 u28 28) u99 99)⟩⟩,⟨⟨(R u1 Z392 1),(R u126 Z2382 126),(R u69 Z4224 69),(R (R Z5968 u68 68) u77 77)⟩,⟨(R Z996 u28 28),(R u62 Z2789 62),(R (R Z4770 u76 76) u93 93),(R (R Z6752 u68 68) u85 85)⟩,⟨Z1724,(R u126 Z3195 126),(R Z4980 u96 96),(R (R (R Z6925 u70 70) u77 77) u99 99)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z3776,(R Z5429 u93 93),(R (R Z7695 u28 28) u116 116)⟩⟩,⟨⟨(R u16 Z553 16),(R u57 Z2509 57),(R (R u69 Z4404 69) u93 93),(R (R Z6248 u77 77) u85 85)⟩,⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R u120 Z2912 120),(R (R Z4814 u76 76) u93 93),(R (R Z6776 u68 68) u77 77)⟩,⟨Z1819,Z3353,(R (R Z5106 u84 84) u93 93),Z7049⟩,⟨Z2177,Z3866,(R (R Z5513 u93 93) u96 96),(R (R Z7801 u99 99) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u48 Z2255 48),(R (R u69 Z4032 69) u76 76),(R Z5600 u96 96)⟩,⟨(R u48 (R u16 Z774 16) 48),Z2632,(R u69 Z4572 69),(R Z6512 u101 101)⟩,⟨Z1370,(R (R u121 Z2964 121) u122 122),(R Z4853 u76 76),(R (R Z6844 u28 28) u68 68)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u116 116),Z3501,(R Z5181 u84 84),Z7490⟩⟩,⟨⟨(R Z268 u5 5),(R (R Z2347 u77 77) u101 101),(R (R u69 Z4124 69) u84 84),Z5678⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z2682,(R Z4734 u76 76),(R (R Z6713 u68 68) u70 70)⟩,⟨(R u62 Z1516 62),(R (R Z3093 u28 28) u64 64),(R Z4923 u93 93),(R (R Z6876 u68 68) u116 116)⟩,⟨(R Z1976 u70 70),Z3670,(R Z5242 u96 96),(R Z7596 u28 28)⟩⟩,⟨⟨(R u90 Z485 90),(R u126 Z2394 126),(R (R u69 Z4316 69) u93 93),(R (R Z6004 u68 68) u99 99)⟩,⟨(R Z1044 u5 5),(R u126 Z2806 126),(R Z4778 u76 76),(R (R Z6758 u68 68) u101 101)⟩,⟨Z1752,(R u126 Z3202 126),(R Z4987 u96 96),(R (R Z6961 u28 28) u70 70)⟩,⟨(R u57 Z2099 57),Z3783,(R Z5435 u96 96),(R (R Z7742 u28 28) u101 101)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R u121 Z2544 121),(R (R u69 Z4432 69) u96 96),(R (R Z6272 u77 77) u101 101)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R u120 Z2924 120),(R (R Z4822 u76 76) u93 93),(R Z6803 u68 68)⟩,⟨Z1823,Z3378,(R (R Z5115 u84 84) u96 96),(R (R Z7061 u77 77) u99 99)⟩,⟨Z2189,Z3875,(R (R Z5519 u93 93) u96 96),(R (R Z7825 u99 99) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u48 Z2261 48),(R u69 Z4056 69),(R Z5609 u96 96)⟩,⟨(R u1 Z823 1),(R (R Z2662 u99 99) u116 116),(R u69 Z4604 69),(R (R Z6632 u99 99) u101 101)⟩,⟨(R Z1388 u95 95),(R u63 (R u57 Z3019 57) 63),(R Z4868 u76 76),(R Z6858 u68 68)⟩,⟨(R Z1894 u5 5),Z3521,(R (R Z5222 u93 93) u96 96),(R Z7562 u116 116)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R u62 Z2356 62),(R (R u69 Z4148 69) u84 84),Z5700⟩,⟨Z974,Z2735,(R Z4742 u76 76),(R (R (R Z6721 u28 28) u68 68) u70 70)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z3118 u116 116) u122 122),(R Z4952 u93 93),(R (R Z6894 u70 70) u99 99)⟩,⟨(R u7 Z1990 7),Z3713,Z5283,(R (R Z7637 u85 85) u101 101)⟩⟩,⟨⟨(R Z514 u15 15),(R u63 Z2413 63),(R u69 Z4348 69),(R (R Z6024 u68 68) u116 116)⟩,⟨Z1077,(R u126 (R u120 Z2813 120) 126),(R (R Z4800 u76 76) u96 96),(R (R Z6762 u68 68) u116 116)⟩,⟨(R (R Z1762 u66 66) u97 97),(R u63 (R u31 Z3231 31) 63),(R (R Z5060 u84 84) u96 96),(R (R Z6990 u70 70) u116 116)⟩,⟨Z2157,Z3830,(R Z5441 u96 96),(R (R Z7749 u28 28) u99 99)⟩⟩,⟨⟨Z652,Z2581,(R (R u69 Z4456 69) u96 96),(R Z6292 u77 77)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R u57 Z2939 57),(R (R Z4828 u76 76) u96 96),(R (R Z6811 u68 68) u99 99)⟩,⟨Z1827,Z3390,(R (R Z5119 u84 84) u96 96),(R Z7175 u77 77)⟩,⟨Z2219,Z3880,(R Z5534 u93 93),(R Z7844 u116 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2291 u76 76) u112 112),(R u69 Z4076 69),(R Z5626 u96 96)⟩,⟨Z877,Z2668,(R u69 Z4636 69),(R Z6656 u101 101)⟩,⟨(R Z1393 u95 95),(R u121 Z3046 121),(R Z4881 u76 76),(R (R (R Z6863 u68 68) u99 99) u101 101)⟩,⟨Z1928,Z3620,(R Z5229 u93 93),(R Z7575 u85 85)⟩⟩,⟨⟨(R u7 Z340 7),(R u62 (R u48 Z2364 48) 62),(R (R u69 Z4184 69) u84 84),Z5794⟩,⟨Z982,(R (R Z2770 u85 85) u101 101),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R Z6742 u68 68) u101 101)⟩,⟨(R u31 (R u16 Z1614 16) 31),(R u126 (R u121 Z3156 121) 126),(R Z4968 u93 93),(R (R Z6901 u70 70) u77 77)⟩,⟨(R u7 Z1996 7),Z3756,(R Z5420 u93 93),(R (R Z7661 u85 85) u101 101)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R u69 Z4380 69) u93 93),(R Z6108 u77 77)⟩,⟨Z1088,Z2825,(R Z4805 u76 76),(R (R Z6768 u68 68) u77 77)⟩,⟨Z1788,Z3319,(R Z5097 u84 84),(R (R Z6996 u28 28) u70 70)⟩,⟨Z2164,Z3859,(R (R Z5509 u93 93) u96 96),(R (R (R Z7757 u28 28) u101 101) u116 116)⟩⟩,⟨⟨(R u16 Z663 16),Z2586,(R u69 Z4508 69),(R (R Z6456 u28 28) u85 85)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z2954 121),(R (R Z4833 u76 76) u96 96),(R (R (R Z6823 u68 68) u85 85) u101 101)⟩,⟨Z1832,Z3425,(R Z5133 u84 84),(R Z7288 u116 116)⟩,⟨Z2242,(R (R u69 Z3984 69) u76 76),(R Z5561 u93 93),Z2242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2252,(R (R u69 Z4012 69) u76 76),(R Z5596 u96 96)⟩,⟨(R (R (R Z704 u70 70) u80 80) u94 94),Z2619,(R u69 Z4548 69),(R (R Z6488 u85 85) u116 116)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R u121 Z2961 121),(R Z4847 u76 76),(R (R Z6840 u28 28) u68 68)⟩,⟨Z1837,Z3446,(R Z5151 u84 84),(R Z7329 u77 77)⟩⟩,⟨⟨Z262,(R Z2316 u61 61),(R u69 Z4104 69),Z5657⟩,⟨Z943,Z2676,(R u69 Z4704 69),(R Z6684 u116 116)⟩,⟨(R u62 Z1509 62),(R u121 Z3060 121),(R Z4910 u84 84),(R (R Z6868 u68 68) u99 99)⟩,⟨(R (R Z1973 u70 70) u101 101),Z3663,(R Z5237 u96 96),(R (R Z7591 u28 28) u101 101)⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z2384 126),(R u69 Z4232 69),(R (R Z5984 u68 68) u85 85)⟩,⟨Z1032,(R u62 Z2790 62),(R (R Z4771 u76 76) u96 96),(R (R Z6754 u28 28) u68 68)⟩,⟨Z1729,(R u126 Z3197 126),(R Z4983 u96 96),(R (R (R Z6926 u70 70) u77 77) u101 101)⟩,⟨Z2083,Z3778,(R Z5431 u96 96),(R (R Z7716 u99 99) u116 116)⟩⟩,⟨⟨(R u16 Z557 16),(R u57 Z2512 57),(R (R u69 Z4408 69) u93 93),(R Z6252 u77 77)⟩,⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R u120 Z2913 120),(R (R Z4816 u76 76) u93 93),(R Z6793 u68 68)⟩,⟨Z1820,Z3357,(R (R Z5107 u84 84) u93 93),(R Z7055 u77 77)⟩,⟨(R Z2183 u122 122),Z3868,(R (R Z5515 u93 93) u96 96),(R Z7810 u116 116)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2258,(R (R u69 Z4036 69) u76 76),(R Z5602 u96 96)⟩,⟨(R u48 (R u16 Z777 16) 48),Z2652,(R u69 Z4576 69),Z6524⟩,⟨Z1375,(R u62 (R u57 Z2966 57) 62),(R Z4859 u76 76),(R (R (R Z6846 u28 28) u68 68) u116 116)⟩,⟨Z1879,Z3505,(R Z5185 u84 84),(R Z7499 u116 116)⟩⟩,⟨⟨(R Z269 u5 5),Z2348,(R (R u69 Z4132 69) u84 84),Z5693⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z2686,(R Z4736 u76 76),(R (R Z6714 u68 68) u70 70)⟩,⟨(R u62 Z1520 62),(R (R Z3094 u28 28) u64 64),(R Z4924 u96 96),(R Z6878 u68 68)⟩,⟨(R u7 Z1981 7),Z3707,(R Z5243 u96 96),(R (R Z7616 u99 99) u116 116)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),(R u48 Z2402 48),(R (R u69 Z4320 69) u96 96),(R (R Z6008 u68 68) u101 101)⟩,⟨(R Z1047 u5 5),(R u126 Z2807 126),(R Z4780 u76 76),(R Z6759 u68 68)⟩,⟨Z1755,(R u126 Z3207 126),(R Z4989 u96 96),(R (R Z6971 u70 70) u85 85)⟩,⟨(R u121 Z2112 121),Z3801,(R Z5437 u96 96),(R Z7743 u28 28)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z2556 u81 81) u97 97),(R (R u69 Z4440 69) u96 96),(R Z6276 u77 77)⟩,⟨(R u7 Z1141 7),(R u120 (R Z2925 u116 116) 120),(R (R Z4824 u76 76) u93 93),(R (R Z6804 u68 68) u116 116)⟩,⟨Z1824,Z3382,(R (R Z5116 u84 84) u96 96),(R (R Z7062 u77 77) u101 101)⟩,⟨Z2198,Z3876,(R Z5522 u93 93),(R Z7827 u99 99)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2270,(R u69 Z4064 69),(R Z5611 u96 96)⟩,⟨(R u1 Z828 1),(R (R Z2663 u99 99) u116 116),(R u69 Z4616 69),(R Z6636 u99 99)⟩,⟨(R Z1389 u95 95),(R u57 Z3020 57),(R Z4870 u76 76),(R Z6859 u68 68)⟩,⟨(R Z1897 u5 5),Z3522,(R Z5224 u93 93),(R Z7567 u85 85)⟩⟩,⟨⟨(R u7 Z337 7),(R u62 Z2358 62),(R (R u69 Z4168 69) u84 84),Z5708⟩,⟨Z976,(R Z2744 u61 61),(R Z4743 u76 76),(R (R (R Z6725 u68 68) u70 70) u101 101)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z3119 u116 116) u122 122),(R Z4953 u96 96),(R (R Z6895 u70 70) u101 101)⟩,⟨(R u7 Z1992 7),Z3716,Z5299,(R (R Z7641 u85 85) u116 116)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z2450 u79 79) u112 112) u127 127),(R u69 Z4352 69),(R Z6028 u68 68)⟩,⟨Z1079,(R u126 Z2815 126),(R Z4802 u76 76),(R Z6763 u68 68)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5063 u84 84),(R (R Z6993 u28 28) u70 70)⟩,⟨Z2159,Z3833,Z5454,(R (R Z7750 u28 28) u99 99)⟩⟩,⟨⟨(R u16 Z653 16),Z2582,(R (R u69 Z4464 69) u96 96),Z6440⟩,⟨Z1182,(R u57 Z2940 57),(R (R Z4829 u76 76) u96 96),(R (R Z6816 u68 68) u116 116)⟩,⟨Z1828,Z3415,(R (R Z5121 u84 84) u96 96),(R Z7217 u28 28)⟩,⟨Z2225,Z3881,(R Z5536 u93 93),(R Z7849 u116 116)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z2293 u76 76) u112 112),(R u69 Z4080 69),(R Z5628 u96 96)⟩,⟨(R u90 Z908 90),Z2669,(R u69 Z4644 69),(R Z6664 u101 101)⟩,⟨(R u90 Z1424 90),(R u121 Z3047 121),(R Z4890 u76 76),(R (R Z6864 u68 68) u99 99)⟩,⟨Z1931,Z3644,(R Z5230 u93 93),(R Z7581 u99 99)⟩⟩,⟨⟨(R u7 Z341 7),(R u62 Z2365 62),(R (R u69 Z4200 69) u93 93),Z5855⟩,⟨Z983,(R u62 Z2777 62),(R (R (R Z4755 u76 76) u84 84) u96 96),(R Z6744 u68 68)⟩,⟨(R u1 Z1663 1),(R u62 Z3192 62),(R Z4971 u93 93),(R (R Z6919 u70 70) u77 77)⟩,⟨(R u7 Z1997 7),Z3760,(R Z5421 u93 93),(R (R Z7683 u85 85) u116 116)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u48 (R u16 Z2463 16) 48),(R (R u69 Z4384 69) u93 93),(R Z6188 u85 85)⟩,⟨Z1090,(R u120 Z2852 120),(R Z4807 u76 76),(R (R (R Z6772 u68 68) u77 77) u99 99)⟩,⟨Z1790,Z3322,(R (R (R Z5102 u84 84) u93 93) u96 96),(R (R (R Z6999 u28 28) u70 70) u116 116)⟩,⟨Z2171,Z3860,(R (R Z5510 u93 93) u96 96),(R (R Z7764 u28 28) u116 116)⟩⟩,⟨⟨(R (R (R (R Z699 u70 70) u77 77) u80 80) u94 94),Z2596,(R u69 Z4516 69),(R (R Z6468 u85 85) u99 99)⟩,⟨(R u90 Z1328 90),(R u121 Z2955 121),(R (R Z4834 u76 76) u96 96),(R (R Z6824 u68 68) u85 85)⟩,⟨Z1833,Z3427,(R Z5136 u84 84),(R (R Z7320 u77 77) u85 85)⟩,⟨Z2245,(R (R u69 Z3992 69) u76 76),(R Z5562 u93 93),Z2245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u48 Z2253 48),(R (R u69 Z4020 69) u76 76),(R Z5598 u96 96)⟩,⟨(R u16 Z770 16),Z2620,(R u69 Z4560 69),(R Z6492 u85 85)⟩,⟨Z1341,(R u121 Z2962 121),(R Z4849 u76 76),(R (R (R Z6841 u28 28) u68 68) u99 99)⟩,⟨Z1838,Z3447,(R Z5153 u84 84),(R (R (R Z7360 u28 28) u77 77) u116 116)⟩⟩,⟨⟨Z265,(R (R Z2345 u77 77) u101 101),(R u69 Z4108 69),Z5659⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z2680,(R u69 Z4716 69),(R Z6704 u116 116)⟩,⟨(R u62 Z1510 62),Z3071,(R Z4911 u84 84),(R (R Z6871 u68 68) u101 101)⟩,⟨(R (R Z1974 u70 70) u101 101),Z3666,(R Z5239 u96 96),(R Z7594 u28 28)⟩⟩,⟨⟨Z440,(R u126 Z2391 126),(R u69 Z4240 69),(R Z5988 u68 68)⟩,⟨Z1038,(R u62 Z2792 62),(R Z4773 u76 76),(R Z6756 u68 68)⟩,⟨Z1749,(R u126 Z3198 126),(R Z4985 u96 96),(R (R Z6928 u70 70) u77 77)⟩,⟨(R u57 Z2086 57),Z3780,(R Z5432 u96 96),(R Z7728 u116 116)⟩⟩,⟨⟨(R u16 Z564 16),(R u121 Z2535 121),(R (R u69 Z4416 69) u93 93),(R (R Z6256 u28 28) u77 77)⟩,⟨(R u7 Z1132 7),(R u120 Z2914 120),(R (R Z4817 u76 76) u93 93),(R Z6795 u68 68)⟩,⟨Z1821,Z3372,(R (R Z5109 u84 84) u93 93),(R (R Z7056 u77 77) u85 85)⟩,⟨(R Z2185 u122 122),Z3873,(R (R Z5516 u93 93) u96 96),(R Z7813 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u48 Z2259 48),(R (R u69 Z4044 69) u76 76),(R Z5604 u96 96)⟩,⟨(R u16 (R Z779 u15 15) 16),Z2657,(R u69 Z4584 69),(R Z6528 u116 116)⟩,⟨Z1376,(R u62 (R u57 Z2970 57) 62),(R Z4864 u76 76),(R (R Z6856 u68 68) u99 99)⟩,⟨Z1888,Z3515,(R Z5208 u93 93),(R (R Z7510 u85 85) u116 116)⟩⟩,⟨⟨(R (R u7 (R Z317 u5 5) 7) u15 15),(R u62 (R u48 Z2351 48) 62),(R (R (R u69 Z4136 69) u84 84) u93 93),Z5694⟩,⟨Z971,Z2719,(R (R Z4738 u76 76) u96 96),(R (R (R Z6715 u68 68) u70 70) u77 77)⟩,⟨(R u31 Z1554 31),(R (R Z3097 u28 28) u64 64),Z4926,(R (R Z6879 u68 68) u116 116)⟩,⟨(R u7 Z1984 7),Z3708,Z5262,(R Z7628 u116 116)⟩⟩,⟨⟨Z496,(R u63 (R u48 Z2404 48) 63),(R u69 Z4324 69),(R Z6012 u68 68)⟩,⟨(R Z1049 u5 5),(R u126 (R u120 Z2809 120) 126),(R Z4782 u76 76),(R Z6760 u68 68)⟩,⟨(R (R Z1760 u66 66) u97 97),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5006,(R (R (R Z6976 u70 70) u85 85) u101 101)⟩,⟨(R u121 Z2115 121),Z3806,(R Z5438 u96 96),(R Z7744 u28 28)⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z2560,(R (R u69 Z4448 69) u96 96),(R Z6284 u77 77)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R u120 (R Z2926 u116 116) 120),(R (R Z4826 u76 76) u96 96),(R (R Z6806 u68 68) u85 85)⟩,⟨Z1825,Z3384,(R (R Z5117 u84 84) u96 96),(R Z7064 u77 77)⟩,⟨Z2207,Z3877,(R Z5523 u93 93),(R (R Z7828 u99 99) u116 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2271,(R (R u69 Z4068 69) u93 93),(R Z5612 u96 96)⟩,⟨(R u1 Z830 1),(R (R Z2664 u99 99) u116 116),(R u69 Z4628 69),(R Z6644 u99 99)⟩,⟨(R Z1390 u95 95),(R u57 Z3021 57),(R Z4872 u76 76),(R Z6860 u68 68)⟩,⟨Z1924,Z3524,(R Z5225 u93 93),(R (R Z7568 u28 28) u85 85)⟩⟩,⟨⟨(R u7 Z338 7),(R u62 (R u48 Z2360 48) 62),(R (R u69 Z4172 69) u84 84),Z5739⟩,⟨Z977,(R Z2766 u101 101),(R Z4746 u76 76),(R (R Z6728 u68 68) u70 70)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z3121 u116 116) u122 122),(R (R Z4966 u93 93) u96 96),(R Z6897 u70 70)⟩,⟨(R u7 Z1993 7),Z3733,(R (R Z5418 u93 93) u96 96),(R (R (R Z7646 u28 28) u85 85) u101 101)⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R u69 Z4372 69) u93 93) u96 96),(R (R Z6040 u70 70) u77 77)⟩,⟨Z1081,(R u126 Z2816 126),(R Z4803 u76 76),(R (R Z6766 u68 68) u77 77)⟩,⟨Z1773,(R u126 (R u120 Z3301 120) 126),(R (R Z5088 u84 84) u93 93),(R (R (R Z6994 u28 28) u70 70) u99 99)⟩,⟨Z2161,Z3854,Z5468,(R (R (R Z7752 u28 28) u99 99) u116 116)⟩⟩,⟨⟨(R u16 Z654 16),Z2584,(R u69 Z4472 69),Z6448⟩,⟨Z1193,(R u57 Z2945 57),(R (R Z4830 u76 76) u96 96),(R (R Z6818 u68 68) u85 85)⟩,⟨Z1830,Z3422,(R (R Z5123 u84 84) u96 96),(R Z7253 u28 28)⟩,⟨(R Z2236 u99 99),(R (R u69 Z3976 69) u76 76),(R Z5543 u93 93),(R Z7851 u116 116)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z2294 u76 76) u112 112),(R u69 Z4084 69),(R Z5630 u96 96)⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2670,(R u69 Z4676 69),(R (R Z6668 u101 101) u116 116)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R u121 Z3048 121),(R Z4904 u84 84),(R (R Z6865 u68 68) u99 99)⟩,⟨Z1937,Z3645,(R Z5231 u93 93),(R Z7586 u116 116)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R u62 Z2368 62),(R (R u69 Z4204 69) u96 96),Z5942⟩,⟨Z986,(R u62 Z2780 62),(R (R Z4756 u76 76) u84 84),(R Z6745 u68 68)⟩,⟨(R u1 Z1672 1),(R u62 Z3193 62),(R Z4975 u93 93),(R (R (R Z6920 u70 70) u77 77) u85 85)⟩,⟨Z2030,Z3762,(R Z5423 u93 93),(R Z7689 u28 28)⟩⟩,⟨⟨(R u16 Z547 16),(R (R u48 Z2475 48) u64 64),(R (R u69 Z4392 69) u93 93),Z6192⟩,⟨Z1092,(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z4809 u76 76),(R (R (R Z6773 u68 68) u77 77) u101 101)⟩,⟨Z1791,Z3328,(R (R Z5104 u84 84) u93 93),(R (R Z7032 u70 70) u116 116)⟩,⟨Z2173,Z3861,(R (R Z5511 u93 93) u96 96),(R Z7798 u99 99)⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u94 94),(R (R Z2607 u116 116) u122 122),(R u69 Z4524 69),(R (R Z6472 u85 85) u101 101)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R u121 Z2956 121),(R (R Z4836 u76 76) u96 96),(R (R Z6826 u68 68) u85 85)⟩,⟨Z1834,Z3428,(R Z5138 u84 84),(R (R Z7322 u28 28) u77 77)⟩,⟨(R u48 Z2247 48),(R (R (R u69 Z3996 69) u76 76) u93 93),(R Z5588 u96 96),(R u48 Z2247 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11956 ok11956)
