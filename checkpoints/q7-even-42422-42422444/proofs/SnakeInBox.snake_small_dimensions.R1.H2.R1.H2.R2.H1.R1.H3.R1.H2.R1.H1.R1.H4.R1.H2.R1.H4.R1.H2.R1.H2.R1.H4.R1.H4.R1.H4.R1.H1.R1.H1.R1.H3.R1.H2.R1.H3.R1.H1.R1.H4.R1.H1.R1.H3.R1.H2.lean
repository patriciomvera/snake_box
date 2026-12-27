import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s32521 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94566456066059) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 900822184887795740) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 8043699252721969889338) (lf 125907571876035) (lf 125907571876035)) (node (lf 679987) (lf 6051207673089068548108) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 1116998268757737479) (lf 106507) (lf 106507)) (node (lf 11068262641749675245580) (lf 7527091331768779194412) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175202411205714526218) (lf 918844283602698312) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 837753097467166744) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150404814656219037748) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1026940568653824090) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244351) (lf 828759098794573850) (lf 3244351) (lf 3244351))) (node (node (lf 1269787) (lf 7822320290746845429784) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 9150422830154240180278) (lf 12953559227) (lf 12953559227)) (node (lf 6376087639) (lf 675614717875765256) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 855780693203468336) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 1116991671687872519) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 918844280247222300) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 981886981804605498) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023543) (lf 6493974566855176880140) (lf 2023543) (lf 2023543))) (node (node (lf 112161729937549) (lf 109959619084299) (lf 112161729937549) (lf 112161729937549)) (node (lf 3154468903) (lf 7379562415175108132908) (lf 3154468903) (lf 3154468903)) (node (lf 5167947789) (lf 1026930673049174088) (lf 5167947789) (lf 5167947789)) (node (lf 3162391) (lf 7453178242589612261398) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283269) (lf 7822194189957278826520) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 8412580087702768582708) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 134702523547656) (lf 135804653068439) (lf 135804653068439)) (node (lf 3342663) (lf 882806692772347936) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 9150539907251877609496) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 900819987877920822) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520355377184) (lf 720650714149552136) (lf 193520355377184) (lf 193520355377184)) (node (lf 900803493189844999) (lf 7305793463174249873470) (lf 900803493189844999) (lf 900803493189844999)))) (node (node (node (lf 4630814725) (lf 100064618659894) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 116555078336540) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 8043699256020504772672) (lf 1646665) (lf 1646665)) (node (lf 206716307161192) (lf 101164465848332) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 2214731789) (lf 2214731789)) (node (lf 1450129) (lf 7822338316140471222316) (lf 1450129) (lf 1450129)) (node (lf 6376005711) (lf 8412697194487219961932) (lf 6376005711) (lf 6376005711)) (node (lf 3227941) (lf 7453250300183650320406) (lf 3227941) (lf 3227941))) (node (node (lf 118209782161559) (lf 9150395792063801491480) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 918833286875807796) (lf 12953526455) (lf 12953526455)) (node (lf 8120885273) (lf 1103490770423824406) (lf 8120885273) (lf 8120885273)) (node (lf 3440987) (lf 936836690403262496) (lf 3440987) (lf 3440987))) (node (node (lf 1318945) (lf 810742494416699420) (lf 1318945) (lf 1318945)) (node (lf 141300197744825) (lf 8043744286519220420662) (lf 141300197744825) (lf 141300197744825)) (node (lf 13134550210374361710628) (lf 101164197412872) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 102258473926667))) (node (node (node (lf 1122439) (lf 102261426962443) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 8456552476) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 8412697187890150195264) (lf 57729259970569) (lf 57729259970569)) (node (lf 1720444884563509310) (lf 7305604288900155785236) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879587985) (lf 119855223881739) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 963864886713696300) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1026937270118940756) (lf 6107586627) (lf 6107586627)) (node (lf 3309873) (lf 8191246163922941165590) (lf 3309873) (lf 3309873))) (node (node (lf 1677893641) (lf 7896044216647034552344) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 9150566944242804670516) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 7305541231908302716936) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309929) (lf 936849888703545382) (lf 3309929) (lf 3309929))) (node (node (lf 2617548835) (lf 981883680853491740) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 7822284280641524072506) (lf 13356277955) (lf 13356277955)) (node (lf 1859787) (lf 5534689831825006821388) (lf 1859787) (lf 1859787)) (lf 819749693805658123)))) (node (node (node (node (lf 155659) (lf 864790088797028363) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 102261426962460) (lf 11611185315) (lf 11611185315)) (node (lf 117111747322053) (lf 8043735281518988918842) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007251) (lf 7010438364923710062604) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 105561572507659) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 8412535047308448284716) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698520779) (lf 954873079011115080) (lf 14698520779) (lf 14698520779)) (node (lf 3195149) (lf 765693307493105684) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 963853888912588824) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579116744491030) (lf 7527109350565335220276) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 119855223980122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408193) (lf 6272631663363885400096) (lf 3408193) (lf 3408193))) (node (node (lf 50031738740763) (lf 900803495203504152) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 7822284278442500816950) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451415) (lf 7305604282303086018568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408255) (lf 891817192172601406) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 98964502642699) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1026930672914726940) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 102263037935674) (lf 1630279) (lf 1630279)) (node (lf 8121147447) (lf 8191075021639542636556) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 1026932871938015243) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849541) (lf 109959619330120) (lf 121509793849541) (lf 121509793849541)) (node (lf 3293463) (lf 7010483406417541988374) (lf 3293463) (lf 3293463))) (node (node (lf 7822230218758660702340) (lf 9150359763266782461976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 7527172400960118521908) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 1103503963624030216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3342667) (lf 999900283084193824) (lf 3342667) (lf 3342667))) (node (node (lf 1279038238836817932) (lf 963853889986805784) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12886466742) (lf 7896125297933001785398) (lf 12886466742) (lf 12886466742)) (node (lf 1876195) (lf 828753600028393480) (lf 1876195) (lf 1876195)) (node (lf 963853892201398296) (lf 891817186803892286) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 13221568645) (lf 100064014286859) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 1026938369496236060) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 918839885556187200) (lf 40136939708425) (lf 40136939708425)) (node (lf 140754200461496) (lf 855760901994168332) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3288473609) (lf 981902375571374166) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 918828888829296684) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 1026932873683042380) (lf 1712209) (lf 1712209)) (node (lf 3260711) (lf 7305703369191469744150) (lf 3260711) (lf 3260711))) (node (node (lf 7896026202252887867526) (lf 7379517368183718068248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 8043735278220454035508) (lf 16711622839) (lf 16711622839)) (node (lf 8120868937) (lf 134702523793446) (lf 8120868937) (lf 8120868937)) (node (lf 3318163) (lf 765702103586127908) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732817) (lf 900814488306286620) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115288670369) (lf 963870384271835190) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099004218327990436) (lf 8191210127429340741640) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 116557292929052))) (node (node (node (lf 40133852209157) (lf 900825487650652224) (lf 40133852209157) (lf 40133852209157)) (node (lf 102266125508770) (lf 7084360466799689891884) (lf 102266125508770) (lf 102266125508770)) (node (lf 7047028745) (lf 1026926275002662976) (lf 7047028745) (lf 7047028745)) (node (lf 3187075) (lf 6272613642368306118676) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 1117018060974129252) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 9150611975841031946284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916739) (lf 116556689096788) (lf 14295916739) (lf 14295916739)) (node (lf 3473717) (lf 6272613645666841002010) (lf 3473717) (lf 3473717))) (node (node (lf 101715094462613) (lf 9150422813661565763608) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414162721943142426) (lf 1026919679543509044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 6272559592575707807752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359091) (lf 7305793449980110340134) (lf 3359091) (lf 3359091))) (node (node (lf 11208532131) (lf 98964502642716) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 9150449853951027707962) (lf 13624729795) (lf 13624729795)) (node (lf 15168258218) (lf 6124985642184786214924) (lf 15168258218) (lf 15168258218)) (lf 900814492534374444)))) (node (node (node (node (lf 548883) (lf 954862086109429812) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 918839882200645660) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853765) (lf 954865384040333370) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859795) (lf 828747003226963980) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 963880280480464968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580123812) (lf 7084387488397454164012) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388921925) (lf 8412679177889687191624) (lf 44535388921925) (lf 44535388921925)) (node (lf 3211535) (lf 882806691967041556) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 1116976278524887064) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091763) (lf 837768493582991412) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376054807) (lf 1117018060370149476) (lf 6376054807) (lf 6376054807)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 7896125281440327368728) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 864791190858891318) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967062742) (lf 6272613635771236352008) (lf 14967062742) (lf 14967062742)) (node (lf 83571943637016) (lf 891820490707484740) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 1409359877) (lf 900819985864507403) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 954875276826345500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 7896107289032050409536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798679) (lf 6272640659568023879692) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 1117004865827602443) (lf 385055) (lf 385055)) (node (lf 12953460909) (lf 7527172396562072010796) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 8412670172889455689804) (lf 121510062301325) (lf 121510062301325)) (node (lf 3277083) (lf 6272631657866327261206) (lf 3277083) (lf 3277083))) (node (node (lf 30238650343447) (lf 7084360455804573614104) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 8412616116499787612212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167561) (lf 1103472078591655956) (lf 5839167561) (lf 5839167561)) (node (lf 3244369) (lf 8191210140623480274976) (lf 3244369) (lf 3244369))) (node (node (lf 4228128799) (lf 9150566928849641881624) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 9150503894947532996662) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859747) (lf 765686710423339016) (lf 1859747) (lf 1859747)) (node (lf 1116976279532273688) (lf 999903577860980798) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 11074183301) (lf 918836583665713163) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 1026940568519524380) (lf 96768164659336) (lf 96768164659336)) (node (lf 7047028807) (lf 954868680964603968) (lf 7047028807) (lf 7047028807)) (node (lf 2007261) (lf 909804097522712588) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 1117010364392734806) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 8043735273822407524396) (lf 12148170915) (lf 12148170915)) (node (lf 114912724066449) (lf 8043744303011894837332) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195179) (lf 936849887629803542) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768341) (lf 8412535036313332006936) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622745) (lf 954862085505450036) (lf 12416622745) (lf 12416622745)) (node (lf 991257) (lf 134702925938750) (lf 991257) (lf 991257)) (node (lf 3490145) (lf 7453376408669798318116) (lf 3490145) (lf 3490145))) (node (node (lf 87045020344130017658339344) (lf 1026915279751708700) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933595480224) (lf 981884782781349942) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400238713586335782) (lf 882780300735184904) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 119852807454731))) (node (node (node (lf 9740205143287027277830) (lf 954868683179196480) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288703019) (lf 8043591158634331406380) (lf 3288703019) (lf 3288703019)) (node (lf 114912455598217) (lf 105561572819008) (lf 114912455598217) (lf 114912455598217)) (node (lf 3293443) (lf 7305631310497920057364) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 136348502524006) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 1116987274044571692) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9150566962934502342742) (lf 14430134419) (lf 14430134419)) (node (lf 3408183) (lf 7453205266386399789082) (lf 3408183) (lf 3408183))) (node (node (lf 88520954912905) (lf 7822284261949826400280) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 7084387493895012302902) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 666607518621007880) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375481) (lf 909828291207708714) (lf 3375481) (lf 3375481))) (node (node (lf 11476983971) (lf 918834384642424860) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 7896107285733515526202) (lf 15235375299) (lf 15235375299)) (node (lf 2105553) (lf 7010429357724455305228) (lf 2105553) (lf 2105553)) (lf 954857684640038923)))) (node (node (node (node (lf 1204357) (lf 981883680853491723) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 1026926274868150300) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 9150548933142830039098) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040053) (lf 693631315408535564) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 109958008471563) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580074636) (lf 8043618180232095678508) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 8412697192288196706376) (lf 42336231399437) (lf 42336231399437)) (node (lf 3326223) (lf 5903651740395191353366) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283283) (lf 6862963498122637312024) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 7527136372163099492404) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 1103464381204840456) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211591) (lf 765699904562872352) (lf 3211591) (lf 3211591))) (node (node (lf 119859250946194) (lf 918817895323631640) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823350956087) (lf 7822320307239519846454) (lf 69823350956087) (lf 69823350956087)) (node (lf 778321) (lf 7231844327605877866504) (lf 778321) (lf 778321)) (node (lf 819738698689216523) (lf 999907981276201030) (lf 819738698689216523) (lf 819738698689216523)))) (node (node (node (lf 2483134469) (lf 963870384875814966) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 112158642372636) (lf 11879637157) (lf 11879637157)) (node (lf 963880284776317062) (lf 9150485886046581620800) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16712130743) (lf 7453232280287582666764) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 981901276059746388) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 8412616112101741101100) (lf 12953460909) (lf 12953460909)) (node (lf 990904631520952460) (lf 8412679180088710447180) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3490077) (lf 828753600967917590) (lf 3490077) (lf 3490077))) (node (node (lf 84023517546408279848181766) (lf 7896017195049270280216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 7822338320538517733428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991319) (lf 1103489670777962516) (lf 991319) (lf 991319)) (node (lf 3490133) (lf 7674737335355692335136) (lf 3490133) (lf 3490133))) (node (node (lf 6375596059) (lf 1026904286380720152) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 8412670160794827784246) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806309) (lf 882806691161735176) (lf 6778806309) (lf 6778806309)) (node (lf 94560953008139) (lf 999906876395864132) (lf 94560953008139) (lf 94560953008139)))) (node (node (node (lf 73735) (lf 963872580610506763) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 125351171489820) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 8412679173491640680512) (lf 57729796874309) (lf 57729796874309)) (node (lf 210015244697694) (lf 675621314945531924) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 14026940557) (lf 119853613269003) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 8043744281021662281772) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 963886876946251860) (lf 1728595) (lf 1728595)) (node (lf 3178801) (lf 7674701301061115166742) (lf 3178801) (lf 3178801))) (node (node (lf 2214797335) (lf 7084387477402337886232) (lf 2214797335) (lf 2214797335)) (node (lf 136902151184537) (lf 9150548929844295155764) (lf 136902151184537) (lf 136902151184537)) (node (lf 1558297154224275530) (lf 6051162634893771505672) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391845) (lf 855785095410728998) (lf 3391845) (lf 3391845))) (node (node (lf 12886220952) (lf 864790088797028380) (lf 12886220952) (lf 12886220952)) (node (lf 4765294659) (lf 100064014680118) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 891787499989942280) (lf 66527500755017) (lf 66527500755017)) (lf 136348502523932))) (node (node (node (lf 110511187435657) (lf 981890277923356683) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 810742499382820908) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362699792520) (lf 8043699260418551283784) (lf 114362699792520) (lf 114362699792520)) (node (lf 3383707) (lf 6272631656766815633428) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 136347898544139) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 7527091336166825705524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933397) (lf 1026938371241181270) (lf 5704933397) (lf 5704933397)) (node (lf 3391803) (lf 828753601236353050) (lf 3391803) (lf 3391803))) (node (node (lf 828750302635278484) (lf 864774698184474648) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 855787295844221082) (lf 7896044233139708969014) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853197) (lf 828744803935240200) (lf 14832853197) (lf 14832853197)) (node (lf 3473785) (lf 855777394668585002) (lf 3473785) (lf 3473785))) (node (node (lf 15235113123) (lf 100062403674140) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 9150485882748046737466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17181573296) (lf 7674512144379207122956) (lf 17181573296) (lf 17181573296)) (lf 1026915279751708683))))) (node (node (node (node (node (lf 155653) (lf 819754091852234763) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 918836583665713180) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 8412634134196832010298) (lf 117111747289283) (lf 117111747289283)) (node (lf 1666396739890462770) (lf 6272568601973985820684) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 7822239236948668891180) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500754599946) (lf 7896161336625625464904) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3293449) (lf 6494019607249497178132) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 900803493189877784) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 819754096684089396) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 9150612001129799385178) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3309887) (lf 7453277323980437848090) (lf 3309887) (lf 3309887))) (node (node (lf 32437673631771) (lf 7896107267041817853976) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 837769594705231926) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 5903651732698609958920) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 8191246178216592326704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 1116991672695062580) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 954873077803057180) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 9150611983537613340730) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523817079) (lf 828750301761896460) (lf 8523817079) (lf 8523817079))) (node (node (lf 112161729912964) (lf 963882479503720524) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243499) (lf 7527136367765052981292) (lf 4228243499) (lf 4228243499)) (node (lf 12248998395249496195084) (lf 9150611991234194735176) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3211543) (lf 6051252714582900473878) (lf 3211543) (lf 3211543))) (node (node (lf 810731505810817156) (lf 7895981166252251250712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841239) (lf 864790091347263540) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 1103489669972656136) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162443) (lf 891813892027105312) (lf 3162443) (lf 3162443))) (node (node (lf 10477894764999764770828) (lf 954846692342661144) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105565935583414) (lf 9150485880549023481910) (lf 105565935583414) (lf 105565935583414)) (node (lf 1859683) (lf 6272631650169745866760) (lf 1859683) (lf 1859683)) (node (lf 900803497418096664) (lf 7674728344649111994430) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 9463472261) (lf 1116992772206690358) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 1117009263874179100) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 8412634137495366893632) (lf 44535120453701) (lf 44535120453701)) (node (lf 140754200477940) (lf 7305766414088694906892) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3288473613) (lf 1117009263874179083) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 7896125292435443646508) (lf 12953460881) (lf 12953460881)) (node (lf 5302214727) (lf 9150566957436944203852) (lf 5302214727) (lf 5302214727)) (node (lf 3162407) (lf 765694407004733462) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 810731504266543128) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 9150503893848021368884) (lf 106115288719513) (lf 106115288719513)) (node (lf 696393) (lf 134700241584150) (lf 696393) (lf 696393)) (node (lf 3473755) (lf 999887085186564128) (lf 3473755) (lf 3473755))) (node (node (lf 35736342749213) (lf 819749693805658140) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691323553) (lf 8412679167994082541622) (lf 106115691323553) (lf 106115691323553)) (node (lf 125909316706469) (lf 7231979435594699227144) (lf 125909316706469) (lf 125909316706469)) (lf 105557411463179))) (node (node (node (lf 1237127) (lf 1116994971229945914) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 136347898544156) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 981890278728876096) (lf 7047094345) (lf 7047094345)) (node (lf 2105593) (lf 693635713455046676) (lf 2105593) (lf 2105593))) (node (node (lf 14027071633) (lf 125353386098788) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 8412697176895033917484) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586579) (lf 9150611997831264501844) (lf 6107586579) (lf 6107586579)) (node (lf 3375413) (lf 891795196571336726) (lf 3375413) (lf 3375413))) (node (node (lf 2214797321) (lf 8043618169236979400728) (lf 2214797321) (lf 2214797321)) (node (lf 1414164371814629418) (lf 981883683269722164) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350171) (lf 5534689829625983565832) (lf 122610379350171) (lf 122610379350171)) (node (lf 3342697) (lf 999900283486847014) (lf 3342697) (lf 3342697))) (node (node (lf 2885984291) (lf 1026919677798285340) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 7896071256936496496698) (lf 13624713411) (lf 13624713411)) (node (lf 1859755) (lf 5682263784414951669772) (lf 1859755) (lf 1859755)) (lf 837764092583575563)))) (node (node (node (node (lf 286731) (lf 900818890580885556) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 1116994970222805020) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 8412670162993851039802) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023651) (lf 7305586270103599759372) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 918844280247222279) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 819749697026965548) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 9150539933640156676168) (lf 14698504387) (lf 14698504387)) (node (lf 3244301) (lf 828759098391920660) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 981868287690506264) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 7822257255745224917044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653250196) (lf 1117012562812010586) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3440961) (lf 6493992592248802672672) (lf 3440961) (lf 3440961))) (node (node (lf 85231410240267290920763402) (lf 9150485864056349065240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 7896071254737473241142) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 7453178234893030866952) (lf 69825364451407) (lf 69825364451407)) (node (lf 3441023) (lf 936853188446388286) (lf 3441023) (lf 3441023)))) (node (node (node (lf 873787397950718084) (lf 837769590141796363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 109958008471580) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1116994970625966138) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800679) (lf 6272631652368769122316) (lf 8523800679) (lf 8523800679))) (node (node (lf 647185) (lf 112159246565452) (lf 647185) (lf 647185)) (node (lf 1369121227842879504) (lf 864785693300752428) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 112713566560397) (lf 1117002667207360584) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162395) (lf 7305631311597431685142) (lf 3162395) (lf 3162395))) (node (node (lf 954862087049461892) (lf 774702707247513624) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322647) (lf 7822320306140008218676) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108003719927611542) (lf 134699302060040) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3457357) (lf 101165808025632) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305586188) (lf 9150548914451132366872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819316918) (lf 8043699250522946633782) (lf 12819316918) (lf 12819316918)) (node (lf 15369789635) (lf 8191102041038283653128) (lf 15369789635) (lf 15369789635)) (node (lf 1026904286984699928) (lf 909831585313407038) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 10000375941) (lf 864793387331960843) (lf 10000375941) (lf 10000375941)) (node (lf 12416589961) (lf 117654589980700) (lf 12416589961) (lf 12416589961)) (node (lf 5436416071) (lf 7896161332227578953792) (lf 5436416071) (lf 5436416071)) (node (lf 2105589) (lf 7305793435686459179020) (lf 2105589) (lf 2105589))) (node (node (lf 5435957257) (lf 1026938371845161046) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 5436448841) (lf 1117004865827815500) (lf 5436448841) (lf 5436448841)) (node (lf 3309863) (lf 8191147084731138834454) (lf 3309863) (lf 3309863))) (node (node (lf 963870386017198214) (lf 7527091320773662916632) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 136901614297241) (lf 8412670159695316156468) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120868889) (lf 134703329247300) (lf 8120868889) (lf 8120868889)) (node (lf 3375457) (lf 792723701350400036) (lf 3375457) (lf 3375457))) (node (node (lf 4362346525) (lf 918828887084204060) (lf 4362346525) (lf 4362346525)) (node (lf 141300197695649) (lf 8412697182392592056374) (lf 141300197695649) (lf 141300197695649)) (node (lf 134155788124324) (lf 855758702970912776) (lf 134155788124324) (lf 134155788124324)) (lf 116553869918219))) (node (node (node (lf 9739988966106397196292) (lf 900825483422728203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 7379508371979579588652) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 9150611986836148224064) (lf 114912455614661) (lf 114912455614661)) (node (lf 3195139) (lf 6493974571253223391252) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 1117018059967332363) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 1026915281496997932) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916691) (lf 1117009264277127252) (lf 14295916691) (lf 14295916691)) (node (lf 3506485) (lf 828750302701420570) (lf 3506485) (lf 3506485))) (node (node (lf 88520954929289) (lf 837753102030815256) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559963) (lf 1116991671688282164) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 6493920521460625080328) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391859) (lf 891803992664358950) (lf 3391859) (lf 3391859))) (node (node (lf 11476967587) (lf 837769590141796380) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 864793391492759610) (lf 14161600707) (lf 14161600707)) (node (lf 827469) (lf 6272559594774731063308) (lf 827469) (lf 827469)) (lf 900814488306286603)))) (node (node (node (node (lf 548899) (lf 954862082686615563) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 954868679756480540) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 8043744288718243676218) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 95117487743109) (lf 981894678989979720) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 7379535393577343860780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448843) (lf 963880278265872456) (lf 5436448843) (lf 5436448843)) (node (lf 3244303) (lf 101165002719252) (lf 3244303) (lf 3244303))) (node (node (lf 83418980732527781374738436) (lf 83571339657240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 9150422829054728552500) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839052823) (lf 136347898544230) (lf 5839052823) (lf 5839052823)) (node (lf 3195205) (lf 7010510433512864399392) (lf 3195205) (lf 3195205))) (node (node (lf 12483518610) (lf 8412634115505134338072) (lf 12483518610) (lf 12483518610)) (node (lf 35738356244527) (lf 9150449851752004452406) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827034) (lf 6493974564656153624584) (lf 1827034) (lf 1827034)) (node (lf 83564762955787) (lf 936856486981271620) (lf 83564762955787) (lf 83564762955787)))) (node (node (node (lf 2483101701) (lf 918834388602028086) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 1026932871938015260) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 8043681241621995257920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798647) (lf 828753600296828940) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 112159246762060) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 7822320301741961707564) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 9150539935839179931724) (lf 121509793800333) (lf 121509793800333)) (node (lf 3375389) (lf 6493992586751244533782) (lf 3375389) (lf 3375389))) (node (node (lf 47832447000599) (lf 7379508360984463310872) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 900818888366293044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885333) (lf 1103473178103300116) (lf 8120885333) (lf 8120885333)) (node (lf 3342673) (lf 855771897110446112) (lf 3342673) (lf 3342673))) (node (node (lf 6375612447) (lf 981868290106933272) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 918834387998048310) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 7010555456314998652936) (lf 1876069) (lf 1876069)) (node (lf 1116976278524854283) (lf 7674737355146901635140) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 13221666949) (lf 954865384644313146) (lf 13221666949) (lf 13221666949)) (node (lf 101166211170440) (lf 119853613269020) (lf 101166211170440) (lf 101166211170440)) (node (lf 4899528713) (lf 9150539929242110165056) (lf 4899528713) (lf 4899528713)) (node (lf 2007229) (lf 5903633724897170210836) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 117656804900950) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 8412670155297269645356) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 8412679184486756958292) (lf 14027432081) (lf 14027432081)) (node (lf 3244331) (lf 999900282413105174) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 819738701910687768) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 8043744285419708792884) (lf 16711622837) (lf 16711622837)) (node (lf 8120770585) (lf 1103490773510832196) (lf 8120770585) (lf 8120770585)) (node (lf 3514795) (lf 8191246171619522560036) (lf 3514795) (lf 3514795))) (node (node (lf 106113677861009) (lf 1116987273641295900) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933327044768) (lf 9150611981338590085174) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214755541699262988326) (lf 7453376393276635529224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 125353386082332))) (node (node (node (lf 10268778629) (lf 954868679756480523) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 8412526040109193527340) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 1116998269160849472) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 136347495743499) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 6863008549512073887796) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 981902374967394390) (lf 14698569923) (lf 14698569923)) (node (lf 3424567) (lf 720660609754202138) (lf 3424567) (lf 3424567))) (node (node (lf 101715631349909) (lf 7896071238244798824472) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911211163) (lf 7379535399074901999670) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 5903633718300100444168) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408249) (lf 999900283755282474) (lf 3408249) (lf 3408249))) (node (node (lf 12013854883) (lf 954863182198259740) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 8043681238323460374586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2105521) (lf 7231790286609372577804) (lf 2105521) (lf 2105521)) (lf 963864884028997643)))) (node (node (node (node (lf 1335429) (lf 1026919680147488820) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 105559961894940) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 963872583295090746) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007269) (lf 6051252709085342334988) (lf 2007269) (lf 2007269))) (node (node (lf 94567664820356) (lf 1117002667811340360) (lf 94567664820356) (lf 94567664820356)) (node (lf 3288719403) (lf 8412553061706957799468) (lf 3288719403) (lf 3288719403)) (node (lf 5167996941) (lf 981894676775387208) (lf 5167996941) (lf 5167996941)) (node (lf 3178773) (lf 6272586621870053474326) (lf 3178773) (lf 3178773))) (node (node (lf 99516071190661) (lf 7084324427007554584600) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 7822284277342989189172) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631447) (lf 1103469878763061256) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227975) (lf 828759099197227040) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 7896161310237346398232) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956079) (lf 7896107283534492270646) (lf 69823350956079) (lf 69823350956079)) (node (lf 778273) (lf 7305631303900850290696) (lf 778273) (lf 778273)) (node (lf 837753097467133963) (lf 108864000032838) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 4630618117) (lf 981884780365135883) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 963886874261880860) (lf 12416508069) (lf 12416508069)) (node (lf 109964519030918) (lf 900825487046672448) (lf 109964519030918) (lf 109964519030918)) (node (lf 16577650871) (lf 7305676342096147333132) (lf 16577650871) (lf 16577650871))) (node (node (lf 1179782) (lf 981901273039798283) (lf 1179782) (lf 1179782)) (node (lf 11879686289) (lf 900814490319781932) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989720716) (lf 963882477289128012) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3522845) (lf 7305658333195195957270) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279781031942) (lf 8043591147639215128600) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719541) (lf 7896125296833490157620) (lf 106115288719541) (lf 106115288719541)) (node (lf 712729) (lf 1103490770289606676) (lf 712729) (lf 712729)) (node (lf 3539285) (lf 8191246169420499304480) (lf 3539285) (lf 3539285))) (node (node (lf 4228112407) (lf 1116976278525493272) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 954863183406465078) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 891813890416492552) (lf 7047258149) (lf 7047258149)) (node (lf 98965106622492) (lf 936857581124190278) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 188423) (lf 981886979388424203) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1117018059967332380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 963875880219361344) (lf 44535120437257) (lf 44535120437257)) (node (lf 210015244697662) (lf 6125012668180596998164) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10805715081) (lf 1117012563415990362) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 8412679162496524402732) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 8412697198885266473044) (lf 5839167571) (lf 5839167571)) (node (lf 3211569) (lf 8191210135125922136086) (lf 3211569) (lf 3211569))) (node (node (lf 1677910025) (lf 7379535382582227583000) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 963869284760207412) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 6272523563778688778248) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359079) (lf 882806693175001126) (lf 3359079) (lf 3359079))) (node (node (lf 12886220944) (lf 900818886352863260) (lf 12886220944) (lf 12886220944)) (node (lf 5033730115) (lf 1116992771602710582) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738633) (lf 909801898499457032) (lf 66527500738633) (lf 66527500738633)) (lf 136347495137291))) (node (node (node (lf 13490069641) (lf 1026926277217255488) (lf 13490069641) (lf 13490069641)) (node (lf 3288703013) (lf 6863008545114027376684) (lf 3288703013) (lf 3288703013)) (node (lf 114362699776136) (lf 8412634141893413404744) (lf 114362699776136) (lf 114362699776136)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 774702701744455704) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 7822239241346715402292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 1117010363385954390) (lf 5704818709) (lf 5704818709)) (node (lf 3440955) (lf 6494019610548032061466) (lf 3440955) (lf 3440955))) (node (node (lf 828746454143238280) (lf 9150449835259330035736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295844155546) (lf 8043618185729653817398) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832804045) (lf 7010438362724686807048) (lf 14832804045) (lf 14832804045)) (node (lf 3506553) (lf 855785096081817648) (lf 3506553) (lf 3506553))) (node (node (lf 8338730055520019054755) (lf 1116992771199516700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 900822188511789114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931)) (lf 94564845453323))))) (node (node (node (node (node (lf 286725) (lf 837768490630152203) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 954865381221548060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 9150503897146556252218) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023669) (lf 6493929530858903093260) (lf 2023669) (lf 2023669))) (node (node (lf 352267) (lf 1116998268757737483) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 7896026213243641315372) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 8043735289215570313288) (lf 120410282221763) (lf 120410282221763)) (node (lf 3326217) (lf 828755799856988180) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 918817891967795224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 7084387492795500675124) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364884) (lf 1026940570264436826) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3350935) (lf 855768598575562778) (lf 3350935) (lf 3350935))) (node (node (lf 50029859676187) (lf 8043681219631762702360) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 7379562420672666271798) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 6272586614173472079880) (lf 8523604059) (lf 8523604059)) (node (lf 3359103) (lf 891809490222497840) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 1116991671687872523) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 963880277192015900) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 1026922978078392378) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121147495) (lf 7010483400919983849484) (lf 8121147495) (lf 8121147495))) (node (node (lf 139275) (lf 981896874993221643) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 7822284272944942678060) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 1026930674659786824) (lf 114912724082885) (lf 114912724082885)) (node (lf 3227927) (lf 6493974572352735019030) (lf 3227927) (lf 3227927))) (node (node (lf 954846693886673028) (lf 8043555118842196099096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617327796375) (lf 9150449850652492824628) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 1103490769484300296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195211) (lf 909828290536620064) (lf 3195211) (lf 3195211))) (node (node (lf 1279039888305635348) (lf 8043744270026546003992) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935583414) (lf 900819989488533558) (lf 105565935583414) (lf 105565935583414)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (node (lf 918817895927611416) (lf 882809987549134910) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 10000343173) (lf 1116992771199516683) (lf 10000343173) (lf 10000343173)) (node (lf 12416589989) (lf 116556688949276) (lf 12416589989) (lf 12416589989)) (node (lf 4899528773) (lf 918839883945574464) (lf 4899528773) (lf 4899528773)) (node (lf 1153058410315284664) (lf 7674701295563557027852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5435957261) (lf 116557293273172) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8043699245025388494892) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 981896877409255500) (lf 6375989323) (lf 6375989323)) (node (lf 3211559) (lf 828759098526138390) (lf 3211559) (lf 3211559))) (node (node (lf 819738705199775878) (lf 6863008534118911098904) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136902151184567) (lf 918833288486420532) (lf 136902151184567) (lf 136902151184567)) (node (lf 991317) (lf 1103489671583268896) (lf 991317) (lf 991317)) (node (lf 3490139) (lf 828753601907441700) (lf 3490139) (lf 3490139))) (node (node (lf 35736342732825) (lf 837764092583575580) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744801) (lf 963870382661222454) (lf 141300197744801) (lf 141300197744801)) (node (lf 134155788370116) (lf 7305766411889671651336) (lf 134155788370116) (lf 134155788370116)) (lf 109960223064092))) (node (node (node (lf 1368199) (lf 1116994970222805003) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 6715425585324827770924) (lf 12550774955) (lf 12550774955)) (node (lf 5436416009) (lf 9150566950839874437184) (lf 5436416009) (lf 5436416009)) (node (lf 17249018049) (lf 6051252713483388846100) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 125351171489803) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 9150566939844758159404) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430150867) (lf 1026937271729553492) (lf 14430150867) (lf 14430150867)) (node (lf 3391797) (lf 999881587628425238) (lf 3391797) (lf 3391797))) (node (node (lf 88520954929301) (lf 8412553050711841521688) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629402) (lf 1026919677932896308) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 121510733439179) (lf 5903624711100845686792) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 101166210678822) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 98962892029980) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8412580091001303466042) (lf 14161584323) (lf 14161584323)) (node (lf 1663147) (lf 5903624713299868942348) (lf 1663147) (lf 1663147)) (lf 864785690750451723)))) (node (node (node (node (lf 548875) (lf 918833289090400308) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 102263037575196) (lf 15369281699) (lf 15369281699)) (node (lf 112713432342661) (lf 954865382429720634) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 918844284206678088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 9150404810258172526636) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860459299010) (lf 954873080621727816) (lf 119860459299010) (lf 119860459299010)) (node (lf 3260685) (lf 792714905257377812) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 1026904284635299864) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 8043618184630142189620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 1117018059967348836) (lf 1761367) (lf 1761367)) (node (lf 3506497) (lf 828752502127362080) (lf 3506497) (lf 3506497))) (node (node (lf 85232590831888008332066826) (lf 900803496814116888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787683500) (lf 8043645207327418089526) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825364418639) (lf 693629116385280008) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506559) (lf 999903583229689918) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 864791188308672523) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1117002666804314140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 7527172407557188288576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800663) (lf 828752500785184780) (lf 8523800663) (lf 8523800663))) (node (node (lf 253963) (lf 112157031759883) (lf 253963) (lf 253963)) (node (lf 11215908654132681342992) (lf 9150449846254446313516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301381) (lf 7896161338824648720460) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195163) (lf 8191075027137100775446) (lf 3195163) (lf 3195163))) (node (node (lf 954862087250813060) (lf 6715425574329711493144) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135801968320663) (lf 7896107282434980642868) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 1103463281961631756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178833) (lf 7305766425083811184672) (lf 3178833) (lf 3178833))) (node (node (lf 2214846491) (lf 963853891597418520) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8412634131997808754742) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 6494019600652427411464) (lf 15369789603) (lf 15369789603)) (node (lf 1026904284635267083) (lf 8191291221909447508030) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 11074117765) (lf 900822189115768890) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 1117010363385823260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874311) (lf 8043735284817523802176) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105565) (lf 7453376395475658784780) (lf 2105565) (lf 2105565))) (node (node (lf 3288604689) (lf 117656804704342) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 918828890439909420) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 112158642585676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326247) (lf 792716004769005590) (lf 3326247) (lf 3326247))) (node (node (lf 963870385950048390) (lf 7822239225953552613400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 954862083894837300) (lf 12953526453) (lf 12953526453)) (node (lf 991305) (lf 134703463465030) (lf 991305) (lf 991305)) (node (lf 3408225) (lf 855774096133701668) (lf 3408225) (lf 3408225))) (node (node (lf 4362346521) (lf 954857684640038940) (lf 4362346521) (lf 4362346521)) (node (lf 7121298999747529801888) (lf 981884781170737206) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273252903) (lf 7305793433487435923464) (lf 57731273252903) (lf 57731273252903)) (lf 117656804573212))) (node (node (node (lf 79791760533807327459983364) (lf 918839886160166976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 7527082324569524437036) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 1026926276613275712) (lf 110514274869385) (lf 110514274869385)) (node (lf 3252619) (lf 828750302298767380) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 125353386295396) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 1116987273641771052) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698602707) (lf 8412697199984778100822) (lf 14698602707) (lf 14698602707)) (node (lf 3522869) (lf 7010483408616565243930) (lf 3522869) (lf 3522869))) (node (node (lf 101715631349911) (lf 7379562404179991855128) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916399648923) (lf 98964503052340) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 828743704423596040) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424627) (lf 792726999885283370) (lf 3424627) (lf 3424627))) (node (node (lf 12013838499) (lf 864791188308672540) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 7527172404258653405242) (lf 15235342531) (lf 15235342531)) (node (lf 827437) (lf 6493920523659648335884) (lf 827437) (lf 827437)) (lf 918828891043889196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869285364187188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 963875879145439260) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 8412679170193105797178) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691))) (node (node (lf 112709673787525) (lf 1026930675263766600) (lf 112709673787525) (lf 112709673787525)) (node (lf 846773498580123788) (lf 7527109346167288709164) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921869) (lf 9150548940839411433544) (lf 44535388921869) (lf 44535388921869)) (node (lf 3260687) (lf 909808495569223700) (lf 3260687) (lf 3260687))) (node (node (lf 99516071190675) (lf 6641602569237720039448) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 837768495193604148) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 1103458883646619656) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227973) (lf 747685506053357600) (lf 3227973) (lf 3227973))) (node (node (lf 14631002258) (lf 918817893713018904) (lf 14631002258) (lf 14631002258)) (node (lf 35738356244511) (lf 864791192469504054) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827030) (lf 828750301493461000) (lf 1827030) (lf 1827030)) (node (lf 810731504870522904) (lf 107764488405060) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 4630585349) (lf 918834384642424843) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 112157031759900) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 8412616123096857378880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986667575) (lf 7010510422517748121612) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 112158642372619) (lf 647215) (lf 647215)) (node (lf 1450157) (lf 7896107278036934131756) (lf 1450157) (lf 1450157)) (node (lf 990906280989769924) (lf 954875279644983372) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3391773) (lf 828752501456273430) (lf 3391773) (lf 3391773))) (node (node (lf 84022336846697872777953286) (lf 7527082313574408159256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 9150485879449511854132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167513) (lf 1103478675661520916) (lf 5839167513) (lf 5839167513)) (node (lf 3391829) (lf 7305793446681575456800) (lf 3391829) (lf 3391829))) (node (node (lf 2080595991) (lf 1026904284770107416) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 7896161326730020814902) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047258211) (lf 792708308187611144) (lf 7047258211) (lf 7047258211)) (node (lf 83571944439832) (lf 891820485338775620) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 13221798021) (lf 954865381221548043) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275464) (lf 1117012562409111580) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259986953) (lf 954868682575216704) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810621) (lf 6493929535256949604372) (lf 1810621) (lf 1810621))) (node (node (lf 10805715085) (lf 117656200593419) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 9150539918246993887276) (lf 12550856883) (lf 12550856883)) (node (lf 14027399313) (lf 963886875335639124) (lf 14027399313) (lf 14027399313)) (node (lf 3260715) (lf 101165136936982) (lf 3260715) (lf 3260715))) (node (node (lf 1677910037) (lf 9150404799263056248856) (lf 1677910037) (lf 1677910037)) (node (lf 12953526425) (lf 8412679166894570913844) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 134703328591940) (lf 1794139) (lf 1794139)) (node (lf 3539297) (lf 828755801064947750) (lf 3539297) (lf 3539297))) (node (node (lf 105563922038928) (lf 94566456066076) (lf 105563922038928) (lf 105563922038928)) (node (lf 9445602263833815416992) (lf 1026920779055136822) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500755045) (lf 7674737322161552801800) (lf 66527500755045) (lf 66527500755045)) (lf 125351036682251))) (node (node (node (lf 13490004101) (lf 963875882433953856) (lf 13490004101) (lf 13490004101)) (node (lf 3020251173) (lf 810742497772208172) (lf 3020251173) (lf 3020251173)) (node (lf 936859236700815496) (lf 7822338331533634011208) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3449251) (lf 8191075026037589147668) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 8456552459) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 7084369478396991160372) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 1026938369630568534) (lf 14698569875) (lf 14698569875)) (node (lf 3522871) (lf 7305649328194964455450) (lf 3522871) (lf 3522871))) (node (node (lf 101715094446217) (lf 8043645190834743672856) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 7527109351664846848054) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 6051207670890045292552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424633) (lf 101166479114282) (lf 3424633) (lf 3424633))) (node (node (lf 15235080355) (lf 981884780365135900) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 8412616119798322495546) (lf 1613893) (lf 1613893)) (node (lf 1712305) (lf 7305577262904345001996) (lf 1712305) (lf 1712305)) (lf 981879282806915083)))) (node (node (node (node (lf 1597573) (lf 1026919677798285323) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1116998268757737500) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 8412697184591615311930) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007253) (lf 6125039685380314759180) (lf 2007253) (lf 2007253))) (node (node (lf 112159850864772) (lf 1117002666804314123) (lf 112159850864772) (lf 112159850864772)) (node (lf 3288719399) (lf 9150422824656682041388) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 9150566955237920948296) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195157) (lf 828747003898052630) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235077) (lf 7379472332187444281368) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1103472077786349576) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260743) (lf 792721502327144480) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 8412670144302153367576) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 8043681236124437119030) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376005665) (lf 7674566185375712411656) (lf 6376005665) (lf 6376005665)) (node (lf 864774700399067160) (lf 114361558171728) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 2483200005) (lf 1026920779659116598) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 981901273039798300) (lf 11208532105) (lf 11208532105)) (node (lf 117661167575174) (lf 7822338327135587500096) (lf 117661167575174) (lf 117661167575174)) (node (lf 136356019486902) (lf 765688909446594572) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1187857) (lf 1026937269984591883) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 5436465227) (lf 9150548943038434689100) (lf 5436465227) (lf 5436465227)) (node (lf 3277089) (lf 8191102048734865047574) (lf 3277089) (lf 3277089))) (node (node (lf 100615582834835) (lf 8412526029114077249560) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 8043699249423435006004) (lf 12416639157) (lf 12416639157)) (node (lf 8120885321) (lf 134700107366420) (lf 8120885321) (lf 8120885321)) (node (lf 3359067) (lf 891800694129475616) (lf 3359067) (lf 3359067))) (node (node (lf 6375596055) (lf 83571340263448) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 9150539923744552026166) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 909828288926007304) (lf 57731139018789) (lf 57731139018789)) (node (lf 98959536390155) (lf 999907975907491910) (lf 98959536390155) (lf 98959536390155)))) (node (node (node (lf 319495) (lf 1026922978682372154) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 125352782102556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7047028805) (lf 9150548936441364922432) (lf 7047028805) (lf 7047028805)) (node (lf 1720444884563509310) (lf 828747003763834900) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456905) (lf 1117012562409111563) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 963864885103083564) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9150566961834990714964) (lf 6107603027) (lf 6107603027)) (node (lf 3244337) (lf 855766399552307222) (lf 3244337) (lf 3244337))) (node (node (lf 18143619751945) (lf 7527109335172172431384) (lf 18143619751945) (lf 18143619751945)) (node (lf 9150449853405433594008) (lf 8412697181293080428596) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1558297154224209946) (lf 6493884492663606050824) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615))) (node (node (lf 105563922038928) (lf 918833285130780700) (lf 105563922038928) (lf 105563922038928)) (node (lf 5033746499) (lf 7379562422871689527354) (lf 5033746499) (lf 5033746499)) (node (lf 1621361843598311496) (lf 936823496263729160) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 8455946251))) (node (node (node (lf 13490135177) (lf 1026926274868150283) (lf 13490135177) (lf 13490135177)) (node (lf 3288702989) (lf 7084369473998944649260) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 918844281992085576) (lf 1663051) (lf 1663051)) (node (lf 3211529) (lf 828752501322055700) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 810731499300290584) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8043600170231632674868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531270608053633044) (lf 117656200724566) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3506491) (lf 828755800259641370) (lf 3506491) (lf 3506491))) (node (node (lf 828750302635278472) (lf 864774699795087384) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846779546229620890) (lf 8412553067204515938358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510666338508) (lf 7305586267904576503816) (lf 121510666338508) (lf 121510666338508)) (node (lf 3539321) (lf 101166881767472) (lf 3539321) (lf 3539321))) (node (node (lf 1351717) (lf 100064014286876) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 7822338323837052616762) (lf 112713432342723) (lf 112713432342723)) (node (lf 974899) (lf 666609717644263436) (lf 974899) (lf 974899)) (lf 1116987274648551468))))) (node (node (node (node (node (lf 548869) (lf 864790093561856052) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 1026922976333217820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 918836587021303866) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007267) (lf 828744804203675660) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 105562176995392) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 8043600165833586163756) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 8412670170690432434248) (lf 13758980291) (lf 13758980291)) (node (lf 3178765) (lf 7453250299084138692628) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 954846689523630104) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 7379535397975390371892) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 1117012562409209946) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375425) (lf 7305793443383040573466) (lf 3375425) (lf 3375425))) (node (node (lf 50031738724379) (lf 8412616101106624823320) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 7527136373262611120182) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 828747002958528520) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 999895881279586352) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 98965107228724) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 981894675969933340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 1116994970223165498) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121147479) (lf 7305631306099873546252) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 1026932874287022156) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 8043645201829859950636) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 1117002666804559944) (lf 114912724082829) (lf 114912724082829)) (node (lf 3277079) (lf 828750302432985110) (lf 3277079) (lf 3277079))) (node (node (lf 954862087250813074) (lf 8412490000317058220056) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642742935) (lf 864790092957876276) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 1103496267042521096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244363) (lf 936849888300892192) (lf 3244363) (lf 3244363))) (node (node (lf 1279039888305635340) (lf 8412679151501408124952) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12886466746) (lf 7822338321638029361206) (lf 12886466746) (lf 12886466746)) (node (lf 6778806339) (lf 738665112659066888) (lf 6778806339) (lf 6778806339)) (node (lf 954846692946640920) (lf 7674737351848366751806) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 11074084997) (lf 100064618856502) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 981902372551442460) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 9150503900445091135552) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153058410315284664) (lf 8191210129628363997196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731785) (lf 116556688949259) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 8412634126500250615852) (lf 3691421747) (lf 3691421747)) (node (lf 6375989319) (lf 9150611993433217990732) (lf 6375989319) (lf 6375989319)) (node (lf 3227943) (lf 7010555464011580047382) (lf 3227943) (lf 3227943))) (node (node (lf 963853893275631750) (lf 7084369463003828371480) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639129) (lf 7896161325630509187124) (lf 12416639129) (lf 12416639129)) (node (lf 696345) (lf 134700912672800) (lf 696345) (lf 696345)) (node (lf 3539291) (lf 7453250307880231714852) (lf 3539291) (lf 3539291))) (node (node (lf 2214830105) (lf 864785690750451740) (lf 2214830105) (lf 2214830105)) (node (lf 106115557171361) (lf 9150548930943806783542) (lf 106115557171361) (lf 106115557171361)) (node (lf 134155788370084) (lf 7674701293364533772296) (lf 134155788370084) (lf 134155788370084)) (lf 112155286536203))) (node (node (node (lf 1630343) (lf 102263037575179) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 6862999537914772619308) (lf 12550758563) (lf 12550758563)) (node (lf 57729796874249) (lf 981890280339488832) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105537) (lf 6125039689778361270292) (lf 2105537) (lf 2105537))) (node (node (lf 7674638256168252833928) (lf 1117018059967332359) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856916) (lf 981879285223211052) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698586323) (lf 1117009263874326612) (lf 14698586323) (lf 14698586323)) (node (lf 3424565) (lf 6125039693076896153626) (lf 3424565) (lf 3424565))) (node (node (lf 84122774184073) (lf 837753100420202520) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814563866) (lf 9150611980239078457396) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 121510733373595) (lf 6051198663690790535176) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 8191210143922015158310) (lf 3482023) (lf 3482023))) (node (node (lf 3422904355) (lf 1116991671687872540) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 864793389882146874) (lf 15235326147) (lf 15235326147)) (node (lf 15235375275) (lf 6051198665889813790732) (lf 15235375275) (lf 15235375275)) (lf 900814488306286599)))) (node (node (node (node (lf 286739) (lf 918833285130780683) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 900825483422728220) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377215173) (lf 9150539925943575281722) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 954873081225707592) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 819749698637578284) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 8043744296414825070664) (lf 1679437) (lf 1679437)) (node (lf 3162383) (lf 855785094202769428) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465157) (lf 83569729044504) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512784544503480342) (lf 8412553066105004310580) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376054855) (lf 125352782119012) (lf 6376054855) (lf 6376054855)) (node (lf 3522881) (lf 738678306798600224) (lf 3522881) (lf 3522881))) (node (node (lf 85232590957989897410068490) (lf 7822338305145354944536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 8412580088802280210486) (lf 1564735) (lf 1564735)) (node (lf 14967062742) (lf 6051252706886319079432) (lf 14967062742) (lf 14967062742)) (node (lf 3539327) (lf 104465953521726) (lf 3539327) (lf 3539327)))) (node (node (node (lf 872488965) (lf 900819990092513334) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 109959619084316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 7822320312737077985344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800631) (lf 738667311682322444) (lf 8523800631) (lf 8523800631))) (node (node (lf 385035) (lf 1117004866834595916) (lf 385035) (lf 385035)) (node (lf 1369129474381430800) (lf 864785694911365164) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724033677) (lf 8043735291414593568844) (lf 114912724033677) (lf 114912724033677)) (node (lf 3244315) (lf 720658410730946582) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 6862999526919656341528) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8043681235024925491252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712789) (lf 1103490769752735756) (lf 712789) (lf 712789)) (node (lf 3211601) (lf 7674701306558673305632) (lf 3211601) (lf 3211601))) (node (node (lf 2214846487) (lf 8412697165899917639704) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 918834386387435574) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859779) (lf 7010528434717234380808) (lf 1859779) (lf 1859779)) (node (lf 83571944243224) (lf 936853183077679166) (lf 83571944243224) (lf 83571944243224)))) (node (node (node (lf 13221601413) (lf 900822184887795723) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275492) (lf 117656200593436) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453641) (lf 8412670166292385923136) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105533) (lf 891789699013197836) (lf 2105533) (lf 2105533))) (node (node (lf 5436088337) (lf 117654589980683) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 7896161321232462676012) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 1117004866230616140) (lf 14027432137) (lf 14027432137)) (node (lf 3162411) (lf 855785094336987158) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 8043600154838469885976) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 9150539922645040398388) (lf 106115288703129) (lf 106115288703129)) (node (lf 598041) (lf 16443179112) (lf 598041) (lf 598041)) (node (lf 3440993) (lf 7305793448880598712356) (lf 3440993) (lf 3440993))) (node (node (lf 4362346513) (lf 981879282806915100) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933595545776) (lf 9150566945342316298294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400238713586335814) (lf 7674728314962298044424) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 117653515763723))) (node (node (node (lf 9740205138888510980100) (lf 918839882200645643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 1116998268758048832) (lf 114912455614601) (lf 114912455614601)) (node (lf 3260675) (lf 7010483405318030360596) (lf 3260675) (lf 3260675))) (node (node (lf 5570207763) (lf 125352782102539) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 94566456541228) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 981902373356781654) (lf 14430134467) (lf 14430134467)) (node (lf 3359031) (lf 7305631313796454940698) (lf 3359031) (lf 3359031))) (node (node (lf 101715094462601) (lf 7527136356769936703512) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399583387) (lf 1116991672091082804) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253867210) (lf 7305577260705321746440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3252619) (lf 855785095679164458) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 900819985864507420) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 7822320309438543102010) (lf 14161633475) (lf 14161633475)) (node (lf 630829) (lf 828743704692031500) (lf 630829) (lf 630829)) (lf 918828887084204043)))) (node (node (node (node (lf 1106053) (lf 963869282075574283) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 981890277923356700) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 963872581684478010) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108019663920054450) (lf 7453178237092054122508) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112711552868493) (lf 109960223309896) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 7822257251347178405932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996997) (lf 963880279876485192) (lf 5167996997) (lf 5167996997)) (node (lf 3293455) (lf 999880488116797460) (lf 3293455) (lf 3293455))) (node (node (lf 117108257235091) (lf 6715389545532692463640) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 7379562419573154644020) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 1103463281693196296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162439) (lf 6494019613846566944800) (lf 3162439) (lf 3162439))) (node (node (lf 14631256219) (lf 9150503878454858579992) (lf 14631256219) (lf 14631256219)) (node (lf 69823350956091) (lf 7527172402059630149686) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967062742) (lf 7010483398720960593928) (lf 14967062742) (lf 14967062742)) (node (lf 819738704125280280) (lf 936857586492899398) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1409392645) (lf 954863182198259723) (lf 1409392645) (lf 1409392645)) (node (lf 100066766635142) (lf 1117004865827602460) (lf 100066766635142) (lf 100066766635142)) (node (lf 118210990497987) (lf 900825485436059712) (lf 118210990497987) (lf 118210990497987)) (node (lf 16712130775) (lf 7305658327697637818380) (lf 16712130775) (lf 16712130775))) (node (node (lf 81605370723245044590002182) (lf 963886877550231636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 8043681230626878980140) (lf 106114751766673) (lf 106114751766673)) (node (lf 990906280989769868) (lf 8043744298613848326220) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3440925) (lf 738672809240461334) (lf 3440925) (lf 3440925))) (node (node (lf 84023517438318590189256710) (lf 7822230218754297856024) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 900818889976905780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712777) (lf 134702523645972) (lf 712777) (lf 712777)) (node (lf 3424597) (lf 882793494874718240) (lf 3424597) (lf 3424597))) (node (node (lf 4228112411) (lf 9150611964845915668504) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 8043735279319965663286) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806341) (lf 855785093397463048) (lf 6778806341) (lf 6778806341)) (node (lf 83571339624459) (lf 936856481612562500) (lf 83571339624459) (lf 83571339624459)))) (node (node (node (lf 7231862348606289805445) (lf 963872583899070522) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166882259080) (lf 119855223881756) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416069) (lf 8043744292016778559552) (lf 5436416069) (lf 5436416069)) (node (lf 140753864720572) (lf 828744804740546580) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 11879456909) (lf 1026940568519524363) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 954857687458938924) (lf 12282388643) (lf 12282388643)) (node (lf 114912656949392) (lf 9150548947436481200212) (lf 114912656949392) (lf 114912656949392)) (node (lf 3457325) (lf 7305766419586253045782) (lf 3457325) (lf 3457325))) (node (node (lf 18143619768329) (lf 819738703521300504) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 963869283149594676) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375461) (lf 828759099599880230) (lf 3375461) (lf 3375461))) (node (node (lf 10805772432) (lf 819754091852234780) (lf 10805772432) (lf 10805772432)) (node (lf 1597507) (lf 1116992771199909942) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 8191246156226359771144) (lf 57731273498697) (lf 57731273498697)) (lf 6845333515))) (node (node (node (lf 10268844169) (lf 963875879145439243) (lf 10268844169) (lf 10268844169)) (node (lf 3020251149) (lf 9150395803058917769260) (lf 3020251149) (lf 3020251149)) (node (lf 110514207752328) (lf 7896125307828606435400) (lf 110514207752328) (lf 110514207752328)) (node (lf 3547567) (lf 720657311219318804) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 136348502573176) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 7379517383576880857140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 9150611998930776129622) (lf 1744981) (lf 1744981)) (node (lf 3359035) (lf 6272640667264605274138) (lf 3359035) (lf 3359035))) (node (node (lf 720660063086346376) (lf 8412580072309605793816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855787295844221098) (lf 7822257256844736544822) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853205) (lf 6493929528659879837704) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 8191210146121038413866) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 1026920777309929500) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 900822186901176378) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248690353) (lf 7453151215494289850380) (lf 17248690353) (lf 17248690353)) (lf 1026915282100977708)))) (node (node (node (node (lf 1204359) (lf 98962892029963) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 105561572507676) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 9150566947541339553850) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007221) (lf 6272613637970259607564) (lf 2007221) (lf 2007221))) (node (node (lf 918828891648401540) (lf 109960223506504) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259887) (lf 837764097147093036) (lf 4228259887) (lf 4228259887)) (node (lf 5436448781) (lf 981894678385999944) (lf 5436448781) (lf 5436448781)) (node (lf 3227925) (lf 7010456384819777716246) (lf 3227925) (lf 3227925))) (node (node (lf 117110136316053) (lf 7527046284777389129752) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 8043645206227906461748) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 1103478674856214536) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293511) (lf 855785095008075808) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 954846690732048408) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 8412616117599299239990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 663585) (lf 8191075019440519381000) (lf 663585) (lf 663585)) (node (lf 864774695634010123) (lf 122058139566174) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 4630683653) (lf 1026920777309929483) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 1026937269984591900) (lf 12416589991) (lf 12416589991)) (node (lf 117661100425350) (lf 7896125303430559924288) (lf 117661100425350) (lf 117661100425350)) (node (lf 2039929) (lf 792710507210866700) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 116555078336523) (lf 1140957193) (lf 1140957193)) (node (lf 1581233) (lf 900814491930394668) (lf 1581233) (lf 1581233)) (node (lf 5436465223) (lf 963882478899740748) (lf 5436465223) (lf 5436465223)) (node (lf 3195173) (lf 6494019608349008805910) (lf 3195173) (lf 3195173))) (node (node (lf 118207768879251) (lf 810731502655930392) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 8412634130898297126964) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839069209) (lf 1103489670912180246) (lf 5839069209) (lf 5839069209)) (node (lf 3391835) (lf 909815092638990368) (lf 3391835) (lf 3391835))) (node (node (lf 6375858207) (lf 1116976278928293912) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 954863185017077814) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 936849886690279432) (lf 6778560549) (lf 6778560549)) (lf 100059182235659))) (node (node (node (lf 581639) (lf 1026922976333217803) (lf 581639) (lf 581639)) (node (lf 10994520702000933650442) (lf 136347495743516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 4899512329) (lf 963875881829974080) (lf 4899512329) (lf 4899512329)) (node (lf 210015244501054) (lf 7010456383720266088468) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 14026940553) (lf 119855828156506) (lf 14026940553) (lf 14026940553)) (node (lf 6863008549520194945170) (lf 9150548925446248644652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 981901275455766612) (lf 6107619411) (lf 6107619411)) (node (lf 3260721) (lf 7305793441184017317910) (lf 3260721) (lf 3260721))) (node (node (lf 2214797333) (lf 7822257240352062128152) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 981883681659109428) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 7010393326728413020168) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383))) (node (node (lf 1335331) (lf 954862082686615580) (lf 1335331) (lf 1335331)) (node (lf 5570617411) (lf 7527136375461634375738) (lf 5570617411) (lf 5570617411)) (node (lf 1621361843598295112) (lf 999873891047030792) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 810742494416699403))) (node (node (node (lf 7379382255801213173892) (lf 105559961894923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020201997) (lf 7379517379178834346028) (lf 3020201997) (lf 3020201997)) (node (lf 99739700883462732043010058) (lf 9150503904843137646664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3227913) (lf 738671709728833556) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 819738698689249304) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 8412535051706494795828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1117010363788755030) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875))) (node (node (lf 828750302635262088) (lf 7527172385566955733016) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 855786745484361882) (lf 837769593094619190) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 8191210149419573297200) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275619) (lf 864793387331960860) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111478853827) (lf 7896125300132025040954) (lf 117111478853827) (lf 117111478853827)) (node (lf 811059) (lf 5903633720499123699724) (lf 811059) (lf 811059)) (lf 1116987273641295883))))))
set_option maxRecDepth 524288 in
private def p32521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fd602890068c93186432445c78c36171a17dc61f05f50bf630f82fc846f019411b45058c3a14120a5c06302950536031814c80ff018403f414980c605220a3c063028d172e30d85ca8b93186c2e4450b8c3a142a283c61d0a0d140e30e85028a13187428442f98c3e0be217fc61f05fd0bde30f82f68c8f1864323443d80ce10f27e2c61f1fe91b260328fc482cb018c0b286c8a1fb16bc01546e981e6051603181448cff19fc3b786dd055d1b5e37487670dad428e06490a2a1f70e2414846438c6e190a156c29f019a0ebc15650f9875a076221fc067087d43de2c985950e0713b42ba43d38e921c0a1e6c3d30c9e0f32394c7050e511b2e26784b48d571dfc3554671802a19c436550f5804e1092879c065063a05127ebc13d02091b46368825e8d2b01247eb422f80ba08ba05bc695016d43c64f5839913fd1cb638b867a8d1f02dc396868e846708cc05b506b854241aa875c0e501751c963c08724a1130aec05d471b816e422409b4693816e1a3c349877f0ede19ec38d90eb085943be03280baa1db13242fc50eb800e01ba874c30520ed439e0178090a1cb42bc36950e3864e0952336c0c9098619b2870c0d70bf1437e26980ba8d331a6405b50dd816e1a3c3bf867b00dd436e02c8157026d1cc685787308cdb115402c866ca1b31a3c05b506da0da08ba3b5c7830ed6180a869c05921a5435e85786dca1ab031c038c05900e1434e019806aa1a3055c063829d20ed433e02c803508c201b2848c3af055d41de02c90870e921b2c116800f000a41da843c0590d061aa48484233a10e08ca357c6a50d5d1c563b787148e431c1439046918d2202da046c059017e023403690cda15e1a2a865c4df0b02156a12dc08504b543261cb83b0a0f31e2437cc7830df10a3606b828d20f1431e3ba870a8ce31d2433850c58c461902818c7890e7f1e0c39f46f7a0621bda3bac7770ee91a5e34b80b68e6b1e0c39a50c382a20b9a860c2c905cd40e61d890390ded42fe82882e4a17b18b42c3865ca1770b2417250b9857e0f3a85bc2cb073a0d9285ac0d520cd1e163c3878520a942ce16483650dee1e1c3b886408ce7034c33950b180c60c640a250ab859242aa83dc25d0da302dc83d86d08d9f1dfc36746c78ede1b1a857c76f0cfd428e02e90a2a15b016c05b9089027542ae172902506c942a63c386f6a14f0b94845d0510c811a268458688a14b1b44845d08b055505c60228170a14700c403550a1a0a6190284fc7810d1119e633c87850cb94276362909b8f021b42843d0870d8d424e02e9092a107036404d46c3818609e415546738086026a334c6c30d9619a4339867b0e3e420a84cc693016d19b605b868f0d2619a4336867b0e36420e841806ea12f1dbc38d50958dc20aaa849c1e5045d1b6636c82aaa12301ac0018134a11f0234154908d8d12422e3c086daa10b421405b46a58ede1a92844c6a5210f1dbc34950858d2a3fdc09a46e18ce61b82841c007085d1a863bf86a0a0d301ac05b90690cf51ac63b286b0a10311ac2105073a0e61b0a83fc1b5026941f63bf86c28d5b1e0435647178efe1c5a83dc7810d2141e6026809a8d9303cc0a246a78d4e1d943645077826a01ac83ac6a120e71dfc33d469d8f021a72838c2bf07a941be33986caa0db1b2c05b86730d2d41ae0f2822ca0d31dfc34750678096026a7e8c6231fa11bd630e84090af6140a33bc6770de9409681286f6a0cb187432341f383e607d430b5063857e418633385f8a0bf01dc0be505d86ca18042ad505b893e168282cc1410669415e0c381a4a0ab188c32e5019a0321bda829c2e720a31dcc372c7830dc9412630f9048a09f135405d46758eea19d438583b0a09b0a9c1d8472d8cd21cb4266504b81c6076a824c2cd05f1411e3318639202d411608382e6a08718e430c8665068a191a322c6190cc61912820c63b207f18643318642a07b1804173503b9fe600aa81cc6790e0d40de26e855aa06b18bc32e5033839a0eca818c6790e0e0eca817c3b3061a40b638386ef8f0e1bba815c61906b6191a814c1cb07651b9e37383b30cea1c2a813c785204b1e1c3715023858e0b9a810c07d08f1407e30e82cf023e0be280ec5790cad1db63b686028e6f1ddc39b473d8e7a1e1c359501b8f0e1cf280cc7870ee1405e30c8642a02b19d4379830ca0271adc808c7770dcd403e16180baa01b15e424484b48b8b186c2e2500b8c5e0e64185500983da07ac1be500785de03dc091500587d21232801c0f3024540067fc8ddd08a237527ffc2ab0d861dfc36c4ffd870a0df27fdc3890cad3fe6231844b1bb105c603080db02e201fa7fbc7650d4d3fd61c182cf05ed3fce0f681ef0c2d149e293843b80ce10ea21cc06708713fc631b85909fdf019c3218637087d3fb606d816b03a93fae30586110a51192633286489fd316142d04fe781e604927f2c0b903b53f8e556838517d13f8630c8648841f0454107802a8a5b14b430685269fbf187c10e85ca9fbb3f6c2934fd587c63f527edc06708d60f8421d4fd980c211bc21d4fd780c2037c238807e9fab12942464225844a084c0154fd383e209a23acc7830eb13f46320865b0ee23f3e3c387849f9b040c0ca4fcb89d213ac0154fc98bfa0b927e3c2cb07220d8a7e2c1f1046d3f0e2c084df0ab13f0629c854d18613efe62e85371871) (ReplayFast.packedGroup 6 0x1dc28ebc4ef0a3a0fb430b51d5886e00aa8e7c063239d474e0ad8de0a3a340c42ad51cf80ce14b2187c0e301aa37e2184c3090bfa0c3a886c05102511cc639884cc807f00fc88651cd81d603c46f151cb8e120eca38dc05b0e35472602a802aa38f0adc1c491c5812e0a528e1c29b03c609b412e43a386e60e8a8cbc37304d14656808870a91eb1d443c648f385620f52472c3570c9122fe10a82f6915b047c1a782f8825b13b42b84127825a006409344a3894622fc8cb88f30cc622b246cc5a9119f102c2e248ada32e23cc321852f119d1fee1c790bc8947128c3fd857b23291fee45687fb11c922b6251840f1133140c43fc6110b891fee2f687fa903f139c37a47d78cca0d6432344a3a32e23cc33184a28a630fa421d44a38946041c44c88f50106021c04085310a8622fc2bb87d711b2463c3a386bb035114c6298919711e6186432b4531903e226432a887f0c1a140c29888be90ff465c80b88f2903f470c45f84a30a0222b43fdc7fb232e23cc30c91c50cae207c1c486fd0fae21fc35c9172a38b465c33188f2a387150c44c48ad913222b48e18415238922b645685ef0bd61fec4728427843245e220ec41d003a109a8e2c5ed11c9128e44c84a32387150c45f51c18c32198c32b51bf81b2027a8dec3e3083d1d0e0fe91788e57405c30585c68a63193c8cb88f3202e18dc29888ce894723d40418087010246ec46c91bd0af622b4265918f0e861cac25185eb07ea44d447251bd8a0a139429b88cea37715dc2738504a373139c28451b7872e0d9a8dac4150a1146ce31d8332a363103c8d7c4e50a0d46b61638399061946ae30885c70b8a01541f2841ea353139428251a7870e195a8d2c2cd05f5468e20a85c8a3431bec80890c0a33f18ec0a08332a33b09947fe519b8af212242b751998c76050429451978a8a22fc29c854d119e226427286f5232b22b42f588e5232716a48c8c40f0b89463e2c2855ca31b01f423d518b8c020da2838c66720e146263338656a30f16b42d5802aa30b139c2b751838c36195a40fc083010a0e141c5881ea3030e1432b517fa18e0eca8bec111035145ee85486b2a2f316a42e3486184ca0dda40fc861103e45de1648368a2eb0ac41e75173810602048b8c1cb034d45be26e855ea2db017438f909720de4264005822ea2d7035405d51698caa12d28b3c5790ae94596027809ca2c706fc0de8ec69eff3dfc0dd8ecaa2c310bc396806ea2bf038c05d439f853e0ebc1cf4697853e0ebc34b83d3073d4576021809ca2b7007c0ca515981f6064a8abc5691f99455632481daa2a70d1c0a6515183760c1409a50d981920a840f290d8a29f03d40c9514d8326065c081856ea12b425435450fd8b6243f28a5c0f30a3e051a8a4c3c303a9451e1f683eb0c2d4516390842c8da3021415183610da1450e84d825ea28341cc117513f89ca140a89ec2cd05ed419e06b9066a27700bc22d849d00da4334047513982d2048a89bc5f30cad44d62d485c48bef17dc32b5133817e00bc03551318af6195a897c3a905aa0df2896c4e50de944ae1ec842ca25303cc0a6512780c602ea892d08f0845448e2d485e8a2431a7c34550d1a15e1a7c35290d100d9447e1648362a23b15ec2824e4d9c9a17347284015826e3fdc00a511b88ca01c288cc0d90962027288bc3c10cad44560148420a227193c2fc51119ffe08ba34dc1370d421a6a887c025044d443627d8112a21703340e85109859e0b740915107826e1abc0c651058bd216a42d88226a2070f8421f50d984de00bc86c4fef9fe6089a35ec3e108751aae30186e28d1b03e437a4687899e17e2147c28f0135074614d8fee831703c40d6868b0d0e1a3435286ab0d7a04d40c581d1060244061af83ad074543fe857806aa1cf0364257809ea1cb0f8421150dba12a1a0a86cc25d21ca01aa868c1130a6204da859c0e303ad3fe614d8ff8a14b1c3c1d9508f87ce0f9430b506d8dde1b8a832c29b04da3fe60f18fefa14a09727dfc6631fc11dfe14e80c3007209e43bf478781c6135a3c0c781028d1e0e0ab90648f0318ec19843378d8e08b2197c32f0c1e0cda3bfc081211d1dde02e906c84670174119466d8c5242ca334c0870cd9017e02f8668841f046c107408d810202323b7c6191fdd1db67e08fbe8ed3019c8754767835e436a3b2c1af21a11d8e04090e68ec311947fc406f80b201ba035c05900d501b602c806c8317020c0c5422d80ba08b2048c08101210976042825c831b020c0c6418f8106063a218c05f086110be02f842e8903021c240442d80be10b221ac05f086910ce02f843284630174118413b80b604ea09bc05b026d04e602d8138826b016c09a447f810e11fa047c081011d097e042825e8907021c24146438c32190a3afc16d21e51d763bb876c8ea71ddc3ae46f38eee1bca35ac7830d691b063b786c08d3f1dbc34f47238efe4362388c77f0e451c3e388870e8dff1c4437f46ed8e221bb235dc7110d751d463a987508e8b1d4c3a247398ea61ce235cc7530d711d6e3b3875e8e571d9c39546038f0e180a3a4c7870eb51c1638287628e671c1439947138e921d8235ec7650d7919ae3c0866a8d7f1e04389466f8f021afa301c7690c05005633780148cd719ac00a507f86c206dc151839ea0d70174835506581e2016c83f501f8c6e4192803c383203d)) (q (ReplayFast.packedGroup 6 0x61c9178dd32456163c6eb4853a4ca22e40c38853070a195c1e58fe48967019c03084b109664a523e4c7cd24ca1f228adc06100ce018c6be8155020e366c0bb819b0f211a6e030806700c635f4075915b1b1206d434d929ca543019c03191bb116e14b42bf8345253f1534460529d806e067c089529b803e0dac0c952998b8a4a5e3088508a473173414e80cd22da10d4006801324714a566e68dd59baa11646ec5273a4e637442218ddca4e711349395293860a1d927c8c27901211cee39d86ed05d535fe6b78dbb08be3e426b7c453088a36e2181cd6f08a635bc0338065060611a47b543039ade019c03183030e9f11a47714303a52e35bc0338303060f11a47c243039ade056c14e8d6f01921d3c0de8d7f0afe473c83b8307060611a428887a906b60d4446890a110294a46064829d0e461c6c33d800300d535fe9308d6f80ce01849488d6f0e9e15fc8e784411afe05cc949806700c24a5293ac45108ba37326b7c06700c249d46b752978bea1d8294ac59b1b354a4e03084510b363682948cdbb08a23702943c067250e4a3e22984651f2d4a36033806108a640027dac45f08d23ed2944c45f1aa51d8603380610ec24a349448dd4a51b11442298ddca517007c00b838b0245424e1509092a513019c93c51d9a3b24312943c06700c24a166dd844b1b7d49be032926ea50719bc36d52819bb211146e8527f8c5249f684590228047008c00b861d0c36108a93dc6e5204549e623284691f7549de257809ca4eb11446b851218c061dc284bc71d212e3fdc84c8009026d1d3e1a2806700c615342a18537118223442968593237644841a2806300c215342a7874f0f6207040be835524d949ce2238dce8e9f15342a1854f0a6e1ec446088d1023e1c4c411863b108616843a79022a4e31844305852aa4df0184128526d8fb2072c441526b854a43a2934c6672431499e37282eaa4cb15ec8d45263805e41a2930c06708d2114c7cd4f9388923e4a92ec5f704a944860338061089649742328dba9ddf06848904e159c2a3bbc0cf8e269c2b06840cd8e14a36b13942bd91b4a4bf188c32c525d88ca112c265834500ce01842a685430a9e167c29b88af11a223043d88d9b0af605cc8d4525b872e415292cc3dd08fd495e37282e4a48702e40a781dd248544860479121022549567708dbaa4a31b9c860524d8692397a8b0c013000a4582923c03500da0fec35f867ca34f15e48d3524380c601849234ee1889e116c7c84edb8cf61c5c2164ebd86b63efa1a2d24f068936ae03380630b2a49342c94d7f9afe14ec2a788909aff1e8c29b87a88e27019c03184e50a55177631b8594868b0d149288dab1db60d6c6bf806300ce3b8422980b903ba3ab4063816300c6019c77080651d7a18fc0388ee50d06173438985dc9db70d5c9284daba4a20d5c1a285131afe056c6d5879d00ce02e40ee8f3b03961e426d5c35b24a135fe033806300c235fc2898dd6868b018c033852d24a236ac76d834510ea49543d4834b0752490c41c5255817201840a781cd03ba367a1a2c06300c235fc1ac83450f5220e40ac9243077e367a76dd25106ae018c033852d11a6494443a925524ae1ea41a583a910720e6476d52578172018c0a781cd03ba3ab292ac06300ce14b4928835b02b61ea26d5c06300ce14b4469806500c236ac75e815b0f520d641a58875075220e41cc8f66a4a3493c92852538a263af2928c06300ce14b40328f991da63d8c28988cd0b9a3e7a927c06700c616542c98637249b13b4295524b82b235e2923ce57248e35b40318061249305446bc524780c6395c0308d949caf491c0ab815d1cad491e73681531d4d491605c81d6a487018c0308d7f060a3722920c5f504a9397e0328063065e18e419a8e5f05aa0e9a91fc399206a48f61d8923b8e1e1e3a90ec1fd054e09423a7d0110e9d1e5690e8794873f06c41cf5239853a1dda02fc05f045d40be0da81b7205d48de1c28378a46b0f64222842ca46714e452452318086034c03f4727803a008c0148fcb0a0d1c5638a8726a45f12ac916c3e3091915a62b48198a457155c0c7413b836a03c409d522981aa026a913c3f10c2d48960dd813aa20f06d4078819b02a2441a911c41b00a2172290fd21f244224340868a3ea4430424088899ca43f24f44f1810b16951e563c887a702221e5290ed21d0f7604343e4521d82160424408521b92a617544a8473d8e7a069a90cc3810cad485e27292158c76185a909c43f08ed484631d8528a37b171c2e280552379156631d8524882716142ac44018802104c015520f86a201f40bd50f5803243d2906c3990765482e02780a2a283450403752099d8a3d5c1828f7aa40f01f412b52059eea39041378f7ca4070afc2fc4e5d9cda39740ce8deea4030b1c08482e6a3ff1dcc37290baa3fb198c8f951ed86b647ca709ce1323da39bc0cf8e24a02b40543c54e139c263bb28d3c61f234d47ee2c2855aa3f300bc03690cd0ec547de31482cb05ce41b418651f58c520b2c1c8902ea3e718dc323475d8eba1e2a479c38911e547c632a83d4a3df18dc72fc6650c8d384e72f81a11c2547b60cd819d1be147ae83a813484ff1b9413f82ea83f307dc0fc8616a3d3046c17f51e786e6064a8f2c62b0cb5478e07080baa3c307ac13451df808e01fa8eecd0d23b717b457651d98f0a) (ReplayFast.packedGroup 6 0xb5431c86168ceb19d4320532d87520dda26dc4db19e14cae02a8422a653072c95e532785aa06541be53258216250a897c195225e0dea991c5870cb11d263a48770a64318cc355531f858e18cc301531d858217e2826c38f20994c6e62785ed15494c660fe85c6a62f18dc81f5315821a240a989c2c101754c461008a84a5f7189497d530f809a028a986c20126170b1c172522787de489a984c38105aa0e841bc5307809a0272980c2c726014c161538290a57b0e6495e43b58d761c3c0e583851ffa0ddc0c0838f22e20ed404482a705294c0e14882950bf2085c7b4530183fa0b9297fcd7d05314bf60c0812ca5f7175432052f9a07a13f297bd055214b42943c7512f832a44ba97acbb70732337a979c1951ff94bc60449170a5df026414a52ed8f8245f442a52eba2fa45ec75d52e98cce0ae42fc52e7a1820b9c1638b7ca5370e2494d52e5830e28a296cc57b25b148ae9158a18a5c715342a88986a5c3045c01552dba5b6140a96fc58719d94b6e1f192db00554b7607a8122a5b703d428252d9882a140a44dc02311354b5e0118868a5ab061c8bb52d3871e1972968c4ef00554b3e15a8298a59b18bc1cc865aa597044482852c9872e431480c911ea0a3430482890c487e30fc41f185c4a50f4a1c3c546ab858e1aac81152c78c22182c29252c5a0464b0e813865aa583066c1d952bf81f6065295ec6e720454aee0e581aaa57318dc292428384aa0a0c12952b784960a6295acb1707322bda959c5850b0e3342958c111021a244a8aec54722b94abe29c854d19054ab626e8412a55700ac16e92a989e2185a39dc73b09f94a9e1c791d8a54b16148ec52a3876e431c32052a18c9a17e26e9cdd302f94a7e8bb902521754a761cb8c22a5370ac414c529587124622946c4192513088c2e452878eea431293cc055053149de15a8686a4c325cc21589789017008c405525d8432172a927c5430a8a28b2922c5430a8a328a91ac2190b8d48ae0e389768f8b008c3e2488f8046223a90bc1cb034947be03e8176a2c703d409551618a8615142978c94a2bb150c2978982a2b714e44cd5151856a17e28a4c2b3053144ee83c865aa243188c3148b02a233150c2a28b34a1ff15142a389408da306dc36843c981c20f22868c0e122913e4601c8f909f6b114c7da50a3837248aa7bfc61d242d11fe8b18f7e818b031489d408d805e0232142c4bd08fd030606b8284806f00dc06048f38cce23ca456c387115940061cc90349ed3036404e4763817e1d8a1acc35923dd3c1e02591189ddf3aec42f4edf8842140a75dc083010a45da727c35b1fc138de306901687930f240ed4e0ba2c208c26ebc6150669374e0a5912902fd36f606c80a0855b09b4156405fa2c2017a6ddc051025532be65785ef15a118c631886270c5a344a2b4c569200136265988c87022228a22b4c45324f1040e08185689b0f0784152822c9afb034c8ae4d79808a03cc0b381249adf139c2b84d6187c210e223fc3db092211fa6a9c3ab07520e041be4d418ad6164a192c063065a0c940f9861707e200aa697c1e9046d1afe13282908d5f17bc266418f8d5e063a142c2850137013c04d43f988ae127401d84bf07b214ec91a87190d7e151c1fc4d258a8a14e445b48b98b4a175489086408317019c031852f0a8a1ea43d8924f0a59008e011818b08a6018c03084511b01214e2bd85088fa715ac0ca4761835e033438d474f86020e8a34dc35f03251a2e0318067096714b4181d1bb0b25062e011928d0606055401185130316041c25984410172135c345854d06b62342345c06700c614b4932857f068a150c94f44b380ce018c3d4852d0afe0d142a687b0860f02e40ea418b8606062c0aa802300c601842298d7883174a1c03080231ade0c0c030806324c235e407580651b523484011818b091e12942568dbd09860f7425986a322a20c1c6db81b51b0e4a6c92e44b38e4a1202183d26100c20c0c0318d79004603ac28981368317110405c84d680470c0c031818b00460184083817b2489062e01184b300ce062c1838023060612cc34580eb02a6019c032927908d23dac851867b0d4245447d483bf20951a2e03380630e9d0a3e05c801724ed062e1e48fe4804712cc033802308d23cf2011c0230ec100c62bc84b68047008c0d784b30606018c033815d018e00c422080b909ae123c77184611dbe01ac257867d1c16427c060402389660c0c0ae80c70062110405c8067003e135c247828f0d36214c01187c90af212b40ca8e15031611843e9868b0182393a3e9c15d018e00c487f418b80ce018c7258edf1e0e0304075818b0d163e8435291508047110403380630c36008c6a08d531a5e03ac0d08eef07ee1f4a429c0b90882135c03384af09624a243e4c5f10cad1a6e05c844109ae12cc033830300ca1a6c71b84af1ed211847b5469b80c6019c0328ebb01d602e426b848f02ba031c01881a101824344345428f851e110405c84d7091e12cc181815d018e00c4033806b0cfa427c06084691c9d0a3e05c8017051e02e400b926f056a026a259c06700c20c0c6dd8537096503060d080c1011d163e31d83388967150c0308067020e007c95084b3032a3622259c06100ce018c6be8155020e4a8434d8d6101d6349405c8017036a04dc35186ad013a026c8ad87c90966214c45b88c90a16))) (q (q (ReplayFast.packedGroup 6 0xe44185549f84b20a42430c38510c152761c582cd1b0f0cfc17c467183c219c46c3549982a252629f8c38727e11b2e2bd86caa937198c34346bf870a1afa7c8c0c31f2151361c1944ca10b016c842502f835a40ba34bc1b10d2d425e02d9096a93306bc075549788b600d4036536584fa09fc9b25495856a085412b5493808a01fa45fc38b117d524626f81870ab5523e2e293410801523608890c0a9170e2c32b5489a0ae521e80990c0a2ff45fc32053b1a76250f2a42c07d290705040bd54818b0a40d2a3fc14324e151f60a1947b887614aaa3cd11926fa4e149dd9380a8ef0ccc11d8338a553508c9545475827a0cd2a39c23d066951c6306860f020951be20c9388813f034c04f546d8b56101c2e2546b8b96171c2d5841e9aef05740a88d76a8d3106c9c45467847e0ce2a32c6130c160ccaa31c23503f54fd631193f4a8c3137427e545f872e2512a2dc63b028214aaa21c5a9237a516aa1fc07704a94e06a2193808333139c2758198a70f16149c35401a87e31ca9cfc39915e513be27783f2a5870b5482c52498c764e7a318c6312801395e1cb92c3217535b672b8d95249235b2a2ec5fd0cb9516ea1d917894f70e641cb8a7aa8b30e5c1b25457a8464852a2ac57f025948562769214a8a701542e254518bde3312a27c5ef199d513616782f8a89703ec0a2544987c600aaa18c5452861511e2bf91d881d703ac09b54458a8a257a1f7c3ef0919510e2a694348dcf1b9c1725441871e46ca9fac63127e946b631791aca87f30ac1c88bdaa87b0e5c1d9543b8b5217a40f5942ca8730b3490a5437890a12d23c0c781065d4f9e2c28b8c89b74f9c26d8cdca0db4c2c83691aca86b2e642a28ba2a813135c2fc53a5a8124e92a19c39716e550c62a68beea85f03fc30b52a98c764aa2a16c2690bd150ae2a28ab2a8530b44169802aa8470b5ca1150e7809e439aa13cabd0a862b52a12cae70b022b82a11c2d9005550862a285511301507e32c865f0c56309c1cb8c6ea523017494853a597d20e745c953878b0e33c29bdd387274a4dea9ffc52102ed237e46f858111a52316462852f11a54ff69ff93fca83b18ec27882d90c2d3e1e7c38fb1075e3d0a5bdc65b16f61962a0dc6e526d5504e2bf9286a70b504c2a2938496f74b341cb858516f5506632f91e50b0a341a82cc63b20b1505e60890bb16a10cc630a833096f30e5c1cc8b78a7034e045de54158a8a2dda9bed37d1872150c629537d8a8a4df2a09ccab0a8633aa9ccc39706c53a3e1c8896a9b6f36dc747815d1e3d45768ae9398a82326cca07c5811359503631e8616a8172f841ce8b88a8130e641cb8b80a0f30e5c1b190790cbd501e2c28c64a80b1bcc3c5540381ee03e430b53ed8c464fb28ffd1ff21891b460f286d0a803189467e5287a50e497a9fed3fd18a54ffe9ff853327fe152c4b953ff989615044b853fd98ba14d44bd53fb926e154c59553f985c613f29fbc1450a554fd63158cfaa7e708d419a477f875e1dfa9f8c34d20e14fbe9e582f6a7db18b43178bc6a7d748ec32d50a58732429496651d18c5a162426f91d10cb14fa62f68a768ffb17b43fe53e789ba137c66b53e58bda2b929f1c57f0cf14f7e29c93dea7c315444ce53df8aa2269a9eec54527b714e466953d98bd62b129ebc5eb15991b2e20486caa7ab100c28453d3963244b458b53d1868242e29e7c4cf20c542e633390b8a79b14e42a28ace934b14e42a889a4a797082c10d802aa7930d54838538f8c764e3a9e3d30b17254f1680d9036a7374e6c37153c38c5a137c2c491d10cb94f06163810d05cd4efe2fd855aa77b0d6c32253bba0024ee6813930aa76f16142c389a4a6db16149b653b58696191a9d9d0332763465417353af80ce02ea9d6d147087d4eae2c98528a753012c09453a7848e171a9ccd399190614ec4c053a58a9e322a9d1c0ff02914e86277843707e54e7e2778616a73b06048fd539ba036156a9ccc5370a9e266a9cbc4010b894e561d48378a72718ac649539187ea172a9c7c34720b14e361a1919ea71707341db458f8282163a8fdc4dd23f54e2610f85caa70f151c9bd53858a9a32329c1c55113454e062a18ba2a6ff0b1c314830aa233446459a8543169d446688c854d16554df62a68c2ea6f7262c2a189a0a6ef008c3d152af80c2018c0be5161a2c24abc9bb5379a6de0dda9bbccd70a6e322a9bac6230c5218945ec5373a6e624cc29d8b2ca6e7153c29b8938a6e34dc45b1858116b54dc62c3858516a53eb69b783789e63154429c854d13053cbe7978fad0b3e3cc2797c59b0b323cba9b7c2db05ba00aa81ed03d0ab5411626c860120894db62c38c56a6d70b14172523da47a196a822d0450a114da60fe90a6a6cf0b1c32d92570f114d9638483b6a6c719cc23a536182120baa95cc4e525714d7e0e381a4a6bb10542e252df8b0a4b7a9adc39921794d6608481c525794d5e5e78c650732342a9aac58520014c9e16a932701ea0df29a9c61d0af649a29a8c07d08e94d3e16a8f7ea547072c951534d88c611742288fb2a697184c1bb53498aee139c28191bb268f0f8c9a2c05308414d0e0839022a68316b410685c6a67f139c2bb8502a67b31240458aaea677188c3128ccca67316b410885c6a66f012c25d5335820e46ea999c1cb24194cc62bb84e700aa0144284532f8c32) (ReplayFast.packedGroup 6 0x2b2c469854d1561234e72a8acb1592175456388d323622482469c8ed11a610dc72a8acb1592175456393410fda3aac560946925c13aae72a8545159523b648f8e550aa22b2a469ce5515962b242ea8ac72682234c3f688ed123e3aac56084e5081e51a429590030a0d3aae72a854b159523b603e8477080213c44764e6f80aa089a72acfbf11a629b41ad834906ae247c5408aa3058e2b341cc93b30212272a469c8d31596198c4698acb06a63f82469c7ed159217542ec8ac7156208747ef85c7081e184c560854b123e0d444694d6fa85200ac08a82f885fb0e0c17e49218a8a2b0247bc539158523b609f852a91bf08748bc48db823e141a469c21d26823f7c2e382fb07ce014c08a802a8ebb1d7432e48cd8c2a183c29448cb8aa2151449048c995aa151c49448c58af612ea45bc5c5285a1294a2148af8caa1412436c38710d9229e245856e914713c429548978702457c1e8489586764122436c33b227921a61c482b90cce0f42431c2cb22e20e4435990a906c9215e02a9448908f4e049c2937d2232210e317906c907318bc80a9034904f147428c81f89047016486e481581be203603080ba8fef130c1ee842c878b03ec3e943bb878a0eec32b47d982ba055c72a47cda94e1c223ddc5771add1d36064806e8ccb1a0403646478c5a405485e418b8f2a018c03087bb031605ec3a686470a761ec445583448c8f018c030817b11a21ea4323866524851d36031806102f623b20c5c18b0046019c03085391a4a224446f847683171f343dd806300c2062c2c3853b0a5e0d143d888c1113605dc8dd81c111b61fdc1c788950b421d3439f90cb03021f5c283850b0fb2185432a818706f2218a3fbc06700c242f43c687511fd2132423987d7881220320c5c7bb11a20d1446491bb116e151c1ad818a8f9b1f343eb835b11ed1f5e29c88d28f9b234c29d87b48f771eec3e688d300ce018c29c853b11ee1ed41a281730a22143c2cd8eaa8f9b1eec469879500c6018429c853b11ee1ed43eb8fe502f91eee00f8017025616543ca80650f7623241a287f7102a23443e68839104e208c44b8f62904f041c82a927b0f11208e3e694ab0aa20d543d447cd80ca018c41187cd071e0ce416a8857072e154443a83430f511f36011889100ce018482a85510f1a1ea43a88479068613243e6887503961682411c06700ca018c7cc8f63065e0e3c8ec85cd11991fde3dd88c90fee14e41a288230a761ec2411c595104618b41a28107104e210c81186e310673f3c32c482380ce018c4118ed2904f0d140b9834324da211a411c5131f311fde1a288228f7716543fb88270f75208e29c8822904f139c99f8539068a226c37a880d881e203445747bb868a1e5446887cd0c46139c40a85770ae20604083806500c6007c0c9882710ea072c90b92bd0f761acc41c82c51f9e4b4c19c48278c3a49a240dd023202606923fbc58709ce4cfc01188a70dea232a3ddc2e70f9a1bac35c92168f2b1eec3fb8639075218dc1a288c90b36018c0308fe5103605dc8dd88ab118a1e5429d94ab1cdd206e3fb8fe50f76018c030801f002e048c1ad817c8f771fdc41985390a8a15343dd887510e221a48e7912d0b2621b499f840f0bd621ea3ddc8330a72228c3fb8fe5106615442a68545003e005c31d91cf0b261eec091868b0f4d1eee8e7857f00c6018400f801702ee04ac99f88270f7620bc896840f1035209e44f912d104d1eee03280610732400491f878f054e1c3c12887bb03fa4eea419c7f724da208c3fb94b10fb23f94419884791a2019c03188470b2a3ab42898f3a906718ec42188f7257a20cc08888c0a96748eca1e54b191060d1431b88870b0e21d23ddd0290f7552be1a3832ea95721d41cc8838a94f1be44715053830e432a459c1112045228e01188910c1a019c0308d250dea228c23b80231122103c45948ed8a7215443d448e385920d9246fc4091197103c45188b38bd6232a413c40f116617ac47647f7904e1fdc471855111be1ea2471c539104d225e03183051da5209e3fb8897104620541a28587104d237e1aa94a69193237c2c38585119122ae3da85870f51225e4728896914f22442c3889e912f1fdc46894a706820d5442187b102661ec405c8063003e005c3ec812303ae071c0848e52912b019c03084c908f1211e47b858711a1204641c8587108d1fde40887f7106718dc44d912d239e22bc2c9933f081e20362f588e88fef204401187f7112e44b48e788ab0b264cfc20785eb11c51fde3068811101a20cc3fb883d8af6140a3fbc811101a008c3fb80b9107920ce01187f70c0a02e4419883d89ae22342f792e90fd120ce01184150af622542f692950fd11fde31d912d239e1a2c2c98107267e103c40d82c70fee229c82992fa8fef15dc30285eb0bde4a543fb481b906617ac41e480da39e164c99f880b225a103c40685eb1035204631b94ab1046151440854aba95652bc0318061003e005ca59812b296205eaa59c5450f4d52c62a283550f4d52be2a894aba39e164c31b88c1295e52ac2a387b0a95718dc31d88f1239e1814307806300c205dc0bd83bf078e0f2c3ec811129560de42b18656a95f007c00b812aa95b0d540be54ab908623dc43190c1073a1b8c7e791e4a953054c0a88da0a94f019403082bf04a952961648602a94715dc32b54a18596)) (q (ReplayFast.packedGroup 6 0x2a3c1c88a9e8a33146428e81f29d1f03440e8497d92ae3a3c4be53259a5e095a4abd32512ad54ae6ca815b1d4d50069258f1ea74b4e94a005415a74a54ac1cb8399282954ae2a2940aa1b7169486d4eb398aa15146394e538a8a2b5a702c15b02c2058c7294e019c0209cc1368e049c0338041378eb2aa53314c50e81111649549e2f58acaaa4b2a942a28aac9193232c4645523a562268aa90c5230c2d547e0ab8138aa3b0334832551b805207d42e38424aa33015421251f9817e47e2a8bc0530255545638d9097002210b2a2fc563032d4c96a2f8946a5634ac499289e8aa27184c2f18d52aa230ad40fe86beaa1f18640f99047046d54360808192a927037ca49550b921a17ac4825433873250caa84cbbf18220e4462a4bc998362f241c88c5eaa0f17bc55f45dd8cc6177480b53938c5a4e4aa82c5ed0bd62ac29dac63927690dae1b583a6aa0717b453f5501a37a10722b0c4a90ac248b29d8c1cb20ad3fa623585c491eb23d47f45153857e095a7fec64d096d39ee0bf915302ed399e207913e9cc3399c800470584e609bc73d45df805e177ca6587050d09387616493b09c2b0b547fe4da5833e38726aec19d0dcd356e70a8e609ab3356c6d28d5904da35726d2c26f04e63692a7fc64d0c8536b61c491749b470e041bd4d5b9ab6368c13c8daca9f7193c8a8428d899e1954327840b0976172c146868685bf00a401382dea9f3045c09f817aa52f15ec20a92972345459e01384f30326459aa76c02b03223eb2a75c02704ca0b748918ffd03221232944c41b251153a613283850d7e495e14b80d70139422e2d682112345349e1c58215052126061cb93eb2879243e1cb87cd28791d8e8668762921315fc8cd48fd8c9617e2468c75924ae17fc2e048b9877e0ea2118c1e10461211e314908b26151cb639687f689f717ac4cb44f991a213e42a3855129f113e6468861d0c3e186427c90ff126d13e64688847121213e408894f90c3a1534a74898089f3187430f861b243e1864483891111fa13ec27c890f0b4a189432088b90ee60b8c3ac85c09213187430f89091a4e152c51d8109168d266e23b8479133612be2579164a9cf06ec07554978196525a693c6190c3e349a98eca370bde274a693cb590c321874a734d258c5245fa468c8471a4e186430e80bb29d634944684d27a63a349aa41c0e30bf1491630f86190c3a446430d9427040235469228ce29a4f186430e810700ee458469393810ca6520c9be938507520e646a8548383a64f22693c3472905334e9228c86908f041c30d86530c3a187c66994ed1a4e53ec2a694ff29d601dc071817f02ee36249e48347025e186430e861f0b76211aa7fc64b0bf20b04a7554fb99a653b4693861d29f65082595c9811656042451154fb8c3618742a494fa9a4f186430e94ff08c611a422e937b29d6186c30e80771a46349c269841ca9ff186430e861f19162cd40888a2ca9fb17ac63f54fb8aa6176c4ce54eba9d602ea9f0c5450c3618744cf85d527c1267e2a8899ea9f3186430e861f169e26840848a42a9ef290c08689e6a9eb0514a79c025046d53c62f58ccaa9df17ac5d85485868e521298ec64b09aa4c72a76ccd329d353a4a75c6050c12018c033852aa9d3192c82793130bf1334e30c861d0c3e334c5ac94e799ae04445264cd38a8a186c30e8cd30baa3352a08c4d50bf1266e06c80d308f1242630e861f12722424088899aa76f4edca0854e59eca3b541828f8ea9c703d43e954e187223f1c1d894df84b24c12a6ed14f22cd536e1308ffca22b006c88a54d981b6075aa6bc10723514aa6954802aa507093c128807d06b90fbe27683ee8553032406680d11b390816064829b03c600cc13682a92506081286bd0d721a55356272945aa9471874a5147158b0a497a1fdc6550529027e1ed84810e2a0fea021c043013d534e27291a90a06014c89c54d189ca4662a64c0530a0538461ce82cb06c506860d094c91c213ffe13c80c31ffd44f607a80f90ae1383619e913c8343068470847818342066c70641679f1217347ac4047808e059c079823d049205143c082ef02450cc63068330a99f03cc0a35243853a173492154cd98e22f9c1ce8b90a99702fc03750399f8e0e4481c53bf8b0a3f3c80d93bf0cb139c62bd850a9ccf48ec9064e619cc237d272dce5b1bd13986738819d1cc1396e72d819d1ccd3846711819b1c2153260cf8eeaa497058c9254d7582c605646ba54c7804a048aa62c0f1026d530ea01812283f307e413454c18aaa0652a5fc26f05360aa286bd0d705513a7e0d88e9ea97b11ac6b0513981e644e2a5dc02f00d952d600c94b49aef0b2c1b247d98fb235dc6b554b9810a020c70754b78b8639baa5ac027084152c606e85f8a95700a401382df211d529e0a88deea5c33d741828f88a5a7243c0e68a1a944f28bc2c28a26a57b03ec0a34129808a04a293dcce10a8a3432936c3e9087d490e8b6842f0eef00340098776a36346c40e681cb121146c64b981c71429244e489897d038e287a489c1cd0396244a86ec38905620a4286dc5d50ba541b634a85f8a02b0d5485c50038912459a769c169029303cc0a44eab828205f272ac11f05fd248606490db00dd23b685d8a9491a7234c5618e550a722b2a469ce551596234c3058ac90baa17645638ab10b8a103c49048d39caa) (q (ReplayFast.packedGroup 6 0x145c07491d30e3510d68b687770869165e2ce85971bd202dc6f081b501060f746fa82b701d2007cabe80bb2ab203840728d571bca37e40ab84bf1bde421418083052ad237c22cec0b71bc2165c6f48665060a37c41808181004e006400f86af016e3784696818128e237b433283010b2e37a41828df10da237ecab981b5056e020c02d86c50d221ab407483ab0bca0d7c2ce46d1803e009c00c80252a260eac95585948d8b02dc6f085971bd219941828df1060206041ee8df5004e006400f84c31bee1794357c3ab26de354a332cded0b2e37a41ee8df5016e378400f8665097e43a405d830f1aae1d946f246659bda55cc35745978b2e02f48774597810602dc6f081b5056e06042cb83dd1bea03a40128237060219922cbc3dd1bea02dc01284c71bf608dc16c810509ea13c42cb46af87ba37d405b8de1010606d407482b70ccb144c85643dd816e37840748027087e10ec28686af1bf211bc6ab91d30cca02cc055813720ea0f72332c6af1bf2007c73d802708761abc6fc846f1aae02dc6f0801f2ae619940d78de5061e02ea357c027087602dc6f082b7003e44046ab91d30d8a02cc0d78de523c637b46ab80cb088201c434186850dc21ccc35782aa8d8b009c21f80b72202355c8e980cb087611042868de101d21a06abc81368ccb009c21d8441087e143405b8de1056e03a434081370e363fdc00086648d0302dc8e944cd86e637aa241c2b70d9237ac0428822819f033c6f043dd88d6474c6fe90cf1be508b63a680050459033e067957484671334119432baade37a212fd1d300e104ee11b843f0602143409d4189860a08b205bc01f017602f405b8df121ae37a402e80fb1bc6020c07f80fd056e009c69684831bee0cac84886170bc6544c6f583010286079483586c50d8e426c392909904be06241ee432b9a5a03ec07e80ff016e37c42418df7003e02ec05e8de3056e03a419583ab07520d7c1d6900f1bda0abc36d86ad21461b7c6fd44838bc21794340861687bb120c21f83dd1be91a6618c8dee8d030cac6a943618b3237e205bd57d01f6378c86b8de901fe03f40139091016e54846fb40b7804e02dc3408df52afa03ec6f18083056e06dc86b8de900ba03f407f90910d321ca41ee805d1a5a120c2aa83610c2e178c36843618a42165a05bd57d01f6378c04182b7036e435c6f4805d004e03f407f90910d321ca405b86b101d234b46fd95611bee155c85183611bd6178c30b848307ba37d4291843eaac3378ca90c05d0bca1b463688deaa12334b48488dfb098e13146fa8df7087e1784a9050919a5a1a046fa9091098637da848c5e10c2e1b7e29085948d03147c21f40b7aafa03ec6f181b721ae37a402e8083056e009c00f8681016e02ecab08dfb0dbe12fc25e8df51bee147c93646df856e55f400f80bb0dbe37e418790eb21223792ab0c4c1098e37d4ab0843aaafb007caadc0bd0175435eaa694f2856f009415b8237056e55bc6f6829f21ad16768518df6856f37a41508deb054a37c415b8373004e007c00c936f004a34b42f1859d1bf6165427892ab0a4204122cecde9053a37b400f91e31bca556c2ce8df8856f37a414e8ded054a37c400f80bb054237ac0128269056e0e9aaa5c0e90326473284bd097085944064069100819f20340ac8de48197032c067954aaaef021404395771bd544ae221912aaaf7144c6f05579a0ea01c2abbc5e51bed55d68e98d56aae70334064954b9bca20346ab50d7a28237c2063cd571be20ebc14f80c72a96379c86b826d2ae31b246f5556f847e37ba848d0911bd9382e22a85cd1c151206070912687b712f41ed8480aadb06bc0d88de1064e37c2a17c0fd285d41ce839806eaad734b425e84bf098237dc6fa8dfb0a3249b2ab4c3bd0751559e0a78157028a3782880c59f1bc9096e14d826d21ae440412d5565804a450411b5563a2821b22ab0c441017a37e418780df1bca1cbc6ab48278052209c21f555f9bde08ec6f340118022004c09b86a7045d1c7638e871f1fee41bc09b800f045d556603080dd017505ae0b595592abb05b46f7555b853a39ee8758dec82d705acaad8e7b1bf1556e0a084bf097a37d49368df6aab30504696817f06420c5473d8df9097e450a73dc141027a449c06f8e7aaaaf37bc18e8de8a393423c8e4402d80ca34b4869806b1bce00b40f480350056423c6f955559bde0c746f055538b9a37f2aa8c44b0066553e065806e901b036c406554d863a37ba8a1d3ad1be9450618b8dee874737ac1d18de2a1d312fc40ac8151bf11cbe0b18070899b00040059140878b37848e990e88777123c1dd8df1036e06ec6f183c51bc10eee05380b11a5a0eec1d385e506be13346f591430e5d552e11d8deeaa9311446fe55479bde05bcaa2c4531aad550e28f85991bf555068d088e2aa7f453c282553d858217e406f8256a6f74deca10c54d284154ee17b904900a20492a0cc65b0c465062a9cd537124e17bc4c953d78bda4f5aa9bc5ed0bd6247aa9ac4e50a5154ce2a38c0e9a4f0ad4693553198d6436e2a28c4e9cbb4bec3a490da8343068472e552d920e1514488529da53a31aaa66ca7b2a5a17b4a974c29a99a30a41c88bd8aa5f2f546368391184954b62f68aaf955e2e3c1ce8be4955f0e641cb8b7c952353341cc839716fd29ee53d8a7d15220e745574a7b94f6) (ReplayFast.packedGroup 6 0x6ec00880bd0546355c0988ded01ca03846fc8de508b6055c8f5806c8263032c0418de300120c040038de1037600441518d57016e04c41878de502ae04d435483d304b504c61538301000e378400880bd0546132407381310d4204d40a7816b0d061b8487c82ae82d70a8c2178d5682630a8c6ab867b085d032e18080071bc206ec00880bd0546355c02c8723213219ec35280cf019610bc6f940cf800e378400880bd0546355c02c80b71bf20c3c0728de51bda1e0c34b869b1bc5032e0038de103760a8c6ab8011017a02e405b8d2d1bde0c4c18f80cb1bce00cc2328822819707a48e440a9800e37846f881bb002202f41518d5724d6017e0678007800e0cac008800701ca37e402f843501521c5c008800701ca37e402f850d0546355c22784bf2aa610ca054c67b0022001c0708de501ca37e405e82a31aae004e232872e800f017c0038df50a3e37ec1b0805f000e37d428f8dfb0022038c09840079bda032c6f4829d00be1434003867b0e2e41f4aa49553045e004c21840078546355c00880bd016e001c0a2814f2a8e01c2003c2a31aae37b40658de900be143400880bd017202dc69683010c76001c6fd851b08a602a403780711bce00d41188ff3239237ca003c29d0546355c00884c702d606cc6f2830f08960e7c1168007228a1b320b5c011017a0eea065c0b7019655340a240cb829e37b400880bd0546355c6f7823b1bce032c869405f816e0534aab83151bea554c0d88ded053a0a8c6ab83151bea02dc0a6814702d6004405e954700bd06c605b814d03621a646f841b1862a37d405b814d028e05ac18083211bd2554c00880bd0546355c15280e11bca06c40728df9089e08ca190c0b72a9a053218ac0b7029a051c00882a31a5a0c841878314864302dc0a6814700220a8c69684831bda038418ac17f06420c549d644838546132405b814700220a9caae80e6886b550c6fa442f806a116caa7425f835e3792118c0b7029e051418a8dee802308c400880b304bd00468778de92aa6004414e82a31aae55cc229805e84bf449c00890ef1bd20a741518d572ae637f42e684550cd237dc2f28deb212641f433d825e878b158c0ca4011802237b21cfc44f2a9d00460088dfc855b559c6f24011865600442e68231a75e37d2008c0bb00c601946f08de9002221041828df12ad237ba008c0bb0546355c0338df508aa01946f4806300220c041188de7048a37ba118c231006641ca12dc25b03250a8e8808814801b12fc0d781590896144c151800d2a290a8e0ac844b035e144c84b40abaade119403280ab0175096e1af839e805b096cab683011bda55cc05b91411be20a8c6f7831d063e0c4c6f0802d2a9647aa151c25b2ada0c04ab980b706be0b541cf870107a642bc843802d065a378212dc1572aa902ae05580b71bda37bc065814f21e6474a065c23b1bce1a0c370867b0d9e02dc0658df10546378418e875f04b606c46f242a38cf61b3c0658df10476379c34186e10d4234b40dd825b06020c7c18981390a1a144c8a1425b817a0a8c11b86c92ad637ac18782ad1bc9032e11d8de7017a0c5c11b86c903be096c6f540abaabe02a601980bd00dd029e6f081bb07890046ab98ded019637e43b48df51bc2144c8e98de12ae637b40658df90ed237d422a80ab014e02a487580651bd21734008871d085d0a8e02c86c91a5e37ac6f38085054600cc83443dda3ce378a15bc067209d04c62cd8de4818f37946ab8157015602cc05a80c700ca04c46f48ded1bde0adc6f89569060241da15bc0ab016601940c7d26b1bd1031e87580c6826302dc03280671bd237d43b2929309860c046f88df70fa60eac8e68de306be063a063cde51aae37b405d81311bd20adc6f880c7060237941d78d57025e02cc69685950b260f742868de32a3e1aa41e9907f1bd6178c90a83131bdd031e6ab8157018d0f76696859507ba164a15bcde51aae04c46f480bb025e34b42ca8593056e0f766a08df7098637d428c823702ee46ec26a904726f50ade8e68de3031e0d7c8a083aa82631d949498def060237c41d483ab07820d7c09891cd1bc6063e05985950b2614342aa818f0ecd04c669685930ac6486205bc3dd1bea165c6f180b7098e130c6fd8d411bed02de05b8de1056e03a400f859d2aee02ec0988df9061e43ac06f8de51bda355c0ab8760826355f42ce86651bd20f746fa80b71bc20adc0988de5035e0eeeaa98434826355dcabe859d0cca37a41ee8df5016e378402d82b7003e20348f1844b1aae37b434983bb0e3e1c848378685045a04c403843bb87ba37d422584831bf620346ab80b71bc20adc02d859d2afa55dc34985971bc6009c3fb842d1bee004c1ec856b091a37cc25483ba8ccb02dc6f082b701d20094abe859d2aee08dc18090ad037655946f8459d87ba37d405b957a8907007caad83dd1bea03a405b8de1090606f428b82b72aee42b2241c59d1bd202dc6f081bd07ba37d4180956f1bda37bcab98243047619946ab8de70066120a332c2432a8916762ce8ded016e37840de83dd1bea145c15b80e92afa55dc38d90ad0cca053c1828de521a237c2332c59d1bda55f405b8de1037a0f746fa8517056e03a438d8157294e092c6ab459d816e37840de83dd1bea145c2ce8d57101a379491c8dfc8b3b55ccabb80b71bc20adc0de83dd1bea))))) (q (q (q (ReplayFast.packedGroup 6 0x18c631186309c03323c2c38c9e9bfb0e047d64dfba64a09526fcc0d522c937de23584d69beb014481d4df38246049c029933e9be306d4a624def88de37b60ba94929bd701440914dd7809e0f8c2558420878b03d41e24dd58c1a375a6e6cdcd08a649ca6e6cdcd08be37526e6cfb308ca37326f4d2551f2d374e8aa8dd29bcf0f848404de5823e46a26f1c3a51f1d378637a860d207d35ae2c38d2c9ad30dd4977936e8587199c16194108ed31da49744d538266354a6b3c4d51aaf11ec88184789aa70e7416586469a5b072c730499f823a1044283497d858a1daa4abd23b0cb922e61ff8502912b102c92e4841830e0e5c34848158712199c8ba47838222069202cc08100b202fc931477798aa044450f47698712457c8384761a3c617e23afc08520f519fe33f8e011c051d3e1a3833d024d1d3616f91468e6714ac07993f68e5f18dc9de47298452402a0fdc26703f50ba616482e88e473c4475c81571b511c861d28f1e8e3f061c6bb471da05a0c2a15ec1d3057908ce1c782328e370b2c3b5470189da466a370c73527f21daa36fc59b07651b6e542904715bd1b5e02f861120051b4641c87890f1e1b9437c870f218250f488394588d9b1e3c32e46c7869647ca362c39721791abe6558539192d00367ac8f611e223d747ab8eb9053e0032356d0fd0bd10af615e83d48d53184c16c82d7272d1a6e084810d14251a66273848929ba142234bc5d50c4a429a349d2110ab2050c8ea4691a0aa1a163c486838df21cfc82e467f8112380475882791d7d19a600d802502491996a58807e8b3b035405045979ad235ac1368d668ac70e441ce8c3a873f0e7c25f8eda899b08d482c44c581f24b42254c1d320bd120e13294eb25e510d6331901e88670e24a514431a29e1c0a217c04b1ed10f7606a804b01390f4e3269202877b13d427982248777187ca14861687472de45c543618bde17ac571432b998617bc57243218bd248bc14b431f805209a218dc5b100bd0c561328385052d0c4e2bd91c0862345e402a9134861f085c96742fd87424c2407d834106650adea479341230e10049c442afa6160ab681392cc8547105c4294281870e21b4028889484bf0b3419f811b05f5096e166833f233d08ce12c8362846333b42f68ad8845f0b3419f9058845b0e2c10a8e0c83e3009c00e8122836315440d841b38a8a267a007c00f1c7e38bc1368e3c836314ec2a38cd6831f161c677416b82d6268429789aa82d715148ad4135931e15144cb40cfa49654aa065c4e525b102de2bc80b6818f0a0436b82e4816f187ca4540b1881239c2055c40f10fe141a054c3512929029e305919080e3409c81a406f84ce100489a406d84ca17a2035c02b0b62099c02f406982424cc4001405f891217a2019c64d096a420c25c402d81ea0652009ce9d033a381a008c95712fa0e641ce8958801f003c7b682731e95003e13c826f1e91001e1c38894800300046f4956f001d00066f78001054a37c414e8ded2ad200046fe80071bc20a8c6ab80131bca055c00880bd005a379c869867b20fa1a841528df1016a02c4696830106360c4409c8e0b0a1a450a016c001053a09146f6401380220384007cded00020a7c6f8829b1bd60a74ab18de88003001c00880bd0546355c0168001061e003c6f480a71bde22e46f8400180020a8c02f801101ce004c6fb80331bea0adc2984013800e378415184c50025017e01680010166001c6f08011017a0a8c6ab80e501c237e46f2800f02ae37a46f7956924d637c2016c001060200b46f480b3000e378400880bd0546355c8e99076805b00441518d57001e37e418780e5005a3792019c0071bc2004415184bf098e37e41878013818e37ea001c2cf05f9000602f80071bc2000c12f80011bd20044187800f854602ac6ab4003801e00046f48013000e378400880bd0546355c02c9069000600cc8428de7060234ba009c0b7010a020c1ee8dea8003001c1518d5723a6004405e80131bda01a41d6867f002202f41518d5700d601bc000806c80d3003c0038de100d201b40da8de300de19ec83e83a906020e9c83584cc80df00440038de1035e379418780bd0546446c6ab406d802637b40038de1002202f41518d5700b21c8c84c9069252219ec36380050a1a01c41178441085610f46fa4069800e378400880bd0546355c0428083015a37ac6f1874f20ed004e00780071bc2004405e82a31aae03846f281af20ee37bc18083bd0026021404183a28027001c6f0801101c237940d780e51bf202f41518d5700b21c8c33d8012801f001c6f08011017a0a8c6ab8df10376003c6f680e11bca055c037818e801f004405e82a31aae01640038de11be206ec05490990d8e1a94391867b00da032c6f9806f1bd20c14935822d0312033c034800f073e48946fa850d220501be03682a31aae01bc0198d2f1bcd01be03680071bc237c40dd82a31aae016400880bd01521c8c33d80b720d2559c6f2806f061d032e1518d57006a004405e82a31aae02dc217806b061e0ab2054c0071be2004405e82a31aae02a40538de8815301b4042957080db37c40548de9019601b46f980b7010a37ac0f880871bee004405c88571bce002418080071bc206ec05e82a31aae474c098406f8546355c00880bd08ca01ba098c13520ea434a036c0cb0012000418080071bc2) (ReplayFast.packedGroup 6 0x163a774c3971d375174a2c4e5daa5243045924e078c4a39726c2c3911aed24161cb839113f922560e5943c8eff39dca548eae8ecb15145fe4013a09e0e2c80f80128e073bec7748ef71d361d946c240218c563ad2009c0210c7613b400981410a5619541c2877f0a621c0a3bfc63b0ca65434368d1470875004e00980210c9e4dec242c34923e50ab62a28cb4851b278c0e58b208517193c93b412da90e1e0a071cc110a8a30aa038c071140a04344804071822204244af40218026038c1c58385071200843bf8071025a0a2c7038b0917fa2414501428ba62e0a3488c82c705160ab41738111249d0ab61569384851750c4607412d97be4c5c146937c80e31dfc01083850712195400980e307160a2c3688485073a30f458c8a11025a04442bf8071218112163bf8389070a038c009802105161b441ce82cb09da1214816860b112a10ec9388feb0a4940b691a80209fd715fc09788388da33fac624428b8efe00841c286550026038c2aa850d07160e44145812d0afe1b447038feb851a4c5c9c246d187220b2c3689000825b04b40c0915921563fac98c428ba62e004c1c5828b16de3ffe2a28b5085171dfc01080e307163ffc4ee828b0afe34b27ffd31700260e2c14691188eff0e241c2838b01c6004c010877f17663ffc5c3477f8c9e190c146938080431dfc1c587010cf24224010477f87120e141c580e300261dfc6248e07996a28e45a28c0717660444163839105ce1b9438490288eff0e241c580e300260e1432a877f170e30f458c8a1117be0b1c088839d05ce1b8c7e790a9206a42dc2bf92fc8eff0e2c07183850026381c3bf8fff974e2be44f88b751caf04443c2477f81c619541c583850c5e0e643bf89dd16120b2c696857f025a060489d94588eff0e64286826b058e0ab498582e70b76395c2bf90010f161e3c379870f0efd395e00980e309da19541c2812d22b214a431b8fd11966044451b4e07975a28cc59f8cb1120b0444994477f858e0e648d6923f0766402c1738189a932033414e90948043193c86f85f880270e1400984ed0042537493240218912004e1c28655120a46ec083864f227e10441ff86430026038c1c583891c0e417c01080e307160e141c4865303123ffc3bf8c0714062f7c994902d16e91dfe0718fff07121dfc6218a330f0a33223bfd0c10dda1df497d86e31f9e008407183890ca616c4a2b877f0b763334311865b1cae0e745c34fff87160e141c48b4513ba2c645848ec58c463ad60e589809c0f46ec0838df3227a15fc0c48e071d6a3b1486086e31f9e496c2a8896e9d8b15444ae4eb58aa22662482c013070a19549a489049c0f154449a490589da10c47b694b50a111dfe1649051214218a45d94189968628dc6028c470f0a333a009c6550716497420380132672417a009c64f0caa0e14733925d082a106c1c5864301c60e2432991bb1be64a2c0ec8025227a03cc07a857f0b5241a4a0e851d074a0d744828237019e35f434a807f0432422405e8189001a05647628e071d9e004c3bf8eb4920b25bc4a589991a5a24120c4cf1b1d4e3c7c7888f0d1c460a740f08fff031141a61c586532512530a82fd1a909521c4e3ca8712894312840d5503b839a283a293c4ed025a4564293428b89da0e1432a864f025a45647f591790b8a0a2c7ee85f8a04f066ca1e4ff79fb649c2071c42701c51e160e58e1c81c7413c8138521071619e432a8389070a17ac3c2908901c61c0c2bf903f1f6640ec0a0921f20be3fdc688505fa43e21ec86086e31f9e54c492d905d8a8a339281dc64f0bf202ec26a903a955f2abca975027a04e413c276865501c61c0c3c2848b28f60e2c33c90890afe18dc31d903b87160e2432780bb0bca17e406c829303fa51e2813d04f0716407e81d86798f2a36aa071d04f0afe1e142f5848f09da0e2c1c283890c9e06048a791590326543400f908914b23ecc33c9027243e193ca0485f901c6037c0bb46798bd619e480f4a598c9e190a33cca5913c62c841cb921716ca1acc315867894b3417450c839710ba296437f862b0d994176164905b234242dc1b28b8f071e18ec19c950f2a61416e90b917b10b9413e2768655070a04b42b791590a5a0fa421d91cf207702ec26a94fa8f0b19542768503207615fc3c2503b8caa0e14276812d22b23f74a7d487b8aa224f242ec39711c51e162f5848f0caa0e2c1c283892376041c2189349203e21745038a1913c60e5c86093170dc61e1452d485d89da19542818385237610c4029810707160e2443d903b10ba4c5c5b3503ba62e31aa816c5b128ad21ee1c58385071221ec5878b21072e072c97b487b8712193c42e887b2112409e82785f890bb0f8c1c28653039634b470e8b7d10ba1784a2b501f8bd631b46128a5d16d2072c86086eb0d721d4482d81aa9fef308c63589b7253a2d9c16493b29f67302c2a28c228d4f35dc1b18df10d4e424a7cbc39d25893db60c985749ed30e7485e4635a7da18d45ed4f4ba70e342a254c117023a00aa17ec2d905f90a961aa84a883130a940c44f498c5a4c8a242c48522cd130e06194be8923130c92c43db89220f6a219c66708653b6e25f912a9d7f15ec9ea41ef83de52da05fc0bf29753ac601794ca8c6318fc3184e7b8aee461271fc081297112be06c84ae9c5f497ca0f4e0b8af250da701c61f2871)) (q (ReplayFast.packedGroup 6 0x1394579403f8a9a01c4348803f002614341c586550ca609ac34e902f15f6224c0f98e67225a2edc5a485512a152ede4f885eb13ed2d262728593233107ce27290c10dca1c244f781f320662bcc48141f38f8a0e3c27285512352140c0f989029127139486086e50e121bac35c86550ca640a444a93b1071e2d244498b9d0aa246a428181f313092d2632a8e67225a3414585c5eb19892bee038803f0d221a7486086eb0d72004c57d93b116152bee01f80710d3a004c2a2869115f6109c51f4b0b8a8a43043728709147a225466f4afba1821b9438486ed0efa1bac35c92fb148222549d88cde8d3b01c4348803f07121a7486085450dda1df45858afb189e4bec6284b0ba1821bb43be907c95f701c401f8691002644b486086ed0efa1bac35c86e320360e2457d8a1918c2310c0c390570352166c24d855c95f717ac97d8c4495eb2e3c2f58b8682271c4c0894af3a9aa1af42814a0580fa3aaa34ec013071201c434882c9007e0e2c32a865321821b8c854869d09ca399c96b8a0f1866061c2a8836512da46a408b811d230e140c83b856317091a762a28c4d21821bac35c86e32152406c2a28a13030e415c8bb869d0b3615724efcff729f51dd60a0834723651b0e7c8908d0d851a463ba83850d22151450294310c7e193c60689df13ff109c7d949df8c4a175495182a70bd61a1c5fe47758d220e141c4854517c11a461c283890caa1a443ba482789ca46a4a6a84a907c2140a3bac54d17ba44b47338bdf0bd62f92348c3850caa1a442a68a01225a399c50185eb140d1a4615a865523520e141c585510a9a277c08b871309ca140c02981cb00e200fc329869120521c2438586b50dca1dd40d5902305ce0bac04485fd03fa190414985bb104e2dcc8408bf4904f399c1ff92e70952534441394d493bf256c8968e670eab25742f589648d230e3c27286550a0646a41c2838b0ca607cc348869ba8662fea348c65523521394281811700a6004c89683ff095248b413186ac80e30e2c1c2865500e21514585854d160e44b47338b090bd62c3a038c0130716195403886910d361534597469ba25a399c59e85eb16b91a46009838b15e601c634d807100260e2c1c4803f0c9e1d540e58691100f151458d46918c9e0e241c5803f00e21a6c00987550b36072c40386550ca613948d485030d220e3c0f98af5073a2c9a0f9c11d09ca18eca6a907707c2184c0f984a88d230e241c580710d222c9a3aac18720ae1acc35d86b920361d54386854513be2c6c4ff8585164d27fe2ae85a10a9a124c9e949df912a0ecc1db839113fe15fc4ef49ff93fe534458149df854e43b42d0469b80e2004c1c58389007e0e142a8892f127624c40c392170d721c3444a8942822713948d4913f133e0ffc83b84a9284607d482c4071871619542a6854513b6277c8968e670d3500fe089838b00e218fc88c8afb071601c4089803f0aa224da57dc38b00e200fc31f90fe807f3bdc01f4af38a8a2d224ffcb51072e428c348403f82260e2c038803f13d7151457d469fa84600ac2d88f7e8d37278c2f589dc80e3041c32a91a9071201c401f81070c7e1a6c2a28b8912e252149be469d88fa096489140718d3e004c083803f00e219548d481cb07161a745db905e8d3b1a7c083869d0caa46a40888109084e193ca4292210bd649dc4c747cd872e4242370c54514891a7e083865523521a7401f85450aa227cca4289068d3b18fc32a81072352004c03885450a9a288c64281cb030e243c9c2466b8f9a0eca038c655070a0e2c01f8107235227aca18854516165214038403f8a8a19541c2803f020e19ac8d48a048cd719541c48385071600fc3358107002646a460481cb007e0e2c1c2869d0b0a41a234ec65507120e141c5803f0cd60c04579466b820e27fc582811123522f8201fc013071200fc18081070c7e0e1432a91a90cd615146268eb32816078a335c5451425078e2c2869082271954a6b403f87220b2c31481070a1a0e2c32a826b2352062437c8fc71aee426c16586290722062437c8d7701da3f1c372863f02be066ca96803f061a1bcc38583b1019a0a6c15586dd0d3e15144ef8113007a4c2a01fc19b02be070407680850dca041c02d812f2932441c0bb86a30d3a19bc03e803f22324c2c01e81e3040e19ac08985b909c21b820c4c391059618a4378870906160c341d981890761426e1d991f50e1605546f886f30d460c2c84d825d8542079412e50a38b0a2d2284bc6f90de61a9c185502f8c520e4416591f705ce1b8c37286ef21521c249bf8d7707660ec414e902f01e205640669095026d2ede0888bb72127061c4874e9b8e8e1d1437f878d1d35358e0ac8d62a1230ecc86390c4a10f4ac4a918a4502122d42842c1c51c0a3592095c027003a04aa840d18720ed41fe0a18104a0ef50747bf812320ee508a83ecc3525f630da83dc43b24e141de1f094d4825b061c088812ca0eb4ce49cb50738c863192837c18727364302348c1870d212bce8348e6113d72bcc4f5811116ed41a658a8a0d0222304282fcb0313fa04445df504f920a43c281ec209042e00aa482c905143e0e744f6502da05a01c4497502d8212042c585501f834a1adc3599011203640f27f5cfeb29ee042c0848b4e9fd72684488811112813bee58290b715e93bde08394849cbb404472e41f383e6) (ReplayFast.packedGroup 6 0x77405c80230e461ebc2a888f08047008c05c81dc8047008c03187fd00c2019415a8251042a0754389818a8047008c033806108ee103c03181dd0172075639187b10a8e230205cd03f06a61e52011c0630e460774011867911364ddc1a9924d113e202c4178663262e1cac44881fd1085018e031872300ce018405c84770a8a15443d5840f0f4d02e6391855126ed018e1838063051e077419e92fb0ee61694312871b0172008c17885eb111902e62a5888e80c717ac97d87730eb216942ea81d507ea17042f681fd00c6019c030879108f1018e39186790172018c030801f002e202c0eb879683ab19e439180b900c6018400f80170e36202c0ea87978f8a048c08490848e37019c030847685e30774011882f267e20f473884d90c2a0bc438d802d272a2132147c5d50b4a4bec3b9875907ea17042f585ed03fa008c0338061051e11e40ee833d0efa1c3c3b986f9004619e441787e907160ad4a7086bf10990a3e3c887e9051e0e2c96747918f22133c3f643078e46019c030937708f2133c183472383ba0d443914791856a49ba391c79500ce018c0c58dab0a590c1e2f587a483bb0c1c43888110f4e19e4033806303ba139438991cf24e2380c3da857f0f2e34b43c841dd83ba0c1c40887230f6121c60ee8545060e1ec4408cfe5255d1c8e29c87a8860f018c03080cf029e0c1a1a2c61505f1077672f8679017201940318061075247f41a2881110e222ac0ee81cd0e4650041828ea690e347f405c80611ba51e769708ed68cf3221c4748875262e220c8e786790a8a1544438879d023e1a2a474c587068a14e444148db84ce0df2456c4e71f9907e630b837503f11ff63fe88e8857b0d5415e434f823e0d3c456806100c605ea456c11f115a1854282857b0c9a0d3c1c38fe311b6413a82bc1f90bd1413e15f93c903a6502254dcc030bde2a6a81bc5ed1525409654985ef17d93fde2f585ed1529236e4cf8d6f07fe236a7f1c2d111593f5e20a857b2531226620790170c9a2262421c13310853ece331872a9f071874a0184ff1be93c0616c87749def16b40f485c69ddb16146814e9f88da1af270bc081010e385a74eccf71d3314bc6714e67830e4f0a72ec38506ed38ee31d852b24e218540d84e2f9f9614220d8d249255105ae0d8816a9c17144c2888f82986712a428348db9f96236a606c4f509e600aa582c4bf24851a060ad8680835b06b40da81af03763bb20d6cb05035a06dc7544b059d3e3a6257dc38515e7099414a405982a6016252cc191020b13d4082437186e25432482d04f120a28324ffc65507aa074c05d49df8b0a160464b48818b5e16c425447838c3a44c2382c70500011c762a38cea8db30e949b793948b070ff47054395810a0a6c84c43938a1a3cc429d898a856702140408e3a85173cc44d5854f1929040e081914f28be141204dc4b7013612d2115c22b198e17bc574422b8bda549a0f9c5ed0bd6234a089c1fd2175027e13185b128c5010696c8611234500fe16c8fd680270e1432a826b0a1a004c01f858303e629640208a0b14be0b2404f8a432352041c86086e30dca1bbc8548709022607340e78911169227ec31983911b0a0c34a5083b11be208ac84a4113820e3874531409f94b200fc020809f14b6086452c803f0082027c8bc8a5a813f296401f80410c9e17ac2a18a3724ee28b2020c01314b200fc020809f084e340a04fc03f00262964020809f193a193c071c5eb24ee330a04fc543013d0106020809f09ee00fc52c8385030e038c2a18bf881c7296401f8385051630142f589fe8083160c04f811109ee07cc0e5803f002629641c287830d6e1acc80887372036044c8fd80e300820ba2089d48d183d027e0f981cb007e004c52c8583070a027c66e8c0f030e138c08941398c56161432e4113870a004c01f8a5913420e240f98c0f02260d1c0cb81410602160c286826b0cd63bac74e83950726076c09c80bd05661a8436c8f0082271a445de409f83e600fc0098a590b06195438e8113013d125e2f58cc2813f072c04f8187179e46a41c8810724a1027e8d4810720b6027c5ed41138e3a07cc01f801314b2160c1c586550ca6044c44089df1362535c24b49df89c6153c64e48818ca619541c581130c7646a489f84110246500c0a189de82270d1c089471d870a296401f86550e3a25a4440854f17f12206733912d0eaf308c2f58c048e3b19548d4810700260e1452c803f03e6160c5a48b81265230aa089c11300e113f638e83b289c7042424b41f383e6004c1c4864f007e41ca0f9c42714b200fc1c484fd18a6139432a8503007e29641c48c6b18de13f462985eb188e44b461c85d70c9e0e140f9826b1fc6061c2c183f518de16941648881110a31cc31585851c5e4efc3c4878b0eae1be43b586830ea6170485b84e309c21744101867089fb193c32184fc8e83061c096948d0b364f1437144fd89ee00fc009838b071209ac7f18a1d030e13f481b8e5d0e8127660e581870d21224e0c38d848b0729642c1469d963e27640c38b048b0700fc1c5801307122c941c28b1313ce2d840c3858316c21a74341878928322dba34ec39716dd160e1c5803f00262d842c28b6e89fb501c6394497a90e4ec204fd023204a3612020c4dd206e45bc27e85430b06125c2df8041013d1a461c886f71b0907ce3218a1c80e3))) (q (q (ReplayFast.packedGroup 6 0x3d42ba50998c3a139c30b5097882211ec022850689ab135405d50958c9a12d2846c04b0531221e83b8886a0b3048482c50898af642142828503080612a2842c57b09d220bc25484170a15420608481c51cd941f62bc80310ade02546065077a992141283ac54b0a9224ca832c2c903fa42fa642c4e71d89255e272834700fa5354a7c899f1d5610dc0158883046a0952349c63b004a050c34983330afe0e3c4ab83b297db0d1c03e8bed04be32140158115241d416608c802aa06f0ffc2544fc185b251d27d6d0bb232a4322762c61d26623fba642c07d04be2fb409e802a98f31844440899f02f604f41c94bed846a082c129425f8436097a19fc89b0361083e1c582cd293a0cfc10782f6944703d40924839890e00ca408c2c726d11ea60fe82ae8f2f1a9c6558ca317462fe43d28a2d0f521e5c342c39d290216140c386848f531a9c6558ca317462fe43d28a2d191620e459a839d05961ea464e8cab073a322c2978c9509da22cc40886e31f9e242481a4839873a0b2c3d48c9d0cce0b845118667016e53f23cbcc9d08661e5a3d4c62f0b0a13743ae85a5194d1e963538bf91746328c6558c39145a072c69686910bd6161c2c2818118fe325464e86af89da400a0e7c39d290216143c48e61247e4eec37c81cf20ca3f1a353c6a70cce1abc41c87a90f4a32147628bed18f1288e2f68a232a0931e67d686670bda2adc2f58c789f5b0e740f14ec5873a3a8c0f1834f19322cc46bb91bb0dc64d0a642cbf50aa2256c1a78b070bda2a4c219838917e640dc63ac585058e52048ec8fad0f112fb62198d7723761b8c08385ed2a0a408c511d1a714d51e963538a291f960d543b487a48f5320e43578a230f52334c1ce86290a8a078c6428bed0f12196a5f6c6f9216e38442f5818104b21b5c63a48398d4e329441c938497bb17b455f48398c3a199c2f585ed19022afc2bd8ffa8d5f1a9c5cf855112920d543b495028d4f158c3538ec50c521abc5ee8839186a3f042a8896d0bd630b42bd92651bca041c7cb8b1690732fb4165862920ea154429c859b23b2197441c85d50f12425c3c54bed9452072c82c4bdd97ea2f745008d2d0a7216142f5857f17e22fcc5f685770a4e100c99f50758c52260282cc69120e64162357cbfb194a28bc61d86af039613942f58691190206040c39003193d3b165d28b7313de3b145c246a78ac650d49c2943126f645849be8cd3029e143435381cb1447151451146a7859618a41d9909123ea13f438485d50df21a9a82fc25921b935de1ce8fcf215235dc81a46478266191a6bbc57f20be35da839ce610d2215fc82fc1810f75416e1ce81870b7642aa82cd2e51931158e34d8b850d36158c5ee469b8d360e44a198ba4a09f1e0ca7e4c7988660e243c18c78a07b17b455d5037871e4052807c5ed12391cf639e855e9fcb09941da4fe3905e14127e5ca2d0aa2240a751d2e3194537ce89e8df2875f36d41d78da09aeb35d47e5815b1d453f2e6ba8d8e9f5b1b942dd82e49f07094c12780dd00fd3b5e29c8c929d431ff498a41d7a906075a72fc5391921028606b80a0802f005c7c14e2f802e38ba71dc0171c75303600b8c0c8363005c0d84c33802e30ca4ffc01713fd220600b8880904f005c413469f802e1a7a6fac0171be9380e00b903c8953005c2544dfd802e37f236cc0170db1374e00b90748ec3005c3b04d69802e35a23b4c0170ed136ae00b93128d5b005c356406f802e01ba354c0170d510ef600b83bc898b005c2624693802e1a4a1ddc017077535be00b91c890af005c42b48f1802e53b2474c017230d230600b9378917f005c6b742b7802e0ada44bc017112d22ae00b9448914f005ca2b489f802e50a244dc0172845224600b93ca911f005c9b7488d802e3eb2443c01725b5100600b84009107005c8f14875802e4222438c01722d5213600b915e9087005c807420f802e083a112c017044902ee00b80ba8057005c015482f802e3f2a408d4fd1945202e2f5897e8ffb044408589328fdb0b3c1a888be8fd3411c5cd47d78bde2ae23e2c1c5021249423dac4890ae51ec68a685728f5f17ac61647aba08e2e7a3d4d43117f11e9e2f68a6a8f4b17b44e447a399461e5e2f68abc8f2b40dc5fa4791871e0d921b7c0170b5212242f4826706de51bc606436f802e12242d485e904ce400c1b9872306de106420294ec80d7105c0354723802e437c8064373802e400c0c8848906e61ab405d84d3012a00c238dc265269601b2389c41b24461422346c0a32416012c284404d8146482c02685ca8d170d447e24679802e3034453802a80d7005c2109003032201aa2a0c6170727005c87e428b822a062e00b93ee828f0e4c14541318af212248cd857309ea064a033c11f23750196201883c80c30f74091868d024d008e0648130803f50bc0a340178046239401182bf002e008c032806106aa095200bc01f00ce018400b84770f62151c3eb88c0803f1c6c0c587130a8a15443d340178e360194030801f002e095444d86790a82048c345471b80460194030834d04a915062a085530a7a1ea22a0c7a30a82224233cc023111e0d542a59376885b15dc8dc43079b26056c75242f19ab2056c33f428f871e04e20eec4bf085907562aa848c8173021c0418ea080c70b1c3178399259a1e243c590a50dca1bcc861830c8047) (ReplayFast.packedGroup 6 0x224417d51c9a99a3e3a8dcc53d12e546ae31f8ca1234f17b446451a18436014c17f5195a0b2224417f418b86a2227c45f802503150a2e1a88383051651328c6c2cb06d1461e2a28551129946160bf80f302f945d64dc8951073225da8b6c29d124145ae41788b9024600ac1ff8e2e9173141445c84a8a1e317545484ee7964217545914eab8a8a2d2a6d2c2b5071636946934e5b9afa09426d2c6c9042a43c2614c3891d564372548ca911851356e1ae8dfa8f03356c2e68e5b0f023694773418f8b0a063a200c61305a20b4c20085c49df733a42a589bc8d3b1a7477d46f5899e44b42bd84090dea1b2a8b3c54519d12d362a28b4c94b30b7452c516580fa457e1aa915b857e37ea8aac41107fe227a8a6cc490722301a5dfc545177d451e2a29508a28b17e41eac84d07a9450e2bf8e60a2830d5490348419b7a210289ec38b1a4e085415a86c9053209441278351246144c606a8294a237446ca04509ba13646ea895c4511b89446e06c8294a22f48c4128510781b24c1a880c4e50af6019487fc4a9235143f6311865aa1f33aac14850f389aa17e2878d2ff04a143be6d5943ea1db500c09250eb812e12da07fc0ff066543a601588e9249142be12b831704a135be278909687cb18ec30d85a922f244d486f92352682361c42b8d6f07ca0b5482b4d87a682087c0154c7b859a047c6c346a98b5616b482c42b78772445a0d9ca6b0bde2ca20bcd0af02f206cc15b8019268220bc20786a9027a3f7c63d85068d5342bc0bc81b30d520adc013840f00324d0441791910c1643a489f85772755438e03e834704ad42be857863f21c605aa65ac5ef196943a62e59213049217142e592130c1651ca871c17903660adc86fc02700324d0430d85a9067d42be0bc81b300fa0d1c85782b50432095a86bcc3d0bde2a92857c1b302f21aa415b80190c364d042d481b111b232b69e685ef0a8a14e465643378a8a42ba002c2ab000a0cdc36e4a6f967217bc53750af8a7233620bcc17903664d0431f937b1e6251b4a34882f0056425e31d947c97ef072c969417983664d041a390af17ee51b4a3484a9005604f40bc5055aa0e32020bcc17902f601dc0ed5037939217bc5104bf7836618fc5fb91ab22c20504a2d8ad308760f842e24c7b81e6048c0288c7a9d574c1c14a4c7b8b96171c20d88e897ef31ec5fb8f3090ff105443f92d897ef06cc9a0946f17ee050c71dc02b11d232e620285c498f718fc0d98c7b22c251b420a8fd70b8a16b42544c7b836605045fbc61b15a617142028419268210ec71d4ad38b5641ea269c4d3017528ae2ec8b308faf1f5c63d49d195d617bc66440a3946617bc4e84043a416010c0518475003a10fa4dacad30bde32c24abcaa90bde310a493c90d1326022c4934841a416010c23d46f5a4da4d8c25d46938a8a3352193d1bb206e4cfa0d9c1b3064e1a4c2a889b88d2706cc19389b50bb2329451589570a7233e2193c84103664f7c420832717ee28ac4da81b309ca154497186f513261a4c49e822d0bde249a349c90d09ca1bd44c9863b05aa18941708693197217bc49382651cba0ed41c7878f20a932e6272857f0b0a14a44d7857729a51a4e48681cb09ca4d3c16a84d5212e1a4c1c94c79856a1afa5fbc84103664f7c51584e5064e21040d98eab0396154497186f512ca264c1cb81e3135e17bc8dd8927020e08b470e893c864f21040d9832717db15444bb499b8bde2aa2420c84114560b545fb8347136a17640d98539192201f48638cb90bde266c56d484198f2210451589b50bb206cc29c9233182a32440e5839717da078c5aa8ced266a3872420ca2b136a17640d9895729a22fd40388a290afe15dc4208c9898f328ac4da85d903660c9c61a895721a1266e15a8afb04ca31e44cd926d0bd1434629c8c589d5715444864a2b83664f740d98a2b194315448684a2b945626d42ec81b31d563282869c393036128ae4da85d903660c9c31f855119a628ac868c545133932862a28c8697ef18744ab94d129aa475c21d49b583662fdc2a889b50a7233d44ab854d19412fde0d9863f24f51b46936847483672fdc36885d50366154429c89a9225a17ac4ca4bf78da22fdc75585d50a72151466a90c7219f17ac65d50c7899e430e204918c9d570b541a3863b0282255ca4292c3233e08d426a9021231a10dc0298425098a0dcc9d54bf78da20c9c5158bf70baa14e467e4bf7864e1b4451585d517ee175429c8545182e33541cb8bed16ae0b245258c89839616ec3734bf78a72316a5f6c11f17da0ffc3934a2b80fa0d1c4ab94851d560e9c12d8f01109a545c8c646d18baa176c65486d10aa22622368c5d50bb628ac16a85390a8a324c644863b0c3a1b44a6a4a2b8bb617545fb85db0baa0c9c61b853919261514644807129a215dc2bf8a2b1082326a762c265071e39721e7c08905290f361c083a127a10c9e33382bf064e4fc442685f8864f0afc33383270bf101d6208807508e90c9e31f90af079a0c9c26a8f30864f0d043b482bf0cce0f3c2fc84e50c7602ec06f953d04aa3b1419385932a690f3e15f86670bf213549bd43cda15e0d0415f83cd21660f3a85fc54515a542be33382bf215e17e41a180bb054a037c87150af857e0d0c1e7884d079942b62ec8d0ea147135c3c380e507990f3e3339113079d426e27385771eda)) (q (ReplayFast.packedGroup 6 0x1a2e0238ebd0d16011c03e80a9051600a411b8dab04a91a2e02380a90d16401c3f6834508b6152411546459b6a0d1222dc9b50bd60fce2f68ac0868b54143eb42ff89160fca06ed257052102a606e8047015244f217cc5af28590bdea84940b072e0e645bb418b843647a206ec18b008e037417b820b04364934322860b28590bde17f82f702361854307861305f1037602380dd08b6082c10d88be81bb062c30f80dd0689116e17f82f7022a046c168802a868b16bc0148663285a48e432b418b8316011c1a2821b0416116a0c5c34501ba011c0c5807d0436082c30f88bf0b5e009ca1688ab09160fa423a857d0f91062e1a2821b0416011c0c5845ba49a2b14a16418b869a0d1410e821b041603741d28047299a2b14987821d083a0d343d2821b0416187ca1685310316122c2be8a9108b6091c2f291e7269a4722506ca0d180e022c54f4ac58b5e22fa548c4d70bee01dc6fd49258bda4f5c2f589cb152a2a043428ac4868b011c17b82d1068a01f4129434585ee184c3078615008e0bfc2e3834502360be41154345869a171c2a687a485f3187c926905681bb011c08f8e550416037210ac0772811037617c86130c1e185430f8f310689011e7df80dd008e3e9410d834d152103761a680471f4a085410e80dd234e3b42177c5ed124903767d28215069a0e9406e821d008e0764a668fcb05dd36de0f98ece85df50047f382ef1b6d3b460088ecf874a076493944ef8bda24a2023cfa50436082c06e834d1f7e3b44123915505f20464023905907fe4cfc5fb404781ba3e94105821b1f7e3b44123915505f2011c4179270808f3e9406e820b04363efc768824722aa0be408c919509ca44b410a834d074a091c3398fbf03b208741ff8437267e1ccc023860b09de17947678011124a47240f99273a3c63c7a8e4cf791f0209bc7244ecf874a07648e490f11e3e056476750f1955e43c49d251c9874a47228aac61505de0d14282847125413b468aa82f90c3e416441783ff23423b4423b5271a0b20ffc281864d1fc249c28aac2ef22aa0d12938c61f20b216bca06526b839625ea7d2c0dd05ee3e947e5c07b01753cc679890569f4b0b44129c23704a5110e2218fa49f4711342238fa295230b3ca26812501ea4e521c3c4491e450b060e5896c81bb0b0410a9495070e48c406e829885833efc160937a886b10ec6da42c1a4d6086c10e820b069a187c4178ee1004e16bc41c8fbf05820e1c12380df075217e43268a91059e51349ca8bf70c2e041c0c086790c4215fc93884350cb21e2435a8fcb1d4617b40d28aa1039a54da938c54f2a6e49be97189b69523009c2d7942d24e21e941f48a911f2b3e3c7c4cf89089a3e2a548ca91155e175c7ca42c1a4d6086c1058ee10582082c9378237294617cc12a42c19f7e0b040a34839880620e43c1526f869a009c1678bf69c0338046ca4435a7ae3292160d26b0416086c77085af069a0764937942d1e62082c2d7942d07d2121c1a6821d086a1e9493982c11bf549ce1d280cf0022135c22d5271915650b2937c02702893db6013857709163db25fbc195272925e65fb8978a4d70bdc307926b0c8a4dea935c2f705fe0b4409082371f05498e2f689b6a4bf13ec4db52518b0234128efc4870bd146861ff843708ed45164dd854719cd1c7638e89be9f6f17ac6674fb58bde332a7a5d2511a13370479581571da9063e0c78d090b0233f2768c3ed281939669c38f4b0b0233fa492c91711f6246449286851255376e9ba8640870f477c03f804505fd0d361a683871ba30afc6e7c66722890c167688f8b060a3d826dfc5571bb51dfe3bf815d02ae3962232c46508d211742318dce9b6b3ed493a8dbe88b736d48d0844908b63e9a6dacfa31b86113c7d04db19b4e36d41368db088cb119422f84571bb911966e884651f6d4966013842287ab199c1ea522ba95236028d0cdc50886371a798d1a107c63b826dccdb90f2d051e79881469dc3227c7704f319e6248aa1a2c3450a0d49562c89251a76e3e7a927c57b09714936243818aa497056c75c52438bde31fa91cc48b0af948be2f78abca443014c8764f9380a6108a700d2211e4d37a621e83f292ff17bc4bf49df93be38026dfcfb5250136e66f48db91f2636fa915c54f0a6e26aa912d28f25093b8682c82f89b733b842218db8a443116c7904fe785ee0be40288fe6a34723a444d8f7e8e931d2432050278aa2468a42ec85d204e430290dc117023a23a2907c5451771482e0fe9296a1174a5c20a908b044638ba6f2c57b1bc947f6272883c9bf337e40bf468b843a1a2a130c38504c212a28fbc38504c102a603e80a884c30b6c13091eb805a0df28d1c54512e11bbe2a2893687b318a432087710dde0b2c1c8830d02b234921cfc3d9073d3a868968da48cdf19bc10347fd8ffa3a844ed40439b7a010a354d1a30d524a5a8f1d1e3039648aa1f5c43907d6140a75fc17924350a2e167828a8d4f18fc35346358c4e18d270bc1e923d51c6e1c2871a997316ac65c4d698106385a338c4e91d7d017602e867086db0db46b451f3859a54ea1cfc44f073d1a662bc8698a3d7006ca8d4199833254fa8f3d1d3284d478e50c81cd12193e567ca8f9b08863e728eac3852659474e2a6942a9477151429c8a3aa39f026418751b98aa646e28a4c0972291473630a84eb09d2) (q (ReplayFast.packedGroup 6 0xbe432293510be2062a17cc43f24da0be20c5c657115e15f203bc003124e086c1058351289a4124327818b084a01dc298821524821f5a03bc07d00ee0952212d0f519a610920c5c351124e000c824864f047217e40c589270472000c1a89049124b193c8794669859a38348d2861f124a19a431d865513a217840d89221266d2de611a8f8294b318fc0b549d18caa193c25b916920ce012c3439124924b133ca498924924f000c706864f06a22de218fd3d713a1097e1c9831f005508be12f82cd0c3e08bc11a90d2924b17d412b48af8056122c35648398bda272a3d2c8af20911d5e0a183a723651bde2d285d087b336141698fc686a30cf400142ef8bd62a520f9c383024220e482c400391be011c1a9834d00060d440f993a50aa200420f9c04706a6000c17781f31a4e09641a68351124a1bdc3ab83d912aa153c29d85470f4a2f1c7508bbc87b318bc1ec8fc68eaf25a43ab854f0a76151c3d28c19225a303a37bcc2b137e2f6c0e686f71f8d24965c98c7317d218bc89d8e10908317ac62342ef83e6349c0238353069a000c1a882ef1b490f6637f86f90f1e1c2436f865c85df15442a685450f4a17949ba86cb204e54b44d18eb512bd0b4e12c81810dad07ce0238353069a000c1a882d304560bbca6683a5108224942f585ed03e62a8c48f8a9507b22a02492c1d923c638942a8892685df08ac177937b12134d2484d42ef924a365a169c003069a011c1a9835114b20bbc2bc848912121ec42bf85ed05a50bbe023835305de1bd452c834d06a236d252cc04706a20bbc37a91aa85df000c023835106a629641774be3839a2fda484cbe31ae213b448442ef869a000c1d2804706a20d4c17793a50a621e942f991db0bae4dec0a392651f52114c2258dcb1bda3eba177c003008e0d441a982ef14b3122484d937a85df0d34001804706a61e941a88d970aa60bba001ca59000517ce5e98d1118d6296c68180698b0a34b2001c8df059e0e0c023835106a60d3499682670bc617cc0018069028e35ec2a683449b2f3a8c2a9926e9af7139403289b5a0b24992034c04706a608ac1a6804706a60e0c167932d0bc617cc001835103b2179413386c90efe187c2bd8783226e17c46e184b505e6092410d8403075223c46cb85ed15da24a455e85d704a5000e1a68383059e4cb4133804706a6187c03480030436091441786170c7a46a432690f28be735ec02383530456011c2f980031af60d34124835107060b3c3bf89b5008e0d446504d7b808e0d4c1a68d7b0be6000c122821b07060b3c99685e504ce0d44343803307fa0ea44788db686c30d8466045f3808e0d4c6e2822b008e0d4c6e2834d05e635ec1c182cf265a179436483510c3e133c6e185f3203a36d26e2c04706a246aa6e1c2510bf219cc7fe49b583b207cc129953680d30d3403489b4954717ac2f68aa29b6f46ac6dad1a71b2f35c468185851a2135ee023835306a24dea6b8d1e317a634447308c6a9aa30e4c84c4bf792f6071c50e48c5899e10244624be3a3c62f4c6888c6b19ee161c73042d385a624a25bbc5eb13312966167834d088b09948ea4069869a011c1a88383059e1dfc0348003085a29641ff889080d3139c0348577059e0e0c0238353069a187c08c83930c2e18f489f844504ce4cb24dac2cf070604645fb477fa8964e521e2c3c527291a2e345816302b235ea345cd9702b63aa223ad2f5189911161ff90588887372c0ab8edc85db19fc0a98d5885a7274c5468aad15e2071473042d1a4d62442129c77f245635c2023c04716ee01f46d58dfa80ef17d45f18474808f3efc1a6804707060e2c4da84451aa253343d2807716ee0e9430f853104a6086c176868b09a6110a129c2fb0c260b44169831f005601cc1294445808e0bd48bc89b5008e0e2c562411b8bda479a03bc11b008e2ddc222807707060e2c6a8834d136a1e94a66841d074a36da222c04707060e2c08d8d51069a26d4222411b808e26d41a68b7707060e941c582f5023651ac20e87a51b6a01dca668db78a62135c2214db5808e0e2c4da834d070611161d2841d0f4a533422285318a6210ec5e4c02905f10856123821496ef011c3278bc91aa22ddc6da8dab0d0d36d6023864f1fc24dec4dac047179219544da4d51843a171c30982fa99a7215c17c4b77808e0e2c1c1834d16ed2f8e936843f00520fb4a164b77a99a2ddc6f14bc9808e193c17a8b79aa7a02ea03fd53d00fd2ddea668db68ccb012434a8664936b473428248bfa44e00aa222c445117d1a2e892868b083922fe7d084531b85111622f84451b891fb63f6839d07322f7a3f6cb75072e2e1a345c4230c160c7a279c5ef125111662f589b6870f36541c38f208887110c7d18fa108b23e9a221cfa908863eba1d1c5af063f0c7c8ef418b89ae1e1c03b817e81532f241d1839d16f22f8a023c34d008e02a43f689b50d160a2c27983e10c3e062c1678027006622fa562d1e70bda2b06669854d1aa12a466548cab0baa329245fd01d17ed13ce4da868b0152011c145834d117e009c1678bf70af213cc2ca856e917f011c45f8077017522fe1a68047031602a43f6828b0d1622fca268029098a26d401382cf17ee15e42b7852102fa48a48258030936b1a2c023818b249922fea268029098a0b3c30f9227211e14940199395078a195a3ebcdcd0689) (ReplayFast.packedGroup 6 0x17b43b285eb117e05e451190c511a61dcc3b8877d0dca1be47e7870f14060df41cd86550aee1d5442e8c41030e0ad4a4f91768eab1c54600439b82f243143be870f0ee61cfc37c86e50eaa0e6c42e90511882041c82991a9187d1d560bc839b266a41421cdc179218a1dcc35a862322f22f7c0e592a3054e0e6c344c53917fd0e6e00982910532098c0448827035604243aa437d94222c62048d0c50efa1c3c3b986e50d6a247c1be81c505d606ac84883b70406030c048839b0d111d9600185eb055a17ac45f8179144645e431190c50ee617b43728735139643143be870f0ee61be437288d3152a284442e87649423225458449cb85aa28444e54da790c2413435f4a11942231e422d85bf82220bac2df92f8942331e469349cb944628444e588610d7e0e3c1538674952b30f458c92cb17bd280e2f68aa3152a29b2469d0c50efa1c3c3b986e51422280c4ee90c9287a4b2485d80cd1ff122fe2f588bf0baa33342ed85d51446000c8bc863f175e369c5a082c70bda234c15a8c790f2e30a4114900b0de21b942dd930a9b4f17546224d778a7230fa45fc5eb000635dc45f82ac9aef17ac6d386290c821dc47e792cd14462844551854518f230f45ef87ed1aee078c6204da7944617b45c389f11502072c63c8b750f9a2eca6d2cb1915f227740e58d2507322d126cbc539167522fe5118d97124e22fa6cbcb451766312451c8c070c520b1c1c88d250cda066c8504a9590ba2a526bdc6b5038e042413fc27f0355288e6bd87690682288a6bdd1790aa215346bd95391b270afc8a04d7ba2f20d126b8c3550ed135be83a93fa9a4f17b42f58a6c952318fc54885db215928161a38a0483f716c40fd4d0989ce3db2669c0271add18d62868634913316bc8ef406589d20192053c0a7113130ce1cc91469853000c9414bf780063fba4ffc64d13fd2de63178f9694b30ae4614406180960182511d0dd0d920afc72d929a93a3154449549b58aee37cc8dd4927a9d20cbc17f8019003a10b44928613032a4672492c48d00d9237e2a88964917f17b4566489f94e617bc59f489193d2022c5a2411b8c7e046a3ecc0df28111f5e00e9212814302846de85f88f4b0d842f693d88ec7151422d47578c76050c27893aa8da3139461946a9846a07ea33cc5a9245a17a2334cc1116a2337c96a8a448ccb0d0440a46458a72153464b442589ca46a483b81f1212e048a20ec26711e110662a68a6a880b1534594437d923e04245364321870a0994190433d8ec644ca197d4e9009e0c5217dca390bde275212fc5eb0bda2a0212dca890bde2eb211cccff149a30643428bc6845f098c190422d8da245a210ed06b213a097210dcc0f0a5e3062105c551288907ce6598547132d062e0e58690824b3c3c75b81571b4d046652d81cb18d5011e521852f1499000e02390470005011e08c80030706383410d820b0c3e0b3c09281b1067a4124116804703e6062c511825a824b000c19e8047023208b41c18e0d041641240f98238824309948f541198006048431d8119067a08b4023818b043a04943344121823208e40234119800608b402386f5067a08bc08c8121023e097c1058b78845f000c19e91a50416086c1174033917e00ca10ec21d0d52187c7ef85a9080a106487682fb0c26227c20c85c880ef19941284047865e011c823832f008e08b403b436b891a50b21a9c07b01cd0cd65f281cb140d0cbe19a832e86a3098c06e4335867a3692197c35300ef01dc46f822a864b151c671407780ee08b400142ffa9d2012c18a42f98fb239ac6c981531d4901de46f807685171c1473c423982d64584267813d80fa355a03bc351124e082c09e8077289a07cc03b8351289a0e0c493821b0416000c166861f05f20c9203bc13d00ee249c10d820b00060b341a8861f066a06c42d789b5024b086c11c828b024908e6197823905fd0cd609e89270436082c0018351064a20bc12f81190f4904f60018351124e04f4197807727be17b42f58551123d0cbe10d820b059a187c31d81b1066a16bc0a18890864b01dc52c413d80ee249c10d820b000605e41668351069a187c11e813d105e0c941c1944d1dc204640ec85af1efe185c1968d0924aa15dc2ca8678864b249c105821b027a20bc001835100ee05e4166861f064a06c42d790590f490c967e9823d0436082c41787a5069a0764417861f02321ab445783250b223d2a09ec927000601dc10d820b059a0d4431f861f027a0e0ca26816b05f306c41c980f504b7178c1be413d924e000c10d820b059a187c09e81b104b619542f082f90a6218442ac947f032643da17cc9270472249412d428b859a0d343ab425b800604f403b8351069a0b343ab91f2827b249c105821b084a08f417c84770c8901de493821b0416000c1a8825b00ee000c0c5892704360d4431f813d07060a2c9268dab22c2133c34383fd212904f610d820b069a1f5c20e904904be04f47e0947106d60cba3ebc21b041608e417f841d822a097a17fd04909a6444a03bc0030316249c10d820b06a201dc12dc11f045f20bc3d2418b869a096c117802705160e9a03bc35100ee43bc05d407780ee249c17a821b041618fc11c823d03160bfc2f88d5722c10bfe08a83930516187c32b85f909aa10f420e857d181a0bfa0c5c927047a01dc08a82f50436082c30f84251fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec146839b0c821df438787730e7e1b943b885ed066a0df414784090d96411423e858f108e0b1c2dc86028b1f104c543428f851a19043be870f06fa1dc40f0828f24fe211c16381070b72163a1beca650cde270219ac4e704f901ae035872282370e6c1be811b051a0e6c320877d0e1e1dcc37281e10b6617b433483350d2219bc459933315491a464e389cf13820e6463a466fa66629a2334c4cf0af212242c1900d096e026c20683a901ae19a488988f104ce2302334d4cd288e1ec21cdc6230c520e6a2c7c603080b136488e437d8c821dcc37285ed15ae275453c88b3151d0a360f0828d09a64ba2146c28d0bb607842d9837d26a61bd4353437d86fa046a146c00305190df69e781e0851b0a3430e837d03c215ec94a428d86fa10140f0828d09c709948e380ba851b078424d828d177e18a414686410ee61b942718bbf11661b82271c6f90dca505c33481fd20bd126e2bc8489017610c626990ea880b0a347ff437d880a0df40f0857b051a0e6c2f689d1108e49fc0fe81071b2610668d4864486fb0a341be4405851a17b4729439b8bda2a3a1bec5ed14f10d86244806d0e3618441b943518b2a39ea146c00305190cd62a28a82851b0a3419a81e10cce0e243c182b9218a1dcc37c927706a2211c0fe90dd0d7e0964708943086a318fc9c0433583c2199c1c487830c7e49dc88c428d8bda078486287730dca188c9e7828d051e211c16390230b721dac08384d9223a474a147c54d14fd0a369e7841884fb504c8cd425f839642420fdc587148d078600185eb03f6078412f85d5175e02440fe930b0dca1c246228a3520520e64666425f812207f4423809103fa17b44f88b8715022ebc34b92fb058a0b243be8fe516e907ee2f581fb0baa176c63e855122ca26520fdc1e103f618a4408809083f707842f5809103fa2ebc3128545214e4bec5d3825f058a0b243b8843316ea3f3c5d58861051e2eca0f0c5eb03c217545a041e18bd636942f584050aa2459449a418380a2443c091410fa22a39ba081c47d0825024600180a322f2024459f8cc9020605e451191790122028c6218a330396188c86287cd25461dcc60182d506fa2b1c6bd827b04fa264c1a38e2d0b3a3c32081c0a322f202445118c4314662eb4664854519624ca469681070b0a46ec66040eb85b607ea051c00301d617bc0518103021e02448bc831f124e4f72087d179144602440bc82d521a243143be870f1b4e02448bc828c820745e404880a301d6288c0bc90d10206043c919818327ba078431386410ee61b9486081070e7e414c8dd8d04830702448bc8cf8821f02448bc818a820743143b88fcf0206062c0c181e0820729243628a0681d7000c07585ef014602448bc8103021e249c146c53915b5043e8bc8091246607840c581890a724f7c0a7810e83c314e460a418b8a722d520c4c5391785060e3b9877d0dca1be4387885c820745e404880a327b903ae51191790146024486840a380060e6c0c181e122f202442f780eb01460624493818b184a072c08194891a0a15441a889b88207041c08489b929a2040c41c418b924e004c0bc809122f2288c31190c50ee61df435a86e50df21c3c42e833525460a9c14c808922e206ac46f8181020e20e20c4c179063e072c86287cd21221dcc3bd8a9b071e1ad4372873f0ea20b540c4921705ce06ac0c086010936127c1bc84130b421954a2a836083130b5408487752a71028e0bc809122f2028c0098927031503ae0c4850d0122288c8bc828d124e2abc0758bd5184a1f1408740eb924e1434048917908624d6469693290b0a041c07591bb183910c6493809122f22df42a881e312a20d445e5428d863e2a249948d2d020e16148dd8360831302448bc84e50a1a27dc05182c70026249c2a88a07121a1534817818914ba28a437c9399133e096406e41e18122288c8bc828d0736060c2f78a73124e2c3c0f08179086107868bc8091124e2c3c511828d13c62bfc348818710f60d445ae4183a2f202441cd81830ec6138c755905d02f243143b9877d0dca1be4387885d03c2151460544e3a2f202442c741e185aa369a0c5ca0714ba0e5c31192c929be19d20c1c4e3029e0e6c286809122f217bc3b1858f1d56483c2a28c791816043e81780eb821e072c16386290722062c8fa84fd0dce060c07581e10cde1a8a2c7c545147d138e8bc8091194110c63e68b688737000c2c7839b144645e40488a1909c6249c3b281790eaa0d46493801309ca15dc8dd933f086241dc08b835111551d565c7875517c91d96511917901220e6c27189270b1e28643b294d529a2040c41c8117023a1a7c2a68437186920e6a6a84e5235e00fc1f0869f082210ea3b2cbe516422e3c314927d020e46ec3aacc610d0a31b22c7d179144602445f644e3944645e4048899a8737288c8bc90db0123000c048437d83960e1431190c521224a8c3b9838f054e1ad491b829903024bc2048c76506fa0e6c2f688bf05aa288c2f5817922f2249c18f8839154602440e59091071e23dca6a858f159210a41148e068737249c693437d86fa288c2f58765117e0e6c51c87550aee138a413d01925f5138e6248c07198a138c29c8999169232fa3aaca230bd61d946248c0703961d5466285392912535c65f47558bd6301c3b288bf02f24cec164933521410e6e2f58b4486fb) (ReplayFast.packedGroup 6 0x196482a42f794f60bdca0a8545289d27ae32a92b69337053c0e392d29327266c96f8cf882b705640ad8da0888f264c22384611b3527960f58003044d27668ce861300d9275e3c786c488330e142d48265251a2264447841893a3461c4aa43958ee23f3c38a40c381860e524e5ccc9175a0e64621499ba5be49424ccce0b1d96143c764415f9c0a26640aa815f1ae526667028d631ac9265601386a293273cd422a8d9892fb006492c491f8a0e142c306864d202d23de0e3903a91bf30e4516898b21022cd241cc3410ed220e245fc6551b9d131e40888be837f19348f840599f1e3df46e08f9b1f3e390476a8e93053e131c0df805891a7009400c8226917f411c0a348ab82f23f42449c38f10290a860f282a10ebd0f0e1c483c310f507ee2c281fa8e4f07c4393487ba26243e207fc0ff0c2d163e16c858e8157464490d80aa90730ca4408c667100f0afc87947b1992a2af429785ef191621fc63f436ba682186c2d487b106d51ed69a0946f1c750dae9a0917921be50ec42b913486534d0415f83cd0cce17e43bd83cd065251b49a0887f0b520daa194c87f06511dee2d488b68bc7178c2f2942c86530afc1e686670bf250243bd90a301be0ca412a403f843e0834a3684a9105e00fc6c347b185aa1dda3bdc4e70aee16a484c8d090e26226a3bbc5c50b8e01540d84765994a161464c476394ba2da40888ce48eab099443083b5071e1c7e3c790bc83c30e5c2c281e1030e3a6a382c18723a106ae80981aa8ddf339c0888a5e8dc32b5408889d28dbf000438282791d051b2e4e9810912510f3e0c38b6085d30f3c17481fd05320a440448259035645ec88f43cf8dc61bac85486b9223e06ac12c83ce86a7025c1a946a99252071c4e946a7a7ea197204fc2d7013d1a8e88e84210a0d1a7616a88608d2f06042bc87b48ceb16bc83d409f8412027a337c051044d19b62c49490899b0b5c266466985aa1aa22c7c4f120fd160e2a68ed688eb44b42bd8070883b23cc0e98a58845f16c41174405844e07ac882433d9b820cf4720439b890e0ff42d793a0872315149c1427d89da09f219ac82f0a810a362a886ee826b18fc2a8813484bf17b454b422d8ce608b20f0c18723f501a60018068839f061c8c7411b8af6421445c4069839e046c2ea828d03c216cc12f833507220e6c03484050a8a14e4674912d19f910162dd82ae80d32db44f2806916bd0e6e26785450aa22eec8618ebe8723133c2bc848906c2160c80684b7013610341d480d7111e444c20e932c866b0a3408d81cf04be17542ed81e1166632a45d08399066a31d464d433586c240f212fc5d503c217b4555838504ca31e420c889904bd078e29c8c56839f0a340f0811b0bb616cc35381cf066a078c31f90f107220b1c64443918baa2f9c638905b18c61224365854518a1078e0f1811a839f0cd408d81e30bb616cc353828d03c217541c88a6114a628240e78a1a8723175424486cb0a8a29020f1c1e1051a17542ed85b30d4e27e41c884890c7e43c45ec8b7f03c62f321c8c5d50d9615145dd433583c20a3408d85d513ca176c2d986a7066a175431f90f116da2d7c0f18b10866b175424486cb1699097e16e8e028237046c14681e10cde0e6c30e857b04be0cd49ba86410ee21df47e7870f06da0e3c1c890290cea0a9c35f81fd108e27d44fe813913f10e4608d866f07360784146825f066a18742bd836d071e3f441c88b9486db099444c838510c20dec89b836c87235444423433583c20a3408d866f04be0e6c2bd840508ea0cd40e5858f0c5249fc42382c71a4a190408385b907221dcc3b58c210df246a426f86688b1f072c5e88b830a72061c335858f29110cd60f0857b066a27f223acc67172a287c5f5927f030e041c29c866d235202a2202c623218a1dc47e78b7b218a1dc47e787730c4607842bd828d08ea1a5c93f8847058e041c2dc84050ed51a5e86287730e7e4f9c5c68b7123b2414c828858fa9ae02a223ac905142e52044f6425fa24219043b8877d1f9e1c3c23a82651132097c59389e903960ed41db888f054e026457d425f84ca22641c2870f0b1e1a8c12f81cb076a0e3c1db837b054e0db22c7c715163d11d689086410efa1c3c3b88fcf0ee61be42c7847516c62c544f48893160511d634b8895273e097a1cdc66f051a046c0f0869d04ca22649ba86410ee61dc43be8fcf0e1e1b7c1cd8bbf24fe211c3bb81fd062b0c546d38099111d0e6e14693750c821dc47e787730dca0e6c370825f0a8a1c5423a46e18ee23f3c2a28a3d26aa27ca1cdc71507351b7e146937504ca078436f8b63164e2d444f48b6d09ba0ed42d2897c8dbf099444c8385100e1a8c1da91cf111d1a8e4eb935513c11a76146866f0d3a1a8c5df862924fe190483487770efa0e4433686e10e1e4b02351c28d218a1df438786a30e3e1b7c8ec471f8a8a0bda351d0c50ee61b94146839b0a8a0bdc63a8b888d3b0a3433791210c821dcc37c858f0d3a2d8c58a89e913b22c0a34ec28d0cde448432087730df2163c3be870f0ee23f3c4f58c330dbe400234bc90513ae52044f04691891215e42f8837c8cdf078424d811a8cd302a460d871f149d163e34e8b2688330994996439b989a2e344598a1686fb12dc147c0970175046e0f0811b0af60a3c2f68a79151e0cd693f810701621062147c1e10236)) (q (ReplayFast.packedGroup 6 0x107e1a0823703ea08ec2e3800306ae0d544a0834107820ee41df86c9047e090c11d83d5000601a41d6829114ee104c87983bc88270e440ab8db087ab0d5c00183d516cd100676182051d990f561218401068201a43648355075a08fc11d800321ba199c1ea8391078e104c34387831add104e034889e8803000c1a0806916ca08fc11d85d90cce2cc434380a3167d0f56364800322f224f486e8a7302c636c21dec003077a01a48bc8a2b16c90ef600183bb96d62cd48bc85d716cd0e466d08f0f1e3a081478c432f82f201a2196c237005210fa194c5550b210c86408834106510c2e015889b27e50c163708a76806700ac847803285f700c42c942f784f60eda17ac61b21d10ab60d691ca846716a413285cb0642017c19742258c5e0c2ca02903484270b1c1cc93b283d352cc36241ad8e6a1b942df40c3835a030a0f2c109038e52220d6c1e5186206b46488c970cce28940f482bf22f217e49a081fd04262e6c98586e31f9e42a4112838107aa0d541ab89830aa23252112d39317e20e7485b86610302061c2bf8c8f0b521eec45b421383ca30c415f81ad1922199c2fc81e922f2087c8419341156a0f341a090470bc632540bc920483d306b42138c9083cb325c0f28bf103d20abc5cd82d5272606b46488213071e089464a8179144a19043b986e505d6041c0888c8304663f5c63b42338bde218455a422583d20abc3f442139156411c64a41e983fa06b48bc8c9083cb4e4c1cb82130cb506b66498c97035a2fc40f281e9192a411c5cd92cd04271e3c03c8a2483d30e5c2ea8fd083cb06b45f882c90b66325c9c98c931862079464a87970baa19048ff85ed0ee607f455a83410df20e2485c823321b907962f68ab5037b0d5c3b441ad8bda2ad415a8afb0bd60a3c63b413d8f5231e2082c38f0d3903fe1c08dd08187000c59640798e1e1bb437f885c80b72cdc85d8bfa80b31b9439f82e5217618045f9841317f500fe32090c50c4a32a200bc38504ca44ba006c3f1091a0fc400b861b0bc217142e38055001a07a411e8237114e49b401f8479083d00fe00b8dab0bc2171c00681e907e208dc11e823b0b8a015430d88a724da489444d802b01fe0cb491a85f90cc6103c9878147007e045c6a0813d00b1003600b8dab0bc2171c2e2805507e217e4331805b0186003427387bb00f2084c1dd822520b218f4290947080f3005c6d585f90c9a198c88985e10b8a003420783f10bca10ec02d80c30b8e01544609061246a1eec2bf840f09ce07f434680791b0e0094082865f0f121e3c372870f035a3f448dd810709520bac1ae8f89036506b637281ad278e2c920d6c71d0765041608281ad037a38d47228e43089a173465441bd8aa6283485582c91aba0bea0d6ce4923923ebc24f8acc820b31c450f8c73267a30ec2ec8e4880f3158c2a693a4801b030c1f880171b56179488985e10b8e171402a88c10bf2198c830923505ee005c6d585e10b8e444c83083f10bca17e432685c500b6015420f866303fa2304061800d00f248d430d8d8709ea15c403e90211aae147428f861728060b148f781c1035a3acc15686e7020906b66d58017222641842f083f10bca17e433180c30b8e171402a841f00b6003446080790c9a06b40fe861b1b0e13d42b8807d204215fc6ab851d0cbe185ca0d8788835b00342e285c700aa107c2fc86630c9a418491a861b1b0e13d42b8807d204215fc6ab851d0a3e197ca01878f02ee1c3c0e083b32a4a17bc58c41058bde29e203cc35d0ac20e4417a8f7b1ede3d647c581e504e23a3a006c5c70b8a015420f8441222623042fc86630c9a0ef41dd8401044a15c431e85210a3a02ec23c8105017a036c03c82f3035a15841c8800d24120bd43ce8305160a539209ec1790f61030e00b8dab0bc2171c2e2805507e2186c453805b0bf2198c07d803f027a107a02dc0171b5617842e385c50bf2198c30d856d0202183c02d9215018603ee0a3919102d5030e1f880171b56179488985e10b8e171402d80551182030a073ceb513cd030e8ac94ae80b7005c6d585f90c9a198c889805b07e2186c2f085c70b8a15b4080863d0bca01544608d410a4d016e00b8dab07e217e4331861b0bc2171c2e2856d020218f46a085e52226015446087c901f602ec05e80e92322110428685f90cc6418488980e710e221ec0ec80db029e0bdc0de805b1b923d9c72390d91eed016e02d80c2837b3b1c6d9847f0d01030e6af8e09037a1a0202dc05b0b323b6202dc05b037a04dc34086a51b8e36bc26080c281cf171c91a807b261e039a3e4cd870b8d1c760e5931c8c43182c309946728c9011e51d80468ac327448c3854717790bd61ce820b2a660bd21c8c3910e39154e4488a78855b0ab4667401789aa45e410685a9226a48b4a8084e7002e1eec2bb888685eb26fc1ce89688203185c7f9810110ad005e26a84d701be44d491685a909aa54048dd89f107c645e400b86210c1e041c2ee856b00aa07f42b0857f0c361e1c2ca88a70a421f242f885e523060dfc17a8013071a27dc17586e3295a3f3c48c86590aa62bc24fbc54d14ed24664958917122a2de448c47c9820e07f43e482f50bde27dc17586e31f9e19642a68cce93ef15345a149f1a26a0f8c2d484d52a0245e400b8621020e07f42b0857f0be2460c2ca82f5002606cc17586e31f9e) (ReplayFast.packedGroup 6 0x220c1dc8da906c63d846a4814f2496058474094cf01e6148428f851b211e37d41de8f5c88030d8c24f8f6087d30d8c2cf8f6087730d8c7b080db033b167c788403781a638cc06d8f11006e3a0405e808f077206742aa802d1df10ef67ab8f45077a43347c843b9817a00dc047849107710f561dd83631ec202f43988eb087970d8c7b083c18b323d8a1dfc0d701a609521decda92aa23d121ddc3631ec2118c7b243b99d023d7c0ce94e31df10e463e98ef886c7037c0728254865b34f432b430982f24762178c7fd165509b64cd8978834b13642ba84da825b137408886aa8117000c5b5812d034a09b4613823303fa08441118d1301160cb2096cd0d1a2617ac665808b834a04b46738a5f04da309c0458c6f04ca0d8468385851a5a2f5c16a83b5233a1d1c9ce412d84da309c0d28385025a15ec0458d130c3a31bc52f81cb04ca0d841b68d07071e16141d98d2d0e0e2f5c7e7932724ca0bc2096cccb025a069410c8308865b06941368c27011631bc13294eb055e22bc5eb82d509050c260d2826d124e309a17bc6b70d72404438682f705d50bc667d85890d4d09b6689826d05e10bb62c281870d0509b613690bb0dca0bb2136c08b18de0e5c136911f0df20bb6384830884db07f4196825904da2bb417082ed0caa4c14196c2e1011631bc1cb83b11f5a1c240fe86e50df2430488f8259065a332c2f58d0d0b960bb437785770cf10cb617082ed0af61bba184c08b18de225452f42ed811631bc1cb8b6b14be01e43c78785020e1bbc8d48cfb0d4e16248dd8d06811706941768c270612000c5b5808b17ae344c317838f05720e24132829103fa4d9a18ec2b907124ba405d80d915e50c2618481a50572199c1768897184d0c2697481a485f3064445742ed834a109c52f82ed1a0e022c5eb86851a250bb60d28d0d093653c20d2caed05da0be40d2887f199506ae0849201038e06aa17cd1db1a1a339c5768fb50b52233c2a18ca6825b17ac686408b825a332c04581a58bde2bb2045c3cd184e000c5b582c9025a022c1a1841d102a344c12c838f06c61bec37f90110f1e430485e86ef19f610cc5a4408b879a309c0018b6b059204b46658a5f1376042486086e30dd642a435c808b030e341c219914481171e44045412d8006297c1e68c2716d606941c482f91a0e199c3c18ce70dde1374096859b20dd0be624d81a590724772045c1a503520704045886915d90bc60018b6a85db17b468641f5a43e01a47f5418ba74a01a455741538c66054a0aec969137e26044bd41538c562f6a099c9fb02222ef2092c4dd02221cea073d2b5166d02762b5848c80af17ac49a400f8006003c1ad8125026608fca4d83490d924c5c121823b1ace039c04e80571c2e08da02bc12700ad027625787d70139015e909847700ae009c1f486ac824b003c1a486c902664c5c1ad8243000640fc30580e7024a11dc208815d23763f542f441259fb610fc0f8891e81cf0cb423c400f800604940a98b6716d62dbc315800f047e08ec0018b2501ce2c4c35f93e88267049411d80030776003c11d835b069208a400181330b8e16b411b41338cc6190c0c58b37162e2ccc57b893301860e6409983090cee1e3c8f2418b8cc6190c0c585d7127a14fc5aa418b8cc6190c49f853f16ad0496001812502a62da40c5834700d1062e00181250aa2250a0a9c23b22f10496001800f047e090c11d812522f205e40a9800322f23b9c0bc85d50bb22bfc5988399031607d447e8479046e14641d490a503823cba0fac4cf01210496001800f048608ec1148125068e0c5c18e81f50006188c32087790eb645e42a886f7127909ce2f6891483eb000c591893f03ea09cc8bc8b6484e7000c34e85ed14e907d60018b110f9a0e5c221415380d22d92092d1790c4619043b88fcf00d22c849668afe801f08ec1a0800f00d245e41ea400f86821b241ab8355047e08ec00181f514ee09cc00794f50cfd003e11d83570682003c1de8003048608fc1aa812503ea054c1e582f084e708ec121823f06821b241aa8357000625040fa8a77025e04940078153079609cc17683bd05e31a1c2ce42ed85da0a2e36f828a84e7000c4a0812f14ee1b2485a82f0840b006ca63415394ee250436483ad0772054c10281571ab2012c1e0420594ee1b241028f0b1e2e09cc1c88e20840b29dc36482051e1209e41c88e1e840b29dc137826d0722386a0a9c12f05f20efc0ab81531cca081473443bf825e0be42cb81511b2209b46c743b994ee0ee41df823700360f068419060877f2c04364867f2896368c4f38b131c260e745b743b994ee1b241c886e90cfd0e46025815da9e6048a007c00306ae07d453b812506822c041aa89410d920eb411f8243047636c400783c10722104c0ae83bf00962dbc1dc838122722c4c1ce8edc87831b2453b800f12820eb41e390b5077e054c1dc8b6e877f39fc744826d1d190ee658083bf078208147bc83b91d850f065808f8107723b321dfcb011e9a3adc1dcc39d28960dec58941f586821b2411f823b21f504961ab800306821b2411f823b077204941488a76824b0d541a08237004a42c41df83570006250436483ad047e090c11d81f5024a36c4209840083eb09ac1aa8341046e009485881f500360f041ab800316d61b2411f823b083e19fc2e383d50bae2cd49e791bf0bf1))) (q (q (ReplayFast.packedGroup 6 0x16a489a81fd04320fd453f85ef172e00cc9ae8b9d024a2e620dcd339037104f617d813d186a0be41868c8685f70be4560413d994a04f45cf831d05f60d646518179250d0d6609e87aa864705e486242fb85f62fd40198764827b04f417d8bf506461d9401983448647329409e8ab9247e09ec00193bb16610be651482fb17ea0c740198359173e0be461a832319490d661ac904719450d6617d8bf5194a05e486287711f9e0c74019871519310c7609e834485f304f417d8bf526a60d1209ec2fb17ea04f418e8c34827b0be45cf82fb027a2fd2191c7651a590b3e1678444827b3294001813d16610c6e258829885f3411c17d8bf505aa328c76282f885f70bec18d8ca514520c8c61a839700f21f143c7898706c60d645cf43638cc6329436386c501850d666528323186a28a403c878f25990c8e472831b85c20d7c6528ca30f2e05e48ff905103fa041c0488d890af646a472f425d8cce437412c911f071e0972186c52f0a8e030c1ac898685f7000c59842f982f23f4465242a1839645fa12ec3411b5906e62d4806d10ae1064a75418d86821da209bc2191f6503c696687890df236140dc8fc70f161bcc1cc81012942260418680cd04ba03c415086d30daa16342c586a50d6206340e28136858350ec1f8848c851b0674119428583fa0242139c57b2115089e980917884470e2415c911b25d1084679e8f3708923682051c48f014507e62f5895c83ef000c02b4167806e1844911405780ae07e40fb40578422088c0b3894100ae464c49e4167926a029c0b34211844e08444a042279bc2088e0fc93728423015c43f893c83f307e4499854d262e25020fcd3171282015c49e9193051907de49b852f1271059e2f5893c80af09cc4a180570baa24fa02bc16703ee015c49d41f780d205e44a18665071e4a9202bc49b00ad07b61e6806882cf24c40b38fd0811b3eac76e8dcb1c9202347d441dd9c52389c28b8dfe8377000c59a415da8a6171a099c133160103062888fbc813716ac2e44095937e18ac0ae406b80d611a42298fa880d744ac6e540338e4600cc20184e7082a1024035403386c2026c33386630c9e192c00180950376099c0ee8673009e48a40608c0d0b2a0dcc80188f10322458c1ba83e7006648549ff8d5a83bb15e424484d3096d06ee04d8489012a099c2f8907d017506de7c28f6b1dc63cf47d492931bb102562bc84890dae0c6c2f482f90c2202ec269856f012a0bea04dc4890136134c018409b89a60d842bc90e1013506d663981cb14c5067e1c083aa833b16a40368211044653ac245802a82cf0e3c1cc8397125a1a7449741658c4a1d242e840b387de02ca0a9c029003a089a095c397115504061cc923c81f3022c9d280f881fb18940a940f982ce3e3a06dd3a51e3d03160da8680817f15547ea40b5a74e17e2059d0050a4902761608902811f3af48ae401f803e02ea046c4530a261cb405f403b8aaa164a01bc127024603e428140359f8a064a00fc3631ec20f040db8035077e184c3078d4901b636a400f803b1eb6220c7ab88711c66036c6d483bf0c1e18541dd83631ec2352405f867b0d9e00dc24784951ebe0f8c04e8ef9011e02340cf8e8101ee014c0158df503ee3d148e18f54811f0efc135827904de3d147aa81ed00aa223c1344037877602fc33e909f005e0efc3078615017a35248fc8f91011e09ac13780371e8a3d5477c81ed00aa2fdc134819f111e101c167812b1d0100ee4418f5710e238cc06d8da9077e183c30a83bb06c63d8405e8d49093a00ec77c80b3018a47e40cf826b04f23a047a280f700a237d45fb83d70b66491a059c0db1b5200d41df86130c1e352400fc14f003e492a01dc8711c660d8c7b0849d11063d5c06d8da9077e0eec01b91f907b6492a01bc3bf0c26183c30a8d4904d609bc0b2403586c63d8428680b31eb600d41dc8da9292e19ec38b86a10e223b6c7ae851f1d7206ec6f88f591df2539c740802d0aaa15ac1428f5e806b00d406d8f11006e3d7428f81591d7100de0598f5b01a638cc01d83631ec212742868edb0e321c9484f8036806b14340598f5b06c63d846d480b51eba00d41cf40b58a3e492a059c50d06c63d8407e80b5016612fc25e8f5d1ebe147c75c8e9f1b52492c1df86130c1e18541dd80bd1a9236a40808f1110e2220c7198f57005e1a0449080f104d609bc77c816583f23d52080cda9020219ec35087671be203a41c841019b520eec86a40fd82020efc1dc8da901fa058c92581611e220c8c0b28e8081fb04041b18f611b5203f40ce41bb81fa06de1f48f1081fb14341df83bb10e238cc05f867b0d4203f475c8df106e23be207ec3bf064603f40a281d30751040628683bf0c26183c30a83bb06c63d846a48f59079638cc1f48f1101b6220c6d48f57053e0f540db81bb1df23ae428f8f5d07b602fc33d871703ba1fdc1eb8f5f013a040424783bc87b7053c0b0944b1d020b548a743d59b5200bc04083bb017a208a1e5c3631ec203540ce43bf87960efc71943cb877236a41e583631ec20f547ad83db029e492c0b083f91d02452c7ae43db87aa3d6c20083e91e22220c7ab83b91b520eec1b18f61017e47e433d826f0e223d542f283db1ebd0f5620083e91e22220c7ab83b91b520eec1b18f61082647e41378f550bca0f5425e8f5e882710041e583e91e22) (ReplayFast.packedGroup 6 0x3a624685e8817b025404bc013061d025601882d705b200ac16a8d090b26534401882d705b200ac00184e50e4e0f842ac403180623dfc2d785b1002646bc04a81430056013c1874095806213948d78f7f0c76187433a801908221502018c63b00063dfc2d885af00620ad400984e50c3a12a404a4031801e00c204ac1f11bea4234091403189ca4cfc0a185932421006600c81430c76228c2358031056a23f2018d0df0032187487a8607028618ec01284f1001e163c29482d90062465c02f85928063192c31d8339236608fc8794019801e02f40a184f1001e437c00c863b114611ac04b80310a5243d404a8bf7290a21d40ec80c586a602ea04ac019004a009c19f85a30afe5214823814303b2057c2c784f10c7636ac12893ab04520644062808b04820252062c17902ca4a1c77d409788da228a018c0c5001e001c2c7863b09e2050c29488a308d611b417e81970ad603a405d813b0062170c30d941c8063009487a8e6f012e00c2074c14305b20d048d940c5801e02f68dd8756801f08f40a1863b114611b401284f10a52110408a80f505b2003c00181270c3a1024280840f1cde51dc12b80bd233a0e9a05ec63b02860b64a3b80e90a1a0d04a0e90f70176179c05e83c31b2a3bac0628ea684af003c11e81150c76050c4518003024e103c0128e6f08d64ba408a863b05b2050c278800f0a5215fc823947704820e3c0bc91d91225003e001800f047a050c31d88a308da045409384090122095c823824084af0d040a182d9236604ee42190ae801f08f40a1863b114611b4235811501ea041c00181270812103c007834122a5003e0078dab215d003e30e941d0c76050c00c80251146110416c8027067246cc3109047012207640078b6718d634444db8e1d1aea0c1c611827b29d22ba2007c09109f61a2c6ba815b060e0a7c00782a90402080c15589210dba360c6b986a5027509065f182d0847b045400181270a0210920adc15b077d045666982d9271e437c0a18025003208f431d88a308da11ac01384a9022a39bca8c823b140a1d8434882f0847b0d1c0a1863b11463a7c8c280bb01c2095a103ccd305e9077e069847280ff33742a389b08073093c12b8039048653648384039846e0e241c08fd30c9e0f8c1208243000608f447283ad0036077c77b807f0ce6193c1ed8001051639f47458e851d2600e426186dd0d82081c2de85f908e23a421edc65503ea0f6c28543e98d9629da1f1c003040a08da1edc69522250f5e9f6863519fd0f560ca9008873f161c1cf43cb8a16011401b43c5a2ae41dc96e8504877f36040b18eae86eb0efc1ba43c18846013c14c43bf83e210ea1bac375024d0ef62b48d6108c909f613e94b48777000c5ab43b98a9a04f21cfc58114ad0e46273842d1bae15d21bac4e50e650d761ae88fb0396246a1aec1cd038e271a02ac05517ed0d3633191508337238c0cd90c085e305ec26293aa84fb0094844897c83f346ec4568995032903c6001805712d603c40668663202e18dc31c8961128a161c16381f912b200441d293bb247e39841128fb103fa0a9c2cf82290a6e14bc7f882511f5e02744af8471267d07e647280cc81e303340fc80f112c907e60fc82f1013907e6066827d1bc207e213ec95f04fa14bc4b042f18bae259a13ed317019903c6823800300ae25148bc81fd019a03c44b582af12b1082e001835c819b03344b482f112ca09f44b385d9013a464c105427d869a1dc47e782f112ca25a413e917912d6188c32d838f001a109ca1d434d92d643144b4427d85e225944b485a904fa233c04e85d912cd09f64b58969218a0e5413e896285e3000c4b5896905e243143b98057120206b44af81f9225a153404e42f18baa259a12ec5fd03a305e432040fba022089a066c9610a7225a201bc0370a15027604e813d0b5248d448e80cd01f64dec065897e819b027409e80cd01e3410c89a82bf06ae418c34a8dfa819b027409e898d0cc625b4001904700ae0dd44a4409da01e02744b6834d00ae2634066898b073e01a40f690c512b61dcc8ff86f903fa0972066c09d037a25b204ec003201e03341c8898b131a03c44ad880b131a0e141d6831300660bc40938985013a07642c285931ce903c602b839721761b8c7e791e5131103361c8898b075a26343d081fd0006015c10081ff123a31e4823895b00222524164862f130203c491e80cd03a241e21c8c39f072207dc4c690c50efa1c3c0fe85ed123a31e44ad87cd21925474964439f8baa26221c8c98d0c460eb400180570bda47fc423891d12b6252434e838f013a45fa1bac62f058e0abc966810103fa1e2c15385cb0de61ca403b4373820a0eca108c4470421047608e81171a12226c6a843718b6219a21b5c3470999085603e821486c718bc4c041f38caa0f1209ac13503e50c962a8832486b301ec6b3431d82124d7a186d4ff2351016616a819d090500fe092813d007e16a482382d500b23dfc06185390b5221fc63f9235245d016602c85a905aa186c8b092490f91016686f9160807f411c8bc883903fa0864a1d836b08fa030c1868179007e1dcc372805921761224812430d99562fe45168c39039607a217dccab0a8a323217cc54517dd049609e8ba513de04945b99179226a07f410c943b217629fc2f786e5172e1c24252889520c62e12092c9ef22f2)) (q (ReplayFast.packedGroup 6 0x554432828d0bde1ffa08fc7db01f222148b986b3215205544328033023d06861cc8083010e463c818948083171f842f7883482ff17bc437417d86963dca06bc82d072e20aa069c0bb0602020c0428e3f1dfa21c406980d706320c5c381417191de17ac45a414581060214854814510f223848db885a828b42a480d8083010e02148c7855f2316219a08ac6ff0e3d042e041808122fa06a4085805681f3239408a8087010603e447288dd028a230c8b787470d7602048be87da82ab3aec08a414591ca23e407c88e5028a1ecc1a7882511ba020c043918f0b0a1d1c3a286ff0f1a3aec43283cd108a18bc32c4145800603e447288dd104a23e40418087231e1d1c35d831d0fb503e647280f88277128c0408085028a04ec2f28e30828b128c0908081010a179471e413b8b9a17941594121810e02047268e3881f303e43ed411f8bd622c207cc0f9022b000c41240f981f21ffc2f785ed116223ac9e79135113a10542a188c281f303e421988c281f3020c040917d0d6642a475d8865006622c42f5828d11d503961d4871a81b3000c58d40b38bd630fa01cc2bf0cce053c01c85f9070242cc8384039829e192401c80b310224dec067c425028d02ce15f866703ae06fa01cc14f0c920afc33387690bf2456c45f86950ce644d401c83cb23c2049c0fa8e8b1d0a000413788c8809345cc3de402f80ae4304078402d807e2cd200bc0310092005c01680db0166412c0b881d902e64894067402d81b6012400b81070062076408f933f005e036200bc049020e00c400b820b023e00b499f80e501b317cc7db80d90b0a501c52a8bcf26522d8206cd4ef1082036473040e581b600c4017c069077100b600b80310092082c0ba80db0026187428080b30cae033c2f88568802f00b400b80db00924d141f393470166140401880130c3a00bc07280690cae01b42f883a5155e3e5200bc02d0092036c0188115005e005c072c11901b317ac05eca370396311a00bc4e50a06193499f811f022e00c430e8091017a085400b84a902fa35fc291874c805f04f40348a2d039630e2016c04901b600c4016802f019f04f42f580ce805f036c9a38f21005e135c06f8d9508c23caa017c0d91e4d00b60168e230092036c0188f25005e3c9c24a80cf01b303642258f2281b33c9c05984571e4102ce1f09344805f3c940168e230092036c0188013005e3c8c26b80e50752037c14c8f1f1b2a01446f38f210932272c034845f18fd00be792802d1c46012406d8031002609ac059802f01b23652059c3a91e3e02cc06cc0df09ad02ce214861d1b2a02cc2808f21070e1264067c13d00d231fa059c5f71e363cac14f84551241012606d91af060602cc06d91af296a1394018802d23760c0c0a28195222a01240b780cf07c2108443a80f8819f004c292860f272a0e943cb818b00d501268d791bb01b652d42728031005a0c0c0a28195222a004c024904b1fda120407c86a307c21494912860f272a1e5a024c0db235e52d48dd81950062004c27281a102fe012435183e10a4a183c9ca83ab120a3c7c2cd8f8c81671af42964035945a2e8c61c8d2d195500b66be80db0062004c06c810700960f7421783a902aa00b437480b3022a38043cb813d221201a41bc8377024203d4143803481674d1406783e1027500b606c8155085e35f406d8031005a4d146eb83e707c248940368796805b00c406c811f02aa0f746be817d075210bc06d801309ca187499f802d0b26077c29280b308761d341f6806c83bf183c29183791b71055601883a9085e35f406d8013041605a40aa933f005a164c466837908ca1e5a0aac031041605a406d93451bae0f9c1f0852d01b6164c036890881b335f406d80310026139406c820b237646bc13e9115095e013c1d48593005606541f085250c1e0de42b4879681b335f406d803101b237e48d740d99afa07640aa811501b21e5c09e944d00d2237a06cce0101b2135a0aac1d91afa52d488a84af009e00ac1f081451ada04ee912809c8243027461c8cab1746084c59a4115848201a48f140f98026007493c86d081ef0f3c58940db8026187406d91890c9a201c06dd31701ba00c410580f908220ffc20780db03b2478c07b888f088903de557872081b744b498b8115027603e406e8031041610441ff81d9048203dc2808e6d01b609040ec8013111e082c3bf8ea702aa13ea07bc0dd0062082c001811501f2004c20891a9024603dc09080db874a036a09dc11501f2000c00980dd0062082c20883ff0aee46ec4da81d9024609041e280f70db24e5406d4115806201a207cc003235e037408a8051024603cc0f8811d006244fc326864304160ad47fa925d02763c1c1fd86c90506082c0ec8fd90a5a07cc1d280f900d2478c5578f1e827744fc3269150823b13549744115856a004c89f912d235e193401880dd05220a643648d7d07ba093408a83d105fe0eaa08ac6430415037615a80dd235e44b499f80bd0026220436893a1086e44fc2f2829521f23c1c0ef40bd805202f206ec3ff09ca267c89680dd0aee02f4015813f0c9a164c7ee9150817b16c405e40dd87fe13944cf912d002643fc131820901b902f613180e8812f00ac44794da812b003c0914031812e00c431d809505aa04745a44097800600c416c8095024602540258096812b025405e804f235d) (q (ReplayFast.packedGroup 6 0x4ea0fac0071bb6013a09dd063084e45e489a8d2f0d7a439c251813b0241042e0278069009a001c09e883f0c52042c2ec84a2809b031c9e7804c81d3013c003832311dd013600380c7009e01340bc832303ea23bc074917883eb17b41a0876910010136063804f00d201340d1d1650aa21eb2085c641009d01361619179260e109c831820d226a16a40268df7285a34bc09d40e98106021c040861b05864c1c7288e411c3200342b382b6800f031c3b980e90346000c37c810b0c3a10cc2bb800724d20712003c6f9009e001c034410b8df21ad40fa82150216215475d88128217013c03486f90d6a020c04280f9100a1ef408585ed06ce0d0c44987de81f31be435a808301023aec07c421583da013a0fac0830102207445e81f3a2fa1f520d1c7730e7e000c0bf81fd0dca020c04381f3079a068c42d918f10cd07ce02781bf80d220fc985881c82ff1cfc37c804f037e06840e280690cce05fa0e2ceef1039068639f86f90106021c06b81c51d7606820bfc04f02fe1be41c480078bda001a0e2c73f0df2215475d80d6837f013c0f683810cce013c041808711ae45bc45e817f8f060242074c00302fe1dcc1e684270cce0e0439f86e50d6a0134019878301ae089c0d5404d8b52186c333921901060204042804d037e0fc40e280e90ace383a0e2c5e5037f01348bc85a9094634bc89a812120c63fa435e41ab810602043df917d106d05fe3b9873f0d6a020c043808102fe199c001880503560e24433918f10b6528c97641ab800620140d4d179034f1f8c39f86e50106021c0fe82e50bde1804428855f2876122442d417f80061dcc0bf81a3809e1dcc37c8ebb0d6a020c04080850f7a069c1b48367038e0b141c78057271a14e440b417f8df21b940418085000605fc75d918d100505fe001817f100906868b7885a81af020c04380d682ff089c415411f90a209cc42a40f9a2fa1f0206bc81322de2062003c5b3009e020c04281ed0fc63aec3ef8281067621b400389e5229e3bf2063c04f010602140638003101203e406b929f109600cc43c8889072a0c8a06bc1fd00062024027811f10fa08043f28c790946209c06b411f818e013c2a2804110e503e6063804f00d221f42d488cf0a9a21aa063c04f02fe1f94063854510e5031e027854d0a7221ac06d8876809f013c07c81a30f3e000c40480c7023e068435b90112402411c41641a1809e03e40d1879f0006202404080c70212020c0d4414580061f7a027c0c7009e06848b986b90e1a072c0a287e1241a20020d1cebd023d068608f8ebd0006031c08f81a100ae45cc82386b70f3240442f6930b0e861eb20d0c003018e047c0e281a10092411c35c88030e1a483441441a1818e071404180810212068c35b86b920221c34175827b271505f62f6813c818f031c3df8145a08e047a063c0030f7a05143e5804f0f72020c0438085018e09ec94f930b0f821b8c80d85ed22de17bc3ea87d106de1f1a063c04f0f72000c3de82c70102021406381fd040245e43ea4145842a047c33181450fa203e4170804f0f72528c1c680330bde1f1a0a2c0f90f86047c3ee81a1208e1efa06bc8091d76212a027c0d7023e03e40418087010a013c3e187dd0fa2463c2c281a10e8e1efc38786ff037e0b5413288610b260e3c0be90330f25013e07c80d7023e020c0438081000607cc4708889105245cc0e586b70d661ae439e90112036051438684d909ba137c2ae8385118e23542bf863700624ae42948849257e06ac811930b076e1edc08381fd054e46bc09f829907c2013c04b41f381ae000c041808701f207d48b986b32036463c40c86b90e1a051435b9011039607cc11088bb02224ca41b9883a8443035c08f8313114a249c2f581fd11ae4c2c02c883a83eb07cc06b80f90106021c040880910f2463c3a386bb0dfe45f418e81a91d7621cc3cf8107109609940aa886f0bd621f433c913482ab4224738802507aa08ba06bc11f0cc6035c0aa8867070a047ca5188c70a5e190c46a415581ae1f740aa91730d6642a475d80d703bf000c41441d78a76015a0aac0f9010602043e1800303bd035e07c80d70f8607cc08f86190106020433194a3203a21cc4378155109617ac43e917904424bac404415581ae03e408f861903e6198c80e886f051a17ac43e40d7823e020c04281d722e61acc7e790a9236e05540fa85eb01ae08f442f40d783e6047c041808503ae45cc35990a9236e055433194a30d6e1cdc8089179051a088406b8855226a1cbc40283f5205a4be211ec4a30c5608f416a92cd047f17ac41f41f58c3221443319181094618ac0fa8613047b21841c7865a83eb01b42b292cd265e20d20aac1f302a9075e0fa8361051a075a10ac0030f7907d63e081bf0dfe1e3c36287cf023e1be4384839720661e4c33191ed023d07ce327838b070a004c0f980d70f8206fc3e786ff13ad035e08f80f9010602148b986b31f9e42a48db8859217a4d6c29d80d7276a1e6a0f9c11f01f2020c3e18809109621dc75d86fd0dfe1ae43c7831d217a3da43cf93b501ad077e4048ebb0dfa1ae48be8873266a06a20ebc7d50bd61f1a0dfc0f9010602143e091b70f85055608f85792381047e07c88850fb6020c04391730d66406c08f88dd231e23e208fc7db01f222148b986b3215205544328033023e23ac45886b32152) (ReplayFast.packedGroup 6 0x8c43381df010a001c0208fc70df64044027903900121dcc31486f12942029400580af00924bec98691108093021400380411f8e1bec07d88ee8083000c401808501064a7c0fe91790355008e0118007009e00243c4925b0e12166ca1e40238012001c415870926661f02004c003008207f40118c79001201040fe86f9009e45e403481c4801301040fe804b0046002437c804f0646074431380491d76219a024c8130062205a020c009009e0104024804d00461b9402c8081010e200c41a8121047d021e372804d00b202040248023009e4c2c034881d0b520a34a3689248103204c98588368093012402c80230dca001c1d6804f083206fa02cc0090dca013c19181d11f9220a2024c009009e010602086f90dca001c0418048808301040e8404d8096008c35a80830102013402c8087033a02b42f581f3103902b6041808102fd021e02c86f9010e07142f5880f1d762142043c04b0432008a02cc0f90045013604380830e7e45bc27b80090dca013c06b88e126160c8c41d404b89ee008c07480f918f20682011c0230006013402585ef027501360fe9179004601342f581a280970024372804f0fbe4c2c172825d0fc101260248d851d76042a024c805261620aa020c6f90dca020c04285fd06d20b9440240238d6a0024001804f008217b4024917903fa1b9401184a30c4a4c2c0e8887f0315012600391730fa9010600391730f71008e02480068013002435a800700060122004c6f905c23aec00480230fc617b40d481c48047008c00482e100b21be405681fd009601040e2404b80b2002401186f91d76013c034803110b2012c204853d109d012e37c8ebb0af61cfc3728083010e1a64822804a815b123c37c8ebb009e0b8427b873f0dca1d64041808705d60b9498581070bfe1804415811f02f207142e083f50d32012e2af885a8047002437c8ebb05c221442f787e30bd6109c0e2400980b21cfc3728083010e0394004804b015a07f417582e5020e180421680230bde157c45240238106021c01140ad801203a2025c00901ca01640569179009617b42f587ee815b0fd402782e10dca07f40f7930b015a012c207818b269e02e43f5853d0fe502e635a80070bde45cc3e340ad809e1b9417285ff26161d642f685c102f21f82025c7f90bde22a2004c0e5009e0b8402c86e50102021400481fd2616012c20b8415081210144f281ab1bae05e471e404b80b21b9400481fd05d6041c33882e50c0215ec0728509085a13ac6c380ac801301642bd80e50dca002420b85cb208a012c24480ad8e7e020c04380ac809715ec3728417208a1cfc0418087249e012c21680ad828a17b4011c55f0fe9002602c80650dca01640b880e5034e00242bd80d304ce3f8a004c17101a6099c01582c7001202b40418087020e03d407982eb01d642d433990670bca3bc405c8d8b1e06055c01140eb84ce00ac07a85e51ad1034e16385ff02ca07d40698e3f01ea00ac8bc80eb035507d60418087010a3bfc2f480f50725034e25585cb035603ac01580f501a60dfa0d5c1f5009d059616385ff0af6013c94b8165035612ac71780eb03eb01a441f41ab810e02147a382e31d0d059604080851c560b8c00040eb809e05e4075822902ca128a0d3c0590ee23f3c37282e7020e4a5c0d3882f06e2001c0278069107e4b3447741a780b21b941738107223905c630a82c505ce041c33882a3111d039600380590efa1c3c372826502e2226418a83610af6001c0278265075a021c04281fd05d60b9408382c5233a21841c783b307620a9c57d88ad257e14242558f711d8203941a3815111561eda0b8c6e500b2013c09087711f9e02440fe82e5058a21841c790fd02e1051604180870abe235a090c23303fa0bac1728107058a09cc063c28d0905016635a8007018e016409d873f0d6a020c043808122de048407c8003028a035a090c0830d6a0204001817e81f30d8400180f90df2001c0418085024105168be87d0827701348bc813b0106020400186b5028a05fe407917d0f8d051604380830e7e45bc35a800722e61be43de87d11d7600cc0d3413b8d6a001c063d1730f950136063804d018e17b40a280830d6a020409d40c78e7e1be40038083010e021445e88a922de235c01988ef236e217a02cc5eb018e01640bf41a38bde1fe20bfc0830d6a02042f780030fbe04ee8be87b880b3123c07481fd00b103a6048804e80b3123c37286b500b2000c074930b035503a639f86f9000e021440e880301ae3f1c0ce880480b3123c07480030df2001c0418085103a0164090c805236e20a2074c0c70106123c37c86b501023aec8be87d500b21f02063c48f0df21b9445e917903fa17bc3f8800310264c2c75d883700b22152026c5ed0fe1001e02680c7000e013c041808501d201a40f6832310ce4a7c0ef40e98242001c063804f027623bc86284a30bb2068c09e404d8242013c074806911de031c09081fd009a000c0bf878901d2013c034871511ad03a6074813b809e001c191812111dd03a6027800701d1048602680c7009e418c2139179027605e489a8fd51fb6439c2518d2f024104ee0638427064207d2085c003100503a697d84a2809b013c003804d0646000c41480c7010602141e688671d764a7c37d81fd202245e43ee948d01d2231c100843310010136063810b009a))))) (q (q (q (ReplayFast.packedGroup 6 0x58c55e8165084e1e5a0b2c163157a055c6558a2d00062cd45fc8c9d0e82322c01887050185058e0be81630602000c2d9802c82c72fe40ab8c9d174632ac3428a2c82af06ec0ab8abd02c600cc921416382ae2af492181651746058c51681710dc6408c459930b020e482c645417197f205945d190a91956384416990b682cb058c2d982e1060200b20b1c7a302af109c09e849b29f9052e034813c828b0b6c46d413b8006227a092d32b0781047e30d8033071a407205cc8f50271023e53f89c926662afa004c5dd0012198c39582451fc1002633185f9202e182c2e28fdb1fc21cac11d824911ca4c5c75e90470006047c05c808f1da637ac07a81270f7621341d480090a9e04ea047c0b9023e198c80b860b0bf217147ed872b1fc208ec12488e5262e3af4823808f2376213409283a90296002409dd3b70a6e11448d88f3a811f047c98b808e826f0e7c0fd8a4e8173047c3318fe10e56092498b8ebd208e17e404e80b9024b21340a5815e8173047c33185f9202e182c2e28fdb026e439c3958fe10492239498b8ebd208e000c31f85b31da637ac07a81270f76277c05c411f8cc643ca042c163010904561d488c082171db4018937c81f305e49438585163e04ac58640eb815e1dcc3728545282d03a62a680e58a86337206cc12515ed035e2d494eb04ca448c6e991bc81a7035c67a842701a5035e06b80e91352039404580af0ee61b940018b5701b2305c86081091495036606980d701d226a4072808b015e1df438780d918b61a741c7903281d3035c072808b015e1dcc0018b57149606b466a90cf01ca022c863858281cb411c06bccfd178a035c06c8c5b0f1e1c3c9998a4a81af03649668c5a81a72b740728add01ae03a44d48add00062d5c06c8c5b208e034c5e240e995ba3af406bc0d7011503962f68cf481b3239404580e519ea03648c9858281cb022c07280d981b23352072c3bb0bda2b741c48069056233f407283cd182d039603480af0ee61be40bc85ed15ba16cc82891ff020e17ac0fe8cbb052215ec12c8299149645dc0c0818701620e4467740d98a8a022a069c2c701b20b94173930d278207f40838cf519aa4a5c06940d9839a1b94384920d19f9035e069887f0d25034e2f78cba819b3ec42cd8f32816f314462a80cd18a602dc552931b0b52034c2e280d70bb230bc20585ef1879035e62683952189034e06980b7263645e4a1d848921ad034e05b803321ad02de15a80cd18a6034c9be8427189e02dc03481fd21c5034e066902718a5033675e903f12e218dc29d8c4a816f03345c4806918a6315433185ed0bd62a9461e8a1301a62c6c16780b717c21a1462640d398a216940668b8900d2314c62a85eb187a18cc98586e31f9e4c7c26c85dd233619642c28c4c819b03348238c52819b16cc98d80af0bd61dcc3b88c3d0dca3f3c0668be121760362066cc510d3a00cc62a838f0272313205cc1d90186027447b8d9f1e86177c0ee40b58b8e091c3ec80b4815f05e405781d10c4a189c8628cfc815f153405c80af03a218940bc90c50aa226f40558ca8817302bc018817903a218948628aef0bda343a057c17903a218948629166815b097c60540a7909a4ba200ac21915aa083430d80a7002a418c89a877b24d217bc2568cb2802b290c053801519d5029e10c8ad50bde23646594015811618ac62981cb0006087c10681fd169e0abc4c08bbd181e0b541039160800f001c00a405d800e0172052c0070d1d016e535805b23fe2a4a043caa1157e272444a8a92810b058473b40839a22296c3428c228103045488f406b838e072c4ba405995a217b466d404f8c821dcc37290bb0a8a3022026c04f1a16013464f8059014e34146f08b0a80b3013c6858cdf00b226cc397852f19e501660278d0b19be14d498b8cf2809f013c57380590bda341202cc04f15ce013464f913508165142027c04f0a8a337a027c04d193e036c29c8cf2809b01342a68d0b0e5e14dc679404d8a9e26ca025c4f91a6d0106020899708b216a40258041809a010443f89b6808301044bd8667009a18742bd8ffb09dd0136020897b279e4dea020c041132e11642d480410097265c2f79235125101064df804101e2012c4d8800300ae0eb448881870482243a020c04d134215ec30e804b13620eb4020892910fe498a020c36d011626fc1c78041247604e2026c911009626c40018057075a1374088804d136e17b40d689290e12022c2d2932112aa1a741c78040809b13dc2d488cf26f5012e4df804b019a00cc4cb84f30096033402680330519013602580cd0066497a025c04b12520134931800300ae244403c878f075a51a4120934128da1b1470e890f20e600ac4d581070302163c4aa404d8006015c1d6804c8097000c02b83ad009601367f582411c39012e0018057122201e43c783ad04821b1483989ab00622552024c86104ca0e3c1da86cc808325ec12083b280170bcc093850100a2048c07a81f10016103c0a3400b881e105430e8cd304160adc10c8dfd001a50ea004c15b036e02740358453075e4982003c04f00121dcc00381d10c4a128a003c0070356001c027854d0a8a20c48c98836800f00243c48709000e002c80080238b364832005c04f00121dcc314864109464bec2ec88ef000e002c1d69179226a06e440085a90bde228446788b48017) (ReplayFast.packedGroup 6 0x484a000c023005a092400080870c32187430f803f1fd5000630e861f007e049c6d5865300b60a6401f86190c3a0004464405b8c32021c01f80410c36187403b809d00b6018469885bd0649018630e861f024d016e011805b005a1944329864b0c3a187c19680611af2351c0ac8d42813b008c02d802d0c3a187c69c80611af235140ac8d3e80ef008c6d5864b20d900fe01f805b805a008c32886530c96001c02d817501ce0cb4228845d1a76027469c40019b5634c469a82790001016e043802d004636ac32586190c3a187c12492311fd6016c12180771b56194c14c86510c36192c30c832d1a6234d469c80010b7a09e45744087804620340618087000e14f427c4087805a008c32886530c96021c00380a302ea1524196861b0c3a176c2ec8ce08147008c6d592310492028c02d8d35000234c41218d33053a1b0a043c08727c20362043c02d00b6021c01140d9805a016c32886530c960cb2043c16f23dd016e011861d0c3e05d4093404b8a9a001a016c02d004601f40118dab0c0a186430e861f0c1205ac286804b025203cc295846f11f900fe03e8022805b353c003802d08a23532016c007013a00fa011c0c31b5623f4302861d0c324584304802d000e008c229805b0a5611a4043405b81ce187430c937b22c2147c69d81691a99008e0118d1901f6039c68b81691a41008e003812f0046016c69140238c36181430c861d0c124584073852b0046345a016c6050c32187430480c3005a14948b0402d8186001c06c802d018602766d5861b0ca618741f08f932656049404e80e71a61030e26a80c281cf186430e91610a1a13e206cc6050c1234a40738d190a52144427c8d1701de34840b980d881cf039c07dcdab1a3e194c30c861d0c3e03bc28684f91a2e03cc9d4910d1a2a0a6468e8279119103be30c861d02d5039e6908d2902da03662cd8d1a818736ac47e406182e6018204ec0070a9a4912043c6510ca6192c003802d1ac2021c286805309f20cb2043c61b0c3a11ac872405b88ba34aa016c469005900fe22e8d4a806b4f7474e402d88be3552011c05321c9001e01180071742021c61b802d027a000c59985ed1576001c65485eb18fa1ea402d4007800e008e8238022800f001c5d28087187600d40118003166e00fc1c28a2f17f61a6c3e28ebd013900fe0038633007e04f42d28003166e008c30c8663238217ac640901d0af628bc026812d1919021e4728022807f109c01a4007807e07f40118009027a198c01a8003037a0d3415a90470bba021c061856323ca1e2437c800701b2276c57b8b070d0a0f6459740d98df20abc5b989ef05da0b24a2c86971739001e2f5888b000e2ca2061c0230c32030a043c035004600fc15a834d03fa198c30c808701874604047cafb0962441a043c023006a06f48238b8500062c5c2b193b923c900fe0118009027a00d401f81bd00b61eba01fc03f0046002409e8035208e17ac02d888b000f001c5cb405b8046411c15a866300b6195404382930d92179412784b906b601da043d047056a0d343318289094e17a430585b1205608dc88b405b856a0d3418d91c0807f0eb40118009027a00d4001904718f22bdc0738b0723ca1e242f586f916520f644ed8685165d00d60118009027a2f7409e803f006a008c0be87e7208e29fc003c399058e18ac2d291e5055e1e243c5878f040607fc2dd86e50ed61bcc3a9870f0b9e408c07791ad07660f7c0a88515035e001a01fc0030f4d00d601188e5154205f4016c0090047008c016814b004605f401f805b027a17ac01680af0efa1c3c3b88fcf006a021c1a280330e2a2ada01ac02d011e00b4057877d0e1e030c06c8895006a0be206cc02d015e1dcc0018b17035a02dc01ac0310069030e01680af0efa0b5413283b50215023e0bc8a21141e04ac50080330d3a289c953405b804600b40be8abf145e04f4057877300062cdc0d68c8d0062191201fc02d006a00fc018937b068623cc024c1d3017500fe0168023027a05f40f680af0ee605e40018a6b157e27243ca81ad0bd641445598ab10212027423a8034804700b42d9800300460c04024803f04d602bc3b9873f13b617bc594808f00b645e2047cb29166e02bc3b88fcf00661c54597405b966e50ec583847d0912073c5974049805a008c05787730dca05e400185a9084e1514559917903fa016c9a780358a72030a011c0030b5216cc06c8023006a012407d870b246a023a024c42714d500d601685a9006a008c9ae84270b5201245504035804600b421391d2804700b400185b301b216a401a85c702ae07f488c80fb05f61c2c01193ba82af00b4001803504d6055a0b1c5a90b8a171c30d820d20c612b4934877a82af16a42e3937d28420834831835501fe1dea01ac5a9006a4d742f78c2d00931544333809d016a457a01ad35d0b66036413581b304d603ec38585ef206e4ccc640402d82c600d41e680351872058c16a8157193a28b40168cab0b0a0124315808a805b2af401a8003060217b40164035837600d45d18cab0c5e055c64e82c702ca322c26e86030dc622cc5164035806a04f42d2808a82cb05c4333816302ca0e1401a904f027905c65d18cab187205940b18157193a1614a8893ba82cb1e8c01ac427157a00d42d481630c3649a41e985c5095a490a01ac157193a32ac2c2803482c7)) (q (ReplayFast.packedGroup 6 0x1a4896935323260396016818880f714ec67b407596b229340f28c18806f133c03a84090af6000c03d803680eb44b4204857b096a121c21f807480f715ec20483472112140c03d8235224e375203dc40900f6134423d40d996a2291496a8c10812f15e4026405f80be047a040c4a9027e12ca03fc35520c61e1c851819f279101de0168b8e80bf19342d4815d22f232e4244805f03d630340159003032202ec218942c80d70b1c1cc86e680b7153c0034059a1760b24027c77d0e1e1dcc37c943d219254749cc401ba112009400d806504c2025c05881f8809b000c02c8077009e2784026805b15fa35ac98b8b52809f0164823807f00ee0164026804f13ea242c16383990426191c0838081061a291a027c07f00b2013c4a7853b262e2f02027c07f009e01ac026807700b24d647309317276d01fe75e805880ef016402780771d7a25d203bc04f00b214ec98b8c5680b7411c02cc04f00b231942a280b700b6318403b85ed154e00c40f1406f8a6e001a02dc04f0a8a030c05b4059800601fc02c8a5516c2307c02d85a9009a036466e81110a5e4ca46788bcf21be039400385c5119e01bc33c40d980b601342d4805914aa01fc60f800316c2464c00380e726522f3c9a780d881cf013452a81cb00062d8408380e707661c2438386e51f9e048485e832b236a33c2073c04f071e4d5c34e887f0655016e02c8d0300fe307c02d85ed15ca01341c2800316c2295402780e7179e4ca46b59359020e33c40208155002d039e16a80310eaa33c202dccdd27ca29540018b610222072c02d8bcf2652013202dc69d071e0ab202cc07f01ce01dc07482d500b603bc07d8059147a273c2a5919d1216164c7e6919880b302bc3be870f0a8a40a4082805881f709ac07d40ef80b6151429c8cd080b7013c0268077015e1dc47e7805500b629442f689cf00621a743fd8a4680b702bc3be870f20520e3c34e853900b608c2074c077183a15142f68c09153200c429c8c1281cf030c0718545084e32ba071c5a9119e012a051d0df0f6901fe001807f13c22d840e58003009a1f341b1817915f901fe03f81fd21761b9438480a321761b9438486e31f9e0134a1e859b24b5028e52a8895009901fe03f80a281b314dc67840a394aa022c02681cb00f20e5c0f48e1d0c561e3c3e2865d19e20444020857f19ba53441b18bce80ff45e403b812b009901de027802d00d22f2a027c00101c6028c1c4804f00ee036403f80af0ee61b94026800301d24dc42c380e7084e33b48c492b30bd615ec65b40e98146013c03b80d900fe0134184838f102a0d0c4d240a38146013c06c807f01d214e456c40e9809e036403f85ed0a7233b2027c04f00ee0f3406c807f01d2024416087a481d3042c02780ef00ee0f3406c807f009a05e41d1857b01d204542f6810d1839045606c807f009a01dc0bc8a99021b535c828410b80ee20e402780d900fe03ee2a28058809f03bc03b83cd01b201fc026862302f20e24018804f03fa02448a480ba81df028c001807716ba17b40c68a7081d3437c2d484e50af61c4c34f40e7826e161ca468c1281b3411c03b40818212043451e407f81ce340c06c83890cce02042f58cc30f0601fa040c0d900ee000c5b08a5501c6307c02682b90cce0e241a1881511e60e3c0e080e919ba2d24678808104b21e0c20e40e982220ba2073c42701b1038e1e6807681b301dc9f288391a0501de05188e500ee036468185ed15ca03a433380e3000d036603b80a300d2151466d4077814601dc06c8069179615444d780e71a0217648b2800681cf013442390c501de07f43b9809121ba1be49a9825901cd03be571804d108e43143b987a504ea1be49a980e79c22307206cc0a311ca340c06c88e50712199c3c1849681b323949f240a38146027447284270655028e04e80a30187464c02540a38002109c048857d24d20b0204ec8d90b52109c9ae816280ef000c4728b6100d22d74213809d00ee23640b140778006109c03b8a70813b000c29c8b53084e29c406580778bde2cf202ac07700aa02bc3be82d502f21a74132838f0c623f4404e85eb18da0ed452e409d82f231241508a3880ef02bc18f83950f490156000863f0122005c272863b17ee01540288506805b0c040348077012202740fe802d00062c8462188470bde2aa4132838518d2176415a8217000e0a5487c8d7d06b2436c8d08114813b0c040348077012207f4016800316424c2c3718fcf0c5231b4557865a80ef0c04034802d00ee4342043c5b1004a099c0a2805f032901de0168545016e016e896804a805b00b4180806900b60c7c31f85450a72339400b8cf880b70c04034802d0c52000c02d87730c822a442a2855119ca431c4dc405b805a0c040348b6900b6297431486e50df24c2c81181fd020e1d8c63c80b1155e3094548819b22fd016e1808069005a297457580770ee61df4372870f00b64c2c13d81cb076d01de18080690c52190454886f520b9016e0018b68805b0c0431f805b054e00b40308229055e07f42a68c29000d00b61808069005a000c5b2405b8c520402016c301073218a4034863f005a176402d80070006278c0308229247a0abc15381fd1851018616383990c5213f42cd8224805b18a4320802d0ee1016e1cc81cb27d6483201fd3330e0e00b67e792cc8047102403293df00fa) (q (ReplayFast.packedGroup 6 0x1a4001863f019d007e01a8069079a02bc00f85ed0c461dc47e784750b2a04c40438658803f17b4001803500d20d0401c82bf079a02bc3bc875b0ee61be4372877102f229e454f892b218242ec0fe8aef13aa024490386250b4a523400f80070a622b5c11494d50ba610ac570401f807a0c0400f821d22ee447c0c080ed071e017419885a720065294270804c81bb15bc026407d8f76013201ac003006a17ac05280dc806b01a405787730e6a1b942f6807d006a03844e285bf14cd038603485ed00fa02bc3b980350dca03844ea948d14f1038603485ed00fa02bc01a877d0e1e038453488951381038603480af0ee61b942f682c9217606b402789c681bb01a404881fd015e1dcc372807d0bda23b4693407d8b6601f403485ed01ba01342f58033012254e429d8003158615141f9863b190903762aa91ab0a9a001c011805480fb151403e80b700d202bc3be870f05aa17b44e690290a720e3c3ba8ace80fb01f4068c091014b008c025407d8bda01f405280030b6607f403480af0ee6349c933933500a902960348475068e05e401985911f3e021e0268585284901f62d98069015e1dc47e785450bda2b5c22d80330e2a013203bc36b020901ce18087ed2299019e1d6830119ca04041538c28809328140398049017603540708afa8093012431f80770006019c05787730dca050431d83a7068e3c0419982c500fa07f46dd82e5290a446203ec04900e6004c048914903b501ce0018073091e070403b80670a9a001c0578773029e0d1ca42807d020e42d404390bf0a8a1ad451f827f1695021e0bc85ed067901ce0338077028218ec048834711a6054c6dd830b00e605ea033c077028218ec01884e52756019c6428475012101de03b804b01ba01a403d9165005901ee025802304b501de03d807701074594025407780d201da03dc069075a00b49074035816e2b5c095825e803700d4611811b003631ac041804100f6296c0f2804d08660c9203dc11b0106010401a8c2314b601ec11540838106021c0268d1119ee00d4611870514b5021e0418cf7003631ac04384331d31021e115808319ee344404387891e91021e01a8c2314b6046c372948d19c612241a84083814a2f4c01a8083009a13b46118d11073a18bc043811b158215dc8dd810701cd021e04380a58282006c63582a50175021e00d916518d500d60688035010e01040018b670a8e338c09480db00b5021e0018b67006a006c6358381010e042c2be84e30242049201ac0a5003631ac11593530069034601980d0814b33dc052804d1a22137c7a491d10f12060439f810313b102961b080d08037046c52d80a519c6044400d8ae9075a046409340a5803604a408f401b8036047c1328a5b014a01341d68d111dda0464696901f17a6060470a411f9846029402683ad1a22296c08c909281a3029463583810456199c15c82652605029668880a5075a0464068838f07322f4c16a800316ce047c019801b0455047e52d812710c22ba2068c3ad02320ecc38487070d6a1b9439a8fcf217a33dc00183ad0232296c5b38033198e08ac00b801b19c6128497c40a5875a344461180a519ee04640f440a5984634440528ae914b6225438487070bde1be47e7811f198d02966888c2302360eb400d81191c39006e52d811119c6041c1d688e70396006c37186eb0dca406c3a8870907660edc14f91bb009a04bc67b85811f86432c29b85a1097a06140688493014904be93280168037296c0888ce3020e46ec52d81cb009a006c6118187121e344200dca5b0222338c1d6801b002e249c67b81fd1a224dac3aa401b94b604446718109003504a652d8ae904564d4c011857b18d604640038127020e46a429b8cf6824f4d9417b92ba80f70b2408482e70dd61ae40f2831d009a0604357807a81cf550486081810dc64f8c2b84087810e001c01180db0455021e6888eed0882039c5e9862f010e049c419874a810f344422080e717a6296c272822b2202379488e8b67020e4ca46358381010d039e27282d529a2516c0a0934f01ce41ea093cd111dda013401880db17a6001c04181270a9e006e00d89b6824f036c0038013198e005c26585a10a9e07049e489b6824331ac33383a117a634443178381045604843c186e314b622cc671412587024d4c6718547202a26da090cfcf00663bb432c411f89da400c8cd81810afe3ba208dc00316cd04567a782791c9502ce2f589a68157317c05590471716000c58e80b3022a316406985dd142a169408d86e324023af44b9411b8c5e3f3c98f865909b2466c9b640b38166045600480ab8eda31740558c5900062c7450a8069015e1dcc3728735022a008c2df80b6822b02ac059c0b318b102ae62e811512e602ac2a280b6822b053c31f93fd029e04548dc8006822b28540118091022a01a48c98c58822b07f405787730dca000c9b08b1c8003000419a410d80021dda085c0012311041600081b081f70004a5540ef80024602073c00123ad02c6000861680eb05ac011cde1004500de9888bc28047000c0588037225a01d4034802280eb000c03a40b1a18e10242bd850302ce02c203ad0c7008244b4073881f009a14ec03a40e993ce2c4c8298b5881cf207c8968591006e039c72c935301d202c408d91f7081244b404384cf045a2312074c20b0482076479440e7806e) (ReplayFast.packedGroup 6 0x3020c4c50f24a5035e2f5811a81ab084400340c7877a001a059c0b31321026616482c701310176909805c806709941c2803301760aec8e240338066047406a82d50062031c00285eb0236034408f87550231035608e83a88067000c019838f01ae047400285eb02560484062c11b017a0ab408c4033800600cc06a84cf056a0312019c03301db109c0024033800e00cc026838f023a022c2eb81890a86047405b802d01da072c1d987092a2223420c4c38f07ee02dc01681cb07661c1c7e78139015d035615a811d074e04740ed80d515f5047608e8d7126f6029e0c680a6830b17ac06840a7814e061413283aa830b04741c486670f06088a053c0a710d105fe2f5800482fb072c093401b8f121972002c005003503a600280e882f3001411c4015800a00520b8c00507d104ce002813280830014020416f800a0f5a05ec005017903de00280f682db0014120416b800a0c120b4c0050369022e002808a82cf00140d24165800a1aa20b1c0050d95057600286e082b3001410d4157800a08aa0aac0051fd5054600286da829700149d24145800a54a20a1c005104105060028cd6827b00145e3413b800a306209bc00516b104c60028be8825700146594129800a2ec2092c005159504860028b42823f001465e411b800a311a08cc005146d044e00289d2820700145924101800a2c4a07cc005160103b60028b4e81d700145c940e7800a2ef2072c00515a9038e0028aac81c3001457840d9800a31ca068c005199d033e0028c2a8193001467f40c3800a2f6a057c00519d502b60028c04814b001454e4099800a2e02048c005181d020e0028b6e80f700145464077800a2872034c0051415019e0028a6280c3001456f4055800a29da025c00513cd01260028a4c807b00144fd402d800a290a00fc5d7000d001601e80d1000a012401e801f00ce00b403d80af0ee61b9435a806702f2012400f81fd000a000c0258107030619bc175834703d6278c5908a731eea09dc95d404b80ce00f403091bb015e0124002803d00aa012a033c0c3007900160338049007a018431f80910432005c104801f00d2001419389930b2203941a38f9e80d3012401e80610c7e024410c8017005a05e4034400580ce01240ec801f00c2024410c91e3056a1104016826b1e563c7411d82491e2a368414e916d01920012033c01f00c2024410c83b880c3029401e405f9e0a3ec42ab8faa80b3139c026404b803e012402580cf063e01644ab404b803e04ea024c811009500f601e842700bd00f600f8ca100be109c033806100be026400f8049010602bc01e8a191156016403b403d815e1dcc372805f013204442a482eb007a001a041c02d003e483a03bc38f0d3a281a024c02d003e2f54299854919f20124003406786aa1da402f40618096017c6b8805f084e007c6278061003e017c213804927b5018600f805f084e2ee404c801f00be109c6728061055e07f411486230c7e019a02fc0990c7e02b402f830122f207f42a2807715ae020c8f382af22ca02da041c8cb00ef1514056854d0aa2001c46c80770bde263a03bc54500be0264056917903fa153400388d900ee02dc1578cb480ef017c180808280bf036404c805f015e1dcc37280ad000616a4188917903fa0b9417582c5210e01dc19b405f815a4d0405787711f9e1dcc3728099000616a48bc8839062207f417282c50e2a0414026805f195903660568545150617bc0718ba6815b007c2a280d9015a00b45dc40ad8a8a007c06c8c4f19ca02640578059115602b41c782d50aa226741a3919f27b9036600f85450c7e116c9e78ac0819f007c54d40598ee61b9402c40998006007c75584270006038c2a28a6e80d3007c0c4405d886a001a027c57f006b1c04026401f8bd6017401a801f009e01a40188d7703da01a401a805d003e00c402780990866000c344804d00d202bc3b9873f00ba007c0188035019e2d1459d866d13b9026604881fd006205e46248bdf187e47fc58c838b18f614ec4b7404f8132013c1978035180e00d402e85b30c7e007c1d68017197e01a416a86270c821df47f28a3881330264067c03500d2024483280ae81330eb401a805d0b6618fc00f80170006365a027c3ad065e00d402e85b30c7e007c00b90c50ee23f3c04c804f00061b1459d404fa18a0b2402791fe813302641d6803500ba16cc31f801f002e1a2204cc32f003e01a434e838f1fa1017603480030a8a017404c81fd003e00d405b85eb015e1dcc372877d167242ec1728bfd058a09941da8a30813300d4048405d831a007a01ac04b003e0a3c01a403d83fa0ad48714035806a007c3269276806b133c00f94fb00d205e40578773006a133c25d83f511a207f4967801e806b007c24d801f056a00d41478afa806b065c00f8069000600d401e803100ba096407c80af0ee6013437c854501b1017644c80690006007c15a803d0062004c14a8291013207f4701889b01d6163c0a188ab0e9e510201ec0350006013403480af0ee61cfc07c89e9162a414c5ad403580d2007c1c483410006199c01c81f7057a02ea00fc035000617b400f85eb14da4f3c025401f806a17b431f801f007a4f3c8f3403d80d202bc3b986e5007a0a1485d403d806a01a42f683cd05dd007e01a8069015e1dcc1e686e5003e02440898ff6803f007c2bd8035279e)))) (q (q (ReplayFast.packedGroup 6 0x17b402580e300f60384043806a804b4c5c0058003002e001400784e5004a01448fe81ef0bda040c04d807a804b002c0a9803126a60e04087803b235e03dc012866e802f01440018053002e499408393170016001400785ed016a01ea00bd317010a014c0058017002604bc8fe8055220102d62f6804b01c6038499481128137029407086850225014e33380530992480a042d31700e30104018805a80a70144269805280ab098c4408297095617a2029c053006201448fe857b23523e740ba8ddd031e1af47dd405380a215ec0018055010a01c40539317001600142f6804b0216058c0b28053078e39ca042c055262e050a038c05126a6015698b800f00a901460059317024100ee005803102fd00e62f581188017002c8d7800b2352193401891b528da03dc0079317007200ec2e180b500a205dc0bd8787079217e2028c031001651b48d480f7001e4c5c8da8039007604fca368d868077171c21d803b258d00e6028803922f10146105809a807319342e180b5008203dca36906301021e1c0ea803b010a094ca258128801700c498b800f09ca01448bc80710082140c0058039013707640b68f2b0102062402a407180a244fc20381171b0e45e202ac20b03b205b479340518062003c28080510b92026c30585ad095241641ba405180aa03cc280805111d2171202ac03115a614042e24025804a53048044031a3264c5c01180db02ad003e0079469001e00c4a3691a28063437c007c003001e1934242800f0af600c2007d041001d00c6018815680a7041c02a811302ca0294a44815701ba04048a790f6801f46a42728071227e41dc007805306d645aa038c07100b6010200dc585024e1a0c2fd801a831701a4088809082ff139483b8ede82e33a5474b85571cc5037608080dc829b000c02540838106044403340dd812a03720a1c039008104a66ef8dbf1b19001e0038f391e82062c6ce4007825206440038da08253366c0c68f3c8243055c053801681d303dc06e40bd82de03a404c860309be05e2040c081028602f40cd80050046061205ec415084e03442f780e08103050c04080bd03361054213819b095e000c0458fdb268204842f780e300aa044c33382bf22f22134a048839046e037c6fd807b00fe002c0b28171029a1e02090c19b268212bc001808b1fb6046c09081190cce0afc8bc884d281220e411b80df025237ec03f800b00821e0408481c7029b060440d40bd8286103c05e80230102050c0a680a7023505360a1840f02fd020626a8080817b008c0ab4081800602041d6814301163f6c0cd84152096109c0a680bd02320484094812501820424020834729aa047c09b8f22829b050c0cd83ad2096109c040808b1fb605341f285ef00f505362ca814d0b0e04dc79d85ef010d05362f78150810305340018080829b0e64180814301161324272805909d613fc05c819d03820734020814d02ed020618083ad02863f6c0d0819b0836101c20a83a92682003401582370bea109c26b85a9285a037c44782550162082c040863c8343050c011840f000a0eb402585bb0bd602f403541438342050c26781a3034a069c0d48d6b0a76002475e950a8353239426785eb0a763af44b741a79d7a06940d18143099e14ec5bb41a58346050c20884cf0cc638dc32181a101a606942f58cbe834b198c32188e501560e6426480031d7a46c405c80f70a0a048c07a914300f9068e47286630c86068400480031d7a068c0d2853b16a9069629d80ab19f24d6452441a3934e26e44bb8d6b1219050e33186430012068418080031d7a1a540d181a50286269c4dc917500ae25dc1638587044a4eec91f82292439050e0a180ab19f2073485241a5803e01bc06941a1a08e06820d1c35722b5068675e86630c8600240d08bc30a7625420d0c1a11d7a198c321801f099e17ac5d4853b1295068682386630c86034c75e853b12a5067e02c80f70a09067623880df033a066c43f84d6833b3af434a419b8116007c00241938b0a160406441038202025ca168103004a064a0cbc09702020132003c44d000d065622480068323113c003418f88a6001a0c6c467000d062e22a80068313118c00341438a7e001a09bc42b000d04562a18006809b15cc02641038aea0132080c489009903e6245804c81ef15dc026409589da0132029c0530129005600480148073000c01c404b8096047402a85ef0242032e2f6809d0009012e02580550bda17bc002812111b2001c88c8537019604da025c04b024203b62f580ec8097040c0418115009634b407c80f700661a7207bc04b0106126c026810101ee050c08e80550bda0014342883901f1050e0808103072e050c0c4808b0c56196c3c4878f0df21c3ca1e90c928b207240e18271053618040f381270b161d7a0c4c101072e0d9c37f878f072e479404541278ab61d1c3a286ff0f1a3ba208ac57f0b0a161c0268701026d03060908119023602f409340878226072c07140438cc6010c1258fe080873af434a850d208e000c3318009207e3f84472891f267e183412482431bde524c0228ed3024620f4021802701ea12340ec850d0b22021c0c4818f04da144c75640878a1a164402689990182021c08a818b1ea23d4c2ab8ef48317076413c85bd23c6389a043c1d90b220d740438f3a831306242e6850f0a263b92060cee30b2a) (ReplayFast.packedGroup 6 0x57ca9c401d8002000c264800f0032193480b860b01ee15ec00588e5123e1c9c102805d03aa0114021812301a603d400080090caa17a4134888d071e46c405c831e8037000400594bd0e4e1dba007c0010c9a405c306800f1fc1001600088e500090066000864d1c9d005e0058d56801f003c00088e506b607641a4850101ee193400590170c160ca400a94bd0d2a12bc05f808100da00161d28005257a05c4094805f02c2004200ac34d0001003e000800b0a0620f4001801506b61c9c007805d1afa27aa00ac0010c9a3f82007c24900b900360048000800b056c008808c800300142138000800b0004006887f000200340059193000a17bc0378060800b0034005806f023d000600a8003001e00140258017002a003c00281850002003c002801900710056012800f02ad0006002800101ae003e00a800d00460014037800d0016003a00ac025002a006c00e800d001603241cb813a803b0034011806e80370034005802300021db200ac001004a006c006800b002a02ac03b80d91cce04c200ac0250006012c006800b0036008c00e802700de005409d40278002033c0b481870cd50076012800300960034005801b03260014024806700d2137c31682c90d8a1d743c485b70b6a16e4468401b8036003200cc00d001601e41cb878f0bd6047c3168e670cba03dc2bf819900f9005e2f580ac801f17b40304001801a00048c98023002d000600c800d014e002c43f8005000210e4045801b03260ca4007830106823e6409b85ed02a1003e001804b001a00649a9801b003a022c09b800b0652064c43f8003000210e400783551f310076006800b02f1006e005801a801f026400285a5001a002c020800f02120b9c371901b017a006e2ca810100250066006800b028e006441c807e8033003400bc0a702ad00060008355001a13a4014801711720afc4ff4017802e16bc00684e9001637a4006801700320f340538bc8803300342038065002e16bc001800b0c7a006407d4001802e16bc00e80270052000c006800b098e019431e800105be01b4393840702ad00660368156802f047424383f102ad004e02c80e8801f00340058067007a01246a98068801b000c00c800f0bde03940168019001e17bc00981570096044c07280a5291a1b8c7e79179002600640ab943b0026006400785ef01c2022c31581570cb60e3c006400f802600640958017001e14bc08f4017802600640ab94430026006409280030096005c40880c08033004c01280190026006c0199179006100ce00d8013043200c600285eb025603440a68397023a031200dc11d002603b408d401981da02b200ac1870035004e00993850032005404540198032004c018811d072e4df200ac62b0006012c018811d00320d7c00a80050bda00cc01d865d0f121e3c37286f90e1e0144860911f028a0ec4a1e81ff221500ee0c0857f0b0a065a019c62b0032000c02582c9006204741af83650dfe1e3c85e81390cba013c02a4031802600545624019802a00142f6801901ca0294016c00f005900660098025022a0242009c015000a17b400c80e5002600b629780608033004c00c802502b1006600c8013008d006608e80190026133c016852f016e02bc6b580e6805b0474012814b02de00540028141019202ac09e81e10596025c08080310112022c43185a50302059c026857f0eb9006608e8025099e004c00c8141019202ac02a80750092012c0f0820f07fa00ea00cc11d0a5e02bc05b81e9039600b2009c013002a0014267808b0b4a03f400c8053015e030c001927700961934019812d00cd014e00a80050032004c08e80250296022c07e85a5099e000c93b804b0c9a02648f287890ed600cc26e809101ce1a14016403382020df200cc015000a17b400193cf0065004e9e78015000a17b400980e3003200ce025800f00650066267863b059a014c04a803b0162103400c839280a7005400285ed01c2003c03540138026133c1cd91cf24ee027c44d864d005604142f0801909690056213809d00a6028c00a403385c20294071816b00e2038200ac053001e00540194071810e387200ac053001e052c46c85a90116171c00a943b270a11f48f287890e7e4ab2035c0e5014a078408940338b5200ca02ac13b009205040648e570155014e46c916080a342ec0c582ea806b15fc2c28034806702540814031812e12da012c033017621d457d82651cba0b741c2837b0e36024ca6080f9111d003e005800f004a03fc1aa88c90bde04d2012c00f0016009406580e4804b003c9e78114801f002c0a682e10062003c099803d01d605f403d400f829a0b84005802502ba051400785ed000a1ea48bc4025829a408c372870900aa0094033817d01b10096005805105c2408c372870900aa1b8c7e7862f0bde0304029802480ab044c070933301c5014e81186eb0e7251842f683f5226a0012028c02d01ca05f405b403b812e040425a403185aa0534170800b0062057401d815480630f3416a814d001600c408980e501c601444648087233e0e3c1d987090dca1cd40d682eb25f200140fe939080a30d1c464403b86d617b400285a9021900c62f683e50009009601a857f0cb1005e09581110231003e04180ae8017002c018931703364c5c0388017001e08248448050801f005c0fe9317001600140078003004a)) (q (ReplayFast.packedGroup 5 0x31a011c00b0b29005e019804280230ca406a80650b023ef47dc81951bbd002600c802d0072010400b80110082008c8c9802d001214ec02285eb008d0026008853b0012002c194819f002200b408380f1000600bc37186e51f9e1c24362806707650046020800b00120ca40cf912900e6008c8c98049009a01dc0698011005a02ca008c68b039a00d47998f2d0b9a3c4a004c0410092002c008814f0012013c797803f0d15013e02080178046005a008c04900223cbc002803300aa033430680810a0500fe002803308e200fa020c033001601040638043aab217e2020c03300aa001430685030092002c2ca8081019a01bc03b4011805a004201fc0610a05005e8c980170bd601a2010c021000a00f628280378c1a0162018cded006100d61218030804b05d40184021806205cc01c4015806217b4012803d002a245c02081cd0b66000c53289c30212008415383b70e121c1c37281ad1f9e0bac00d8f49001600da010c031007a17b401285eb002a2a040208917039a2a2c01c805d00d6007c0378f43006a2a1200ac031056a00f401285b3002a00fc036804300ba01ac00f8039009e01bc0e3804d006a3d0a00ac015056a17ac2d9807f00fa00c401e8025000600845ba894b15f21f145db402180620ad401e805d010600c401e802500b623fc01089528107016c078407f8062005415a803d004a17ac1c7839700fa2dfc5ba805d003e01bc035803900ee00d47c3407d806603bc04786be80f700cc4919277132101d60028504802f005c03a8bb280e70014005843f220613a42814017802e01ca03cc01704d901de00b80a880eb005c3f64071802e478a036c01715e90006321800080d717740004069802e2aba008c0170021019e00b891280cb005c8d840619c6e000202fc01727290176a4d800080b340fc0004055a02e0002029c6390001014631b8000809f005c4f6404d802e02aa025c017016d012600b83a4808f005c4b74045802e25da021c0171721010600b8a7c807f005c4a3403d86b6000200dc01b13e500ee00d89068073005c0ec40338cc60002018cfbf000100b675e8000805300140058d6107d5006e00d80190052000400b80b71ad63af429d894c8053000475e801b004f14ec4d140258692000200dc01b003a336200dc001003600748238bb4803b4c5c000401b802e00fc05b4019a08e000200bc8e50001003e2c2940e801300140a493a30a090016000864d1fc2002c00285f90012092c06340098002193400285f91fc2092c00b40058002193480b857b001e028400488e50032076400580f7065218e430786550006006c00e85010d2a020405f80050efe) (q (ReplayFast.packedGroup 4 0x1c026800d00c6151c66c40078a5e0014007802d0016009c002804b00c6001a006c033000200b44d6804d055e08042f5807a8013003c019800d005a002c00080050012267429789a680130014004806319ca14d467c400f801e001400c800d177200b44a88033000214d45e1400f800a006400d8011056a001402c8051005a457402e800e8023016402885ed003200b448b85351509003e2f58019002a2eca005c01d000a00b402b800b0a8e2d1a005c02d03ad0026002804b0a6a0132003c03b000b00dc0028007004a01d2003c007000a005c01b803101be1a5442984d6800f0014aac8033007e17e2002c02d000a00a400f800b00260ca401092bd0012004400380811e86056c007401f8016001421e802d0016004c1948005004200240088007017e02047a18f3f0aae3bca008c00b00260ca4006800500ca01e40388581026e007c7de4009801a001400980210016004406a8079003e01c2002c0370016001428183ff001210fc23c4009804600cc00480550c1e014c02f8383005a00cc004800501de015402980370a0a464c10281831b5608dc1284023800a00dc83b850307fe141407a802b0066015400980bf0c16002413385e88027002c011801324da00bc26a8478805f008c00980f7006e00bc01e8503094a00349a3402f8016) (ReplayFast.packedGroup 0 0x600040168005003a4572000c0050012003c019800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32521 : (runProg 6 (evenMask 217) (s32521,get4 s32521 0) p32521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h54 h64 h69 h78 h79 h84 h108 h112 h116 h117 h119 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32521 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4251 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R Z4967 u78 78),Z882,Z882⟩,⟨Z1741,Z5534,Z1741,Z1741⟩,⟨(R u57 Z2947 57),Z6903,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4461,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u30 30),Z5211,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1894 u53 53),(R Z5662 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R Z4737 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5325,Z1341,Z1341⟩,⟨Z2180,(R Z5823 u115 115),Z2180,Z2180⟩,⟨Z3609,(R Z7343 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z599,Z4839,Z599,Z599⟩,⟨(R u126 Z1530 126),Z5429,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u48 Z2402 48),(R Z6762 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3868,(R Z7703 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4305,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z4991 u78 78),Z908,Z908⟩,⟨Z1761,(R Z5565 u127 127),Z1761,Z1761⟩,⟨Z3018,Z6935,Z3018,Z3018⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4511 u127 127),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u7 Z1141 7),Z5235,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1943 54),(R Z5693 u115 115),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3422,Z7182,Z3422,Z3422⟩⟩,⟨⟨Z486,Z4774,Z486,Z486⟩,⟨Z1377,Z5346,Z1377,Z1377⟩,⟨Z2234,(R Z5990 u28 28),Z2234,Z2234⟩,⟨Z3651,(R Z7445 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z663,Z4866,Z663,Z663⟩,⟨Z1580,(R Z5449 u115 115),Z1580,Z1580⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z6791 u116 116),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z4001,Z7769,Z4001,Z4001⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4350 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R (R Z5016 u78 78) u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,Z5600,Z1818,Z1818⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6999 u28 28) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4582,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5258,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u7 Z1986 7),Z5726,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3491,Z7232,Z3491,Z3491⟩⟩,⟨⟨Z529,Z4797,Z529,Z529⟩,⟨(R u84 Z1425 84),(R Z5368 u115 115),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2252 44),Z6206,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3737,(R Z7481 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z758,(R Z4921 u78 78),Z758,Z758⟩,⟨Z1639,Z5473,Z1639,Z1639⟩,⟨(R Z2584 u58 58),(R (R Z6846 u28 28) u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4403 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R (R Z5050 u78 78) u115 115) u127 127),Z1054,Z1054⟩,⟨Z1834,Z5626,Z1834,Z1834⟩,⟨(R (R Z3237 u55 55) u61 61),Z7061,(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4647 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,(R Z5284 u127 127),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5774 u115 115),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3550,Z7275,Z3550,Z3550⟩⟩,⟨⟨(R u44 Z561 44),Z4817,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1461,Z5395,Z1461,Z1461⟩,⟨Z2323,Z6724,Z2323,Z2323⟩,⟨Z3799,(R Z7592 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u1 Z814 1),(R Z4944 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5511,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6884,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4263,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R (R Z4974 u78 78) u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1749,Z5543,Z1749,Z1749⟩,⟨(R u121 Z2952 121),Z6908,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z247,(R Z4467 u127 127),Z247,Z247⟩,⟨Z1110,Z5216,Z1110,Z1110⟩,⟨(R u117 Z1905 117),(R Z5667 u115 115),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3373,(R Z7116 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z452,(R Z4742 u78 78),Z452,Z452⟩,⟨(R Z1362 u28 28),Z5329,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2187,(R (R Z5831 u115 115) u127 127),Z2187,Z2187⟩,⟨Z3615,Z7399,Z3615,Z3615⟩⟩,⟨⟨Z615,(R Z4844 u115 115),Z615,Z615⟩,⟨(R u126 Z1541 126),Z5433,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2413,Z6772,Z2413,Z2413⟩,⟨Z3882,(R Z7734 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4311 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z4996 u78 78),Z917,Z917⟩,⟨Z1765,(R (R Z5580 u115 115) u127 127),Z1765,Z1765⟩,⟨(R u57 Z3022 57),Z6943,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4531,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),Z5241,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1955,(R (R Z5701 u115 115) u127 127),Z1955,Z1955⟩,⟨Z3428,Z7193,Z3428,Z3428⟩⟩,⟨⟨Z490,Z4782,Z490,Z490⟩,⟨Z1385,Z5352,Z1385,Z1385⟩,⟨(R Z2238 u108 108),Z6018,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3670,(R Z7450 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4871 u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5455,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6808 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z4014,(R Z7780 u116 116),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4367 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z5023 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z5607 u127 127),Z1822,Z1822⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7007 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4590,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5263 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z5742 u127 127),Z2030,Z2030⟩,⟨Z3503,Z7241,Z3503,Z3503⟩⟩,⟨⟨Z543,Z4801,Z543,Z543⟩,⟨(R u84 Z1429 84),Z5374,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2256 44),(R Z6410 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3756,(R Z7510 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z772,(R Z4925 u78 78),Z772,Z772⟩,⟨Z1649,(R Z5480 u127 127),Z1649,Z1649⟩,⟨(R Z2611 u118 118),Z6853,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨Z156,Z4422,Z156,Z156⟩,⟨(R (R Z1070 u69 69) u87 87),Z5195,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u44 Z1838 44),(R Z5638 u115 115),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z3318,Z7070,Z3318,Z3318⟩⟩,⟨⟨Z387,Z4686,Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),Z5301,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2117 121),(R (R Z5782 u115 115) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3568,Z7295,Z3568,Z3568⟩⟩,⟨⟨Z575,Z4824,Z575,Z575⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5407 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,Z6736,Z2334,Z2334⟩,⟨Z3833,Z7605,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4951 u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5519,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6888,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4274,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z4980 u78 78),Z897,Z897⟩,⟨Z1753,(R Z5550 u127 127),Z1753,Z1753⟩,⟨(R u121 Z2961 121),(R Z6922 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,Z4478,Z270,Z270⟩,⟨(R Z1124 u118 118),Z5222,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1925,Z5674,Z1925,Z1925⟩,⟨Z3384,(R Z7129 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z459,(R Z4749 u78 78),Z459,Z459⟩,⟨Z1368,(R Z5335 u115 115),Z1368,Z1368⟩,⟨(R u44 Z2196 44),(R Z5862 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3620,(R Z7413 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z644,Z4850,Z644,Z644⟩,⟨Z1554,(R Z5438 u115 115),Z1554,Z1554⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6781,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨(R Z3974 u78 78),(R Z7741 u28 28),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4323,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z5002 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1789,Z5589,Z1789,Z1789⟩,⟨(R u57 Z3032 57),Z6959,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4547,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1219 84),Z5247,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨Z3446,Z7203,Z3446,Z3446⟩⟩,⟨⟨Z499,Z4786,Z499,Z499⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨(R u44 Z2244 44),Z6114,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3691,Z7458,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z713 7),Z4881,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6827 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z4042,(R Z7794 u116 116),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4379,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5030 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1826 44),(R Z5612 u115 115),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u126 Z3205 126),(R Z7025 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4614,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z5269,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2069,Z5753,Z2069,Z2069⟩,⟨Z3519,(R Z7252 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z547,Z4807,Z547,Z547⟩,⟨(R u84 Z1434 84),(R Z5381 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z6594 u116 116),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3762,Z7546,Z3762,Z3762⟩⟩,⟨⟨Z779,(R Z4931 u78 78),Z779,Z779⟩,⟨Z1656,(R Z5487 u127 127),Z1656,Z1656⟩,⟨(R Z2635 u55 55),(R Z6861 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4430,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u54 Z1080 54),Z5200,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1857,(R (R Z5646 u115 115) u127 127),Z1857,Z1857⟩,⟨Z3325,Z7075,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),(R Z4702 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,(R Z5312 u127 127),Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z5794,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3574,Z7301,Z3574,Z3574⟩⟩,⟨⟨Z583,Z4828,Z583,Z583⟩,⟨Z1485,Z5418,Z1485,Z1485⟩,⟨(R Z2344 u125 125),(R Z6746 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3858,(R Z7646 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z849 65),(R Z4955 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5523,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u119 Z2912 119) 120),Z6892,(R u120 (R u119 Z2912 119) 120),(R u120 (R u119 Z2912 119) 120)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4283,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z4985 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,Z5557,Z1757,Z1757⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6930 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R Z4495 u115 115),Z292,Z292⟩,⟨(R Z1128 u118 118),Z5227,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1931,Z5681,Z1931,Z1931⟩,⟨Z3390,Z7173,Z3390,Z3390⟩⟩,⟨⟨Z476,Z4770,Z476,Z476⟩,⟨Z1373,Z5341,Z1373,Z1373⟩,⟨Z2226,Z5962,Z2226,Z2226⟩,⟨Z3644,(R Z7432 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4858 u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1560,Z5444,Z1560,Z1560⟩,⟨(R u48 (R u44 Z2459 44) 48),Z6785,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3991,(R Z7751 u28 28),Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4334,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R (R Z5011 u78 78) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1813 u103 103),Z5596,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z3048 121),Z6965,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4558,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),Z5252,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z1975 u118 118),Z5719,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3456,(R Z7217 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z518,Z4790,Z518,Z518⟩,⟨Z1393,Z5363,Z1393,Z1393⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6138,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3713,Z7469,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z720 7),(R Z4893 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z5467,Z1633,Z1633⟩,⟨(R u54 Z2567 54),(R Z6840 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨(R Z4055 u78 78),(R Z7815 u116 116),(R Z4055 u78 78),(R Z4055 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4387,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5042 u78 78) u115 115),Z1023,Z1023⟩,⟨Z1830,Z5619,Z1830,Z1830⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z7051 u116 116),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4631 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z5277,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z5760 u127 127),Z2083,Z2083⟩,⟨Z3545,Z7260,Z3545,Z3545⟩⟩,⟨⟨(R u44 Z553 44),Z4813,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1439,Z5388,Z1439,Z1439⟩,⟨(R (R Z2316 u46 46) u61 61),Z6717,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3776,(R Z7588 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u112 112),(R Z4939 u78 78),(R (R (R Z807 u78 78) u79 79) u112 112),(R (R (R Z807 u78 78) u79 79) u112 112)⟩,⟨(R u1 Z1663 1),(R (R Z5502 u115 115) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,(R Z6867 u116 116),Z2674,Z2674⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨Z185,Z4439,Z185,Z185⟩,⟨Z1088,(R Z5207 u127 127),Z1088,Z1088⟩,⟨(R (R Z1869 u108 108) u116 116),Z5655,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R Z4731 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z5316,Z1337,Z1337⟩,⟨(R u44 Z2140 44),(R Z5806 u127 127),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3591,(R Z7322 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z595 u108 108),(R Z4833 u115 115),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1496 u125 125),Z5422,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2382 126),(R Z6754 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3862,(R Z7658 u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4961 u78 78) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5530,Z1734,Z1734⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6896,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4255,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,(R Z4968 u78 78),Z884,Z884⟩,⟨Z1743,Z5536,Z1743,Z1743⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6905,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5212,Z1103,Z1103⟩,⟨(R Z1897 u53 53),Z5663,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),(R Z4739 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z5326 u127 127),Z1355,Z1355⟩,⟨(R Z2183 u108 108),Z5826,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3611,Z7347,Z3611,Z3611⟩⟩,⟨⟨Z602,Z4840,Z602,Z602⟩,⟨(R u126 Z1533 126),(R Z5430 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u48 Z2403 48),Z6764,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3875,Z7715,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R Z4992 u78 78),Z909,Z909⟩,⟨Z1762,Z5575,Z1762,Z1762⟩,⟨(R u57 Z3019 57),(R Z6936 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4518,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u7 Z1143 7),Z5236,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1946 u46 46),Z5696,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3424,Z7188,Z3424,Z3424⟩⟩,⟨⟨(R Z487 u78 78),Z4775,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1379,(R Z5347 u115 115),Z1379,Z1379⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨Z3661,(R Z7446 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z673 u30 30),(R Z4867 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5452,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2507,Z6794,Z2507,Z2507⟩,⟨Z4002,Z7771,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4362,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R Z5019 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨(R (R Z3118 u108 108) u116 116),Z7002,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4583,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),Z5259,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1990 7),Z5730,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3498,(R Z7236 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z535,(R Z4798 u127 127),Z535,Z535⟩,⟨Z1426,Z5371,Z1426,Z1426⟩,⟨(R u48 (R u44 Z2253 44) 48),(R Z6226 u116 116),(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3738,(R Z7486 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z761,(R Z4922 u78 78),Z761,Z761⟩,⟨Z1640,Z5475,Z1640,Z1640⟩,⟨Z2596,Z6848,Z2596,Z2596⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4414,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5056 u78 78) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u44 Z1835 44),(R Z5627 u115 115),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7066 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4674 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1296,Z5286,Z1296,Z1296⟩,⟨(R u57 Z2102 57),Z5777,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3563,(R Z7276 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u44 Z564 44),Z4818,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5396 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2325,Z6731,Z2325,Z2325⟩,⟨Z3800,(R Z7594 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u1 Z817 1),(R Z4946 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5512,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6885,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4266,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R Z4977 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1750,Z5545,Z1750,Z1750⟩,⟨(R u121 Z2955 121),Z6910,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,Z4469,Z267,Z267⟩,⟨Z1113,(R Z5217 u115 115),Z1113,Z1113⟩,⟨(R u117 Z1914 117),Z5670,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3375,(R Z7118 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z453,(R Z4743 u78 78),Z453,Z453⟩,⟨(R Z1363 u28 28),Z5330,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2188 u108 108),(R Z5837 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3616,Z7400,Z3616,Z3616⟩⟩,⟨⟨Z620,Z4847,Z620,Z620⟩,⟨(R u126 Z1544 126),Z5434,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2415,Z6773,Z2415,Z2415⟩,⟨Z3883,(R Z7736 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4315,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,(R (R Z4997 u78 78) u115 115),Z935,Z935⟩,⟨Z1773,(R Z5586 u127 127),Z1773,Z1773⟩,⟨(R u57 Z3029 57),Z6947,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4534 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5242 u115 115),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1957,(R Z5707 u127 127),Z1957,Z1957⟩,⟨Z3441,Z7195,Z3441,Z3441⟩⟩,⟨⟨(R Z491 u78 78),(R Z4783 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1386,Z5353,Z1386,Z1386⟩,⟨(R Z2239 u108 108),(R Z6022 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3675,(R (R Z7451 u28 28) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4874,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5456,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2541 121),Z6815,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4026,(R Z7785 u116 116),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4371,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),(R (R Z5024 u78 78) u115 115),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 Z1823 44),Z5608,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u126 Z3200 126),Z7009,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4598,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2041 48),(R Z5745 u115 115),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3505,Z7245,Z3505,Z3505⟩⟩,⟨⟨(R Z544 u79 79),Z4802,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1430,Z5376,Z1430,Z1430⟩,⟨(R u44 Z2258 44),(R Z6538 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3758,(R Z7520 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u48 Z774 48),(R Z4926 u78 78),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1651,Z5482,Z1651,Z1651⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6854 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4423,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,Z5196,Z1076,Z1076⟩,⟨Z1845,Z5641,Z1845,Z1845⟩,⟨Z3319,Z7071,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),Z4687,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5302 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5788 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3569,(R Z7297 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z577,(R Z4825 u127 127),Z577,Z577⟩,⟨Z1476,(R Z5410 u115 115),Z1476,Z1476⟩,⟨Z2336,Z6737,Z2336,Z2336⟩,⟨Z3835,(R Z7616 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z843 65),(R Z4952 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5520 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6889,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4275,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R Z4981 u78 78),Z899,Z899⟩,⟨Z1754,Z5551,Z1754,Z1754⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z285,Z4482,Z285,Z285⟩,⟨(R Z1125 u118 118),Z5223,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u54 Z1927 54),(R Z5675 u115 115),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3385,(R (R Z7135 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z462,(R (R Z4750 u78 78) u127 127),Z462,Z462⟩,⟨Z1369,Z5338,Z1369,Z1369⟩,⟨(R u44 Z2198 44),(R (R Z5868 u115 115) u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3633,Z7414,Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z4853,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1555,Z5441,Z1555,Z1555⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z6782,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,⟨(R Z3975 u78 78),(R Z7743 u28 28),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4326,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5006 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,Z5590,Z1790,Z1790⟩,⟨(R u57 Z3033 57),(R Z6961 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4550 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1220 84),Z5248,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1968,Z5715,Z1968,Z1968⟩,⟨Z3451,Z7204,Z3451,Z3451⟩⟩,⟨⟨Z503,Z4787,Z503,Z503⟩,⟨Z1390,(R Z5358 u115 115),Z1390,Z1390⟩,⟨(R u44 Z2245 44),Z6118,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3696,(R Z7459 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z714 7),(R Z4882 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5463 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6830,Z2560,Z2560⟩,⟨Z4043,Z7798,Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4382,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5031 u78 78) u115 115),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u44 Z1827 44),Z5615,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 Z3206 126),Z7038,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4618 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z5271,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2072 120),Z5755,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3521,(R Z7254 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z548,(R Z4808 u115 115),Z548,Z548⟩,⟨(R u84 Z1435 84),Z5382,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2262 44),Z6602,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3763,Z7549,Z3763,Z3763⟩⟩,⟨⟨Z801,(R Z4935 u78 78),Z801,Z801⟩,⟨Z1657,Z5497,Z1657,Z1657⟩,⟨Z2637,Z6863,Z2637,Z2637⟩,(R Z4098 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4431,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1082,Z5202,Z1082,Z1082⟩,⟨(R Z1866 u108 108),(R Z5652 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3326,Z7077,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z4703 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z5313,Z1328,Z1328⟩,⟨(R u121 Z2126 121),(R Z5795 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3575,(R Z7305 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z584,Z4829,Z584,Z584⟩,⟨Z1487,Z5419,Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z6749,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3859,(R Z7649 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z851 65),(R Z4956 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5524,Z1706,Z1706⟩,⟨(R u120 (R u119 Z2913 119) 120),Z6893,(R u120 (R u119 Z2913 119) 120),(R u120 (R u119 Z2913 119) 120)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4290,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R (R Z4986 u78 78) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,(R Z5558 u127 127),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6932,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4506,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1132 7),Z5229,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u54 Z1934 54),(R Z5682 u115 115),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3412,Z7176,Z3412,Z3412⟩⟩,⟨⟨Z480,Z4771,Z480,Z480⟩,⟨Z1374,Z5342,Z1374,Z1374⟩,⟨Z2228,Z5970,Z2228,Z2228⟩,⟨Z3645,(R Z7434 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z653,Z4859,Z653,Z653⟩,⟨Z1562,Z5445,Z1562,Z1562⟩,⟨(R u48 (R u44 Z2461 44) 48),Z6786,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3995,(R (R Z7752 u28 28) u116 116),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4339,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R Z5012 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z5597 u127 127),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u121 Z3060 121),Z6975,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103),Z4559,(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103),(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103)⟩,⟨(R u120 Z1224 120),(R Z5253 u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z1976 u118 118),(R Z5720 u115 115),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3458,Z7220,Z3458,Z3458⟩⟩,⟨⟨Z519,Z4791,Z519,Z519⟩,⟨Z1421,Z5364,Z1421,Z1421⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6142,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3715,Z7471,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z722 7),(R Z4896 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,(R Z5468 u115 115),Z1635,Z1635⟩,⟨(R u54 Z2573 54),(R Z6841 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨(R Z4058 u78 78),(R Z7825 u116 116),(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4391,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5045 u78 78),Z1044,Z1044⟩,⟨Z1831,(R Z5620 u115 115),Z1831,Z1831⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z7055,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4642,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),Z5279,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5762,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3546,Z7262,Z3546,Z3546⟩⟩,⟨⟨(R u44 Z555 44),Z4814,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u84 Z1440 84),(R Z5389 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6719,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3784,(R Z7589 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u112 112),(R Z4940 u78 78),(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z808 u78 78) u79 79) u112 112)⟩,⟨(R u1 Z1666 1),(R Z5508 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2680,(R Z6872 u116 116),Z2680,Z2680⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4446,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u54 Z1089 54),Z5208,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5657,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R Z4734 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z5317,Z1338,Z1338⟩,⟨(R u44 Z2151 44),(R Z5809 u115 115),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3593,Z7332,Z3593,Z3593⟩⟩,⟨⟨(R Z596 u108 108),Z4836,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1497 u125 125),Z5423,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2391 126),Z6755,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3863,(R Z7688 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z859,(R Z4964 u78 78),Z859,Z859⟩,⟨Z1735,(R Z5531 u127 127),Z1735,Z1735⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4235 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4259,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R Z4969 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,Z5540,Z1744,Z1744⟩,⟨(R u121 Z2949 121),Z6906,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4463,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5213,Z1105,Z1105⟩,⟨Z1902,Z5664,Z1902,Z1902⟩,⟨Z3359,(R Z7108 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z436,(R Z4740 u78 78),Z436,Z436⟩,⟨Z1358,Z5327,Z1358,Z1358⟩,⟨(R Z2185 u108 108),(R Z5827 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3613,(R Z7368 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z603,Z4841,Z603,Z603⟩,⟨(R u126 Z1535 126),Z5431,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u48 Z2404 48),Z6767,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3880,(R Z7716 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4307,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R Z4993 u78 78),Z910,Z910⟩,⟨Z1763,(R Z5576 u127 127),Z1763,Z1763⟩,⟨(R u57 Z3020 57),Z6937,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4523,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z5237,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,(R Z5697 u127 127),Z1951,Z1951⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩,⟨⟨(R Z488 u78 78),Z4776,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1381,Z5350,Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z6002,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3663,(R Z7447 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4868,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5453 u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4006,(R Z7774 u116 116),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4363,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R (R Z5020 u78 78) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 Z1820 44),(R Z5603 u115 115),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z3119 u116 116),Z7004,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4586 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5260,Z1235,Z1235⟩,⟨(R u7 Z1992 7),(R Z5731 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3500,(R Z7238 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z540 u79 79),Z4799,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1427,(R Z5372 u127 127),Z1427,Z1427⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6318,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3739,(R Z7491 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z770,(R Z4923 u78 78),Z770,Z770⟩,⟨Z1642,(R Z5476 u115 115),Z1642,Z1642⟩,⟨(R (R Z2607 u116 116) u118 118),Z6849,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),Z5193,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u44 Z1836 44),Z5630,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 Z3303 126),Z7068,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4675 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5290,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),(R Z5778 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3564,(R Z7290 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z573,Z4820,Z573,Z573⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5403 u115 115),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2326,Z6733,Z2326,Z2326⟩,⟨Z3823,(R (R Z7595 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4947 u78 78) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5515,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6886,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4270,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R (R Z4978 u78 78) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1751,(R Z5546 u115 115),Z1751,Z1751⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,Z4470,Z268,Z268⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5671 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3376,(R Z7126 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z456,(R Z4745 u78 78),Z456,Z456⟩,⟨(R Z1364 u28 28),Z5332,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,(R Z5855 u115 115),Z2189,Z2189⟩,⟨Z3618,(R Z7401 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z621,(R Z4848 u127 127),Z621,Z621⟩,⟨(R Z1547 u78 78),Z5435,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2418,(R Z6777 u116 116),Z2418,Z2418⟩,⟨Z3885,(R Z7738 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,Z4319,Z35,Z35⟩,⟨(R Z938 u20 20),(R Z5000 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z5587,Z1787,Z1787⟩,⟨(R u57 Z3030 57),(R Z6949 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4535 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1206 u56 56),Z5245,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1961,Z5708,Z1961,Z1961⟩,⟨Z3443,Z7199,Z3443,Z3443⟩⟩,⟨⟨(R Z492 u78 78),Z4784,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1387,Z5354,Z1387,Z1387⟩,⟨(R Z2240 u108 108),Z6030,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3689,Z7454,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z707 7),(R Z4875 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6818,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4027,Z7788,Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4374,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R Z5027 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,Z5609,Z1824,Z1824⟩,⟨(R u126 Z3202 126),Z7016,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4602 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),(R Z5267 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2053 u56 56),(R (R Z5746 u115 115) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3506,(R Z7246 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z545 u79 79),Z4803,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u84 Z1431 84),(R Z5377 u115 115),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z6542 u28 28),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3759,(R Z7537 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u48 Z777 48),(R Z4927 u78 78),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1653,(R Z5483 u115 115),Z1653,Z1653⟩,⟨Z2623,Z6856,Z2623,Z2623⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨Z163,Z4426,Z163,Z163⟩,⟨Z1077,Z5197,Z1077,Z1077⟩,⟨Z1848,(R Z5642 u127 127),Z1848,Z1848⟩,⟨Z3322,(R Z7072 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R Z4690 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,(R Z5305 u115 115),Z1319,Z1319⟩,⟨(R u121 Z2121 121),Z5790,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3570,Z7298,Z3570,Z3570⟩⟩,⟨⟨Z578,Z4826,Z578,Z578⟩,⟨Z1479,(R (R Z5411 u115 115) u127 127),Z1479,Z1479⟩,⟨Z2339,(R Z6738 u28 28),Z2339,Z2339⟩,⟨Z3837,(R Z7641 u116 116),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z845 65),(R Z4953 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5521,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6890,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4278,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z4982 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1755,Z5553,Z1755,Z1755⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z286,Z4490,Z286,Z286⟩,⟨(R Z1126 u118 118),Z5224,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1928,Z5678,Z1928,Z1928⟩,⟨Z3386,(R Z7161 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z469,Z4768,Z469,Z469⟩,⟨Z1370,(R Z5339 u127 127),Z1370,Z1370⟩,⟨Z2204,Z5954,Z2204,Z2204⟩,⟨Z3635,(R Z7421 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z4854 u115 115),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1556,(R Z5442 u127 127),Z1556,Z1556⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z6783 u28 28),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,⟨Z3986,(R (R Z7746 u28 28) u116 116),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4327,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R (R Z5007 u78 78) u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,Z5592,Z1791,Z1791⟩,⟨(R u57 Z3034 57),Z6962,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4551 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5249,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z1971 u118 118),(R Z5716 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3452,(R Z7205 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z514,Z4788,Z514,Z514⟩,⟨Z1391,Z5361,Z1391,Z1391⟩,⟨(R u44 Z2246 44),Z6126,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3708,Z7461,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z716 7),(R Z4889 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5464,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u54 Z2561 54),(R Z6837 u116 116),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨(R Z4046 u127 127),(R Z7801 u116 116),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4383,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5034 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1828,(R Z5616 u127 127),Z1828,Z1828⟩,⟨(R u126 Z3209 126),Z7042,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4619 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5275,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2075 120),(R Z5756 u115 115),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3522,(R (R Z7255 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u44 Z550 44),Z4811,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u84 Z1437 84),Z5384,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,(R Z6622 u116 116),Z2295,Z2295⟩,⟨Z3764,(R Z7568 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R (R Z4936 u78 78) u127 127),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1658,(R Z5498 u127 127),Z1658,Z1658⟩,⟨Z2668,Z6864,Z2668,Z2668⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4434,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u54 Z1083 54),(R Z5203 u115 115),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1867 u116 116),Z5653,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3333,Z7079,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4707 u115 115) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z5314,Z1331,Z1331⟩,⟨(R u121 Z2128 121),(R Z5802 u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3579,Z7313,Z3579,Z3579⟩⟩,⟨⟨Z586,Z4830,Z586,Z586⟩,⟨Z1490,Z5420,Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6750,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3860,(R (R Z7650 u28 28) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z853 65),(R Z4958 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u120 (R u119 Z2914 119) 120),Z6894,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z4989 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1759,Z5560,Z1759,Z1759⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6933,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4507,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1135 7),Z5233,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨Z3413,(R Z7178 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z481,Z4772,Z481,Z481⟩,⟨Z1375,Z5343,Z1375,Z1375⟩,⟨Z2232,Z5974,Z2232,Z2232⟩,⟨Z3647,(R Z7442 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z654,Z4862,Z654,Z654⟩,⟨Z1566,Z5446,Z1566,Z1566⟩,⟨(R u48 Z2463 48),Z6788,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3998,(R (R Z7761 u28 28) u116 116),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4346,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R Z5013 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1816 u103 103) u115 115),Z5598,(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z6980 u116 116),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z334,Z4567,Z334,Z334⟩,⟨(R u84 Z1225 84),Z5256,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1981 7),Z5723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3472,Z7224,Z3472,Z3472⟩⟩,⟨⟨Z522,Z4793,Z522,Z522⟩,⟨(R u84 Z1422 84),Z5365,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2250 44),(R Z6162 u116 116),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3733,(R Z7472 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4897 u115 115) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5471,Z1637,Z1637⟩,⟨Z2576,(R Z6842 u28 28),Z2576,Z2576⟩,⟨(R Z4059 u78 78),(R Z7830 u116 116),(R Z4059 u78 78),(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4398,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5046 u78 78) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u44 Z1832 44),Z5623,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7058 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4643,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5280 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3547,(R Z7263 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z557,Z4815,Z557,Z557⟩,⟨Z1443,Z5391,Z1443,Z1443⟩,⟨(R (R Z2319 u46 46) u61 61),Z6720,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R Z4941 u78 78),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R u1 Z1672 1),Z5509,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6876 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,(R (R Z4119 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4447,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u54 Z1092 54),Z5209,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1871,(R Z5658 u115 115),Z1871,Z1871⟩,⟨Z3352,(R Z7085 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R Z4735 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,Z5319,Z1339,Z1339⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5810 u115 115) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3595,(R Z7333 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z597 u108 108),(R Z4837 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1498 u125 125),Z5425,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2396 u78 78) u112 112),Z6757,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3864,(R (R Z7695 u28 28) u116 116),Z3864,Z3864⟩⟩,⟨⟨Z864,(R (R Z4965 u78 78) u127 127),Z864,Z864⟩,⟨Z1739,Z5532,Z1739,Z1739⟩,⟨(R u57 Z2941 57),(R Z6899 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4262,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z4973 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,(R Z5541 u127 127),Z1746,Z1746⟩,⟨(R u121 Z2951 121),(R Z6907 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨(R u117 Z1903 117),Z5666,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3372,Z7112,Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z4741 u78 78),Z440,Z440⟩,⟨Z1361,Z5328,Z1361,Z1361⟩,⟨(R Z2186 u108 108),(R Z5830 u115 115),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3614,Z7370,Z3614,Z3614⟩⟩,⟨⟨Z609,Z4843,Z609,Z609⟩,⟨(R u126 Z1539 126),Z5432,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u48 Z2407 48),(R Z6769 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3881,(R Z7730 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4310 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R Z4994 u78 78),Z915,Z915⟩,⟨Z1764,(R Z5579 u115 115),Z1764,Z1764⟩,⟨(R u57 Z3021 57),Z6939,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4530,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5239,Z1182,Z1182⟩,⟨Z1954,(R Z5700 u115 115),Z1954,Z1954⟩,⟨Z3427,(R Z7192 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z489 u78 78),Z4778,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1384,(R Z5351 u127 127),Z1384,Z1384⟩,⟨(R Z2237 u108 108),Z6010,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3665,(R Z7448 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4870,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5454,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2515 57),(R Z6804 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4010,Z7777,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4366 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z5021 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨(R Z3120 u108 108),Z7006,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4587 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5262,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1995 7),Z5741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3501,Z7239,Z3501,Z3501⟩⟩,⟨⟨(R Z541 u79 79),Z4800,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u84 Z1428 84),Z5373,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z6342 u116 116),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3741,Z7506,Z3741,Z3741⟩⟩,⟨⟨(R u48 Z771 48),(R Z4924 u78 78),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1644,Z5479,Z1644,Z1644⟩,⟨(R (R Z2608 u116 116) u118 118),Z6851,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R Z4079 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4419 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),Z5194,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1837,(R Z5631 u127 127),Z1837,Z1837⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7069,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z386,Z4685,Z386,Z386⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5291 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z5781 u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3566,Z7294,Z3566,Z3566⟩⟩,⟨⟨Z574,(R Z4821 u115 115),Z574,Z574⟩,⟨(R (R Z1471 u30 30) u61 61),Z5406,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2330,Z6734,Z2330,Z2330⟩,⟨Z3830,Z7602,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z828 1),(R Z4950 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),(R Z5516 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2764 117),Z6887,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R Z4979 u78 78),Z895,Z895⟩,⟨Z1752,Z5549,Z1752,Z1752⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,Z4474,Z269,Z269⟩,⟨Z1119,(R Z5221 u127 127),Z1119,Z1119⟩,⟨Z1924,Z5672,Z1924,Z1924⟩,⟨Z3382,(R Z7128 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z457,(R (R Z4746 u78 78) u115 115),Z457,Z457⟩,⟨(R Z1366 u28 28),Z5334,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2194 44),(R (R Z5856 u115 115) u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3619,(R Z7409 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z625,Z4849,Z625,Z625⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6779,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3886,(R (R Z7739 u28 28) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z5001 u78 78) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5588,Z1788,Z1788⟩,⟨(R u57 Z3031 57),(R Z6957 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4546,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5246 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1963,Z5709,Z1963,Z1963⟩,⟨Z3445,(R Z7200 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z493,Z4785,Z493,Z493⟩,⟨Z1388,Z5355,Z1388,Z1388⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6074,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3690,Z7456,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z710 7),Z4877,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5459 u115 115),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6820,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z4030 u115 115),(R Z7789 u116 116),(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5028 u78 78) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨(R u126 Z3203 126),(R Z7020 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4603 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),Z5268,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2068 120),(R Z5752 u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3517,(R Z7248 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z546,Z4805,Z546,Z546⟩,⟨Z1432,Z5380,Z1432,Z1432⟩,⟨(R u48 (R u44 Z2260 44) 48),(R (R Z6562 u28 28) u116 116),(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3760,Z7539,Z3760,Z3760⟩⟩,⟨⟨(R u48 Z778 48),(R Z4929 u78 78),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1654,Z5486,Z1654,Z1654⟩,⟨(R Z2634 u55 55),Z6858,(R Z2634 u55 55),(R Z2634 u55 55)⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4427,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z5198,Z1079,Z1079⟩,⟨Z1851,(R Z5645 u115 115),Z1851,Z1851⟩,⟨Z3323,Z7073,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z396 1),(R Z4691 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1322,(R (R Z5306 u115 115) u127 127),Z1322,Z1322⟩,⟨(R u121 Z2123 121),(R Z5791 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3572,Z7300,Z3572,Z3572⟩⟩,⟨⟨Z580,Z4827,Z580,Z580⟩,⟨Z1481,(R Z5417 u127 127),Z1481,Z1481⟩,⟨(R Z2342 u125 125),Z6741,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3854,(R Z7643 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z847 65),(R Z4954 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5522,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6891 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4279,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z4983 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,(R Z5554 u115 115),Z1756,Z1756⟩,⟨(R (R u121 Z2964 121) u125 125),Z6926,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z289,(R Z4494 u115 115),Z289,Z289⟩,⟨(R Z1127 u118 118),Z5225,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1930 54),(R Z5679 u127 127),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3388,(R Z7170 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z470,Z4769,Z470,Z470⟩,⟨Z1372,Z5340,Z1372,Z1372⟩,⟨Z2207,Z5958,Z2207,Z2207⟩,⟨Z3642,Z7423,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z4857,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1557,Z5443,Z1557,Z1557⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6784,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3990,(R Z7749 u28 28),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4331,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z5010 u78 78),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z1793,(R Z5593 u115 115),Z1793,Z1793⟩,⟨(R u121 Z3047 121),Z6964,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4554,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z5250,Z1222,Z1222⟩,⟨(R Z1974 u118 118),Z5717,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3454,(R Z7213 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z515,Z4789,Z515,Z515⟩,⟨Z1392,(R Z5362 u127 127),Z1392,Z1392⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z6130 u28 28),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3710,(R Z7466 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z719 7),Z4892,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5465,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2566 54),(R Z6839 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨(R Z4047 u127 127),(R Z7810 u116 116),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z4386,Z87,Z87⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5035 u78 78) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1829 44),Z5617,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7043 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4627,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5276 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5759,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3531,Z7258,Z3531,Z3531⟩⟩,⟨⟨Z551,(R Z4812 u127 127),Z551,Z551⟩,⟨(R u84 Z1438 84),(R Z5385 u115 115),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z6713,Z2310,Z2310⟩,⟨Z3775,(R Z7578 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4937 u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1659,(R Z5501 u115 115),Z1659,Z1659⟩,⟨Z2669,Z6866,Z2669,Z2669⟩,(R (R Z4103 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4435,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u54 Z1086 54),Z5206,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5654,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3339,(R Z7080 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),(R Z4730 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z5315,Z1336,Z1336⟩,⟨Z2136,Z5805,Z2136,Z2136⟩,⟨Z3589,Z7320,Z3589,Z3589⟩⟩,⟨⟨(R Z594 u108 108),Z4832,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1495 u125 125),Z5421,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2380 126),Z6753,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3861,Z7657,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R Z4960 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5527 u115 115),Z1726,Z1726⟩,⟨(R u120 Z2924 120),Z6895,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4295 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R (R Z4990 u78 78) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1760,Z5564,Z1760,Z1760⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6934,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4510 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1137 7),(R Z5234 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1940 54),(R Z5686 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3415,Z7179,Z3415,Z3415⟩⟩,⟨⟨Z482,Z4773,Z482,Z482⟩,⟨Z1376,Z5344,Z1376,Z1376⟩,⟨Z2233,Z5986,Z2233,Z2233⟩,⟨Z3649,(R Z7444 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z657,(R Z4863 u115 115),Z657,Z657⟩,⟨Z1574,Z5448,Z1574,Z1574⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6790,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3999,(R (R Z7766 u28 28) u116 116),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4347,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R Z5015 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1817 u103 103) u115 115),Z5599,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨Z3071,(R Z6990 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4571 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5257 u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u7 Z1984 7),(R Z5724 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3489,Z7227,Z3489,Z3489⟩⟩,⟨⟨Z523,(R Z4794 u115 115),Z523,Z523⟩,⟨Z1423,Z5367,Z1423,Z1423⟩,⟨(R u44 Z2251 44),Z6202,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3735,(R Z7477 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z725 7),(R Z4903 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z5472 u127 127),Z1638,Z1638⟩,⟨(R u54 Z2579 54),(R Z6843 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4399,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5049 u78 78) u115 115),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u44 Z1833 44),(R Z5624 u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z7059,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4646 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1282,Z5283,Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z5767 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3548,Z7265,Z3548,Z3548⟩⟩,⟨⟨(R u44 Z559 44),Z4816,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1447,(R Z5392 u115 115),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z6722,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z811,(R Z4942 u78 78),Z811,Z811⟩,⟨(R u1 Z1674 1),Z5510,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6881 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z4191⟩⟩,⟨⟨⟨Z189,(R Z4451 u115 115),Z189,Z189⟩,⟨(R u54 Z1095 54),Z5210,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1893,Z5661,Z1893,Z1893⟩,⟨Z3353,(R Z7093 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R Z4736 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,Z5321,Z1340,Z1340⟩,⟨Z2171,(R Z5816 u127 127),Z2171,Z2171⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩,⟨⟨(R Z598 u108 108),Z4838,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1499 u125 125),(R Z5426 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨Z3866,Z7702,Z3866,Z3866⟩⟩,⟨⟨Z873,(R Z4966 u78 78),Z873,Z873⟩,⟨Z1740,Z5533,Z1740,Z1740⟩,⟨(R u57 Z2946 57),Z6902,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32521 ok32521)
