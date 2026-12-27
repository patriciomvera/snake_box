import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026906483658555403) (lf 7453340383171314171946) (lf 57349)) (node (lf 10773348923200854310916) (lf 819749694074175532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 1026926274868363328) (lf 56630687899719) (lf 56630687899719)) (node (lf 925799) (lf 138003608223832) (lf 925799) (lf 925799))) (node (node (lf 1155211) (lf 123154631229498) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 819754095341912116) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1080987063388209228) (lf 5436465223) (lf 5436465223)) (node (lf 1941693) (lf 7453340364479616499720) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 7114276871) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 100062672142390) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 137997836353544) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211559) (lf 891794094777696276) (lf 3211559) (lf 3211559))) (node (node (lf 2214830107) (lf 1008892084880883740) (lf 2214830107) (lf 2214830107)) (node (lf 12685058205) (lf 109956263641146) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 138001863180320) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178845) (lf 7453277323980437848090) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1204359) (lf 94567328858156) (lf 909831590682116158) (lf 1204359)) (node (lf 125906229436549) (lf 94564040261676) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1080969471202246720) (lf 1646665) (lf 1646665)) (node (lf 141303419117745) (lf 7453151213295266594824) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 774704907278172292) (lf 1080969471201902603) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 8486367063997741006900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1117010363385856086) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 7305577262904345001996) (lf 3252619) (lf 3252619))) (node (node (lf 12147990677) (lf 1080989262411497479) (lf 12147990677) (lf 12147990677)) (node (lf 846777897163571364) (lf 8412616117599299239990) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510288969) (lf 1130494775330652172) (lf 6510288969) (lf 6510288969)) (node (lf 3211569) (lf 7453178242589612261398) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 900805692481929244) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 1026938369496236090) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 1130496976098770982) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441003) (lf 111063023042592) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 963869285364187188) (lf 114361558040656) (lf 4630618117)) (node (lf 12416589991) (lf 9150485875051465343020) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 1008916274136957000) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 693629111553441800) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 1117002668079775816) (lf 1433735) (lf 1433735)) (node (lf 1369129474381414416) (lf 1035926877187440692) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 132506252353681) (lf 1080987063388209242) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178765) (lf 738667310608580620) (lf 3178765) (lf 3178765))) (node (node (lf 1543675913) (lf 774704903854850076) (lf 1543675913) (lf 1543675913)) (node (lf 100617327796375) (lf 8486466144289054965814) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1130488178931875862) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 7305703369191469744150) (lf 3440955) (lf 3440955))) (node (node (lf 4362346527) (lf 1116978477548535836) (lf 4362346527) (lf 4362346527)) (node (lf 1153027620231151800) (lf 1080989262411497530) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 138000118513706) (lf 16577781959) (lf 16577781959)) (node (lf 3473785) (lf 7453232293481722200100) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 963870381587218443) (lf 999906875724726340) (lf 319495)) (node (lf 828759099600830600) (lf 1116987273641672748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385788735498) (lf 9150666034429723279432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781943) (lf 7453232278088559411208) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 136347495530507) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 8855446060660679245876) (lf 12953460881) (lf 12953460881)) (node (lf 14161584277) (lf 1080987063388291168) (lf 14161584277) (lf 14161584277)) (node (lf 3490073) (lf 936825694213242892) (lf 3490073) (lf 3490073))) (node (node (lf 50029725442067) (lf 7084369465202851627036) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622839) (lf 8855464076158700388406) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926440472734) (lf 1130494776270176282) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227973) (lf 891795195497594902) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 963875879145537600) (lf 14161633475) (lf 14161633475)) (node (lf 2040037) (lf 1130512370872401982) (lf 2040037) (lf 2040037)) (node (lf 774704900767711243) (lf 7453277330577507614758) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 286727) (lf 1116978478555529244) (lf 909820589123387434) (lf 286727)) (node (lf 99517413499043) (lf 7896026213243641315372) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1116998268757950528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492303) (lf 6051162634893771505672) (lf 7181492303) (lf 7181492303))) (node (node (lf 1155085) (lf 7114014731) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 900818886352912436) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1117018059967332428) (lf 6375989323) (lf 6375989323)) (node (lf 210014640521278) (lf 7674737322161552801800) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013756563) (lf 131948912263175) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 864791189114060854) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 1130500272620437512) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326247) (lf 7453232284685629177876) (lf 3326247) (lf 3326247))) (node (node (lf 2214830093) (lf 1080949679992553500) (lf 2214830093) (lf 2214830093)) (node (lf 4362592315) (lf 1035937872303685690) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 16845045792) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 891797394520850458) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 94567328989228) (lf 891820490707484740) (lf 1335435)) (node (lf 1324087979878400006) (lf 1080958476085575724) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 48933703852103) (lf 1008916274136842312) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 6051207670890045292552) (lf 811059) (lf 811059))) (node (node (lf 647175) (lf 963880280748900424) (lf 647175) (lf 647175)) (node (lf 11879702699) (lf 900818886621462580) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 9150593984532266614870) (lf 53331750395977) (lf 53331750395977)) (node (lf 3416479) (lf 6272568601973985820684) (lf 3416479) (lf 3416479))) (node (node (lf 3691175955) (lf 126452897759334) (lf 3691175955) (lf 3691175955)) (node (lf 846777897163456660) (lf 9150485880549023481910) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6376087579) (lf 1130512367516958732) (lf 6376087579) (lf 6376087579)) (node (lf 3375413) (lf 82469277925398) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 8412616103305648078876) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 123151745499194) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 1130512369261789222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408241) (lf 909831583300042784) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000343173) (lf 1026919677798285323) (lf 882809986475393086) (lf 10000343173)) (node (lf 1515687) (lf 94565114150956) (lf 1515687) (lf 1515687)) (node (lf 114912455598217) (lf 1080973869248626760) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 101164196823048) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 123151745384459) (lf 1695919) (lf 1695919)) (node (lf 1369155863667154960) (lf 963869282344288308) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1080987069898670224) (lf 1117018059967332442) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453))) (node (node (lf 5972877321) (lf 9150359765465805717532) (lf 5972877321) (lf 5972877321)) (node (lf 135801968320663) (lf 1026920777310224438) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 1130496975025029142) (lf 6510338135) (lf 6510338135)) (node (lf 3211583) (lf 891813891356016662) (lf 3211583) (lf 3211583))) (node (node (lf 53330676293661) (lf 8486466129995403804700) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 131948912394298) (lf 1597507) (lf 1597507)) (node (lf 16711999717) (lf 1130512369932877872) (lf 16711999717) (lf 16711999717)) (node (lf 3219847) (lf 765702102512386084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 999913472794493008) (lf 1368199)) (node (lf 10994520700901422022666) (lf 9150611975841031946284) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13624688778) (lf 117654858416204) (lf 13624688778) (lf 13624688778)) (node (lf 206716307161176) (lf 7453250292487068925960) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456905) (lf 1008923973335646294) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 1035926877456089140) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1605780) (lf 9150621013826612281444) (lf 1605780) (lf 1605780)) (node (lf 3277083) (lf 7010438369321756573716) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 819740900128636956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1080963973644107830) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 1130507970409906202) (lf 6510338081) (lf 6510338081)) (node (lf 3293511) (lf 8191291199919214952470) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 9150611967044938924060) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1035933474257207360) (lf 55530505183301) (lf 55530505183301)) (node (lf 1974473) (lf 1130525565012131902) (lf 1974473) (lf 1974473)) (node (lf 864776894657298439) (lf 909828290939273254) (lf 864776894657298439) (lf 864776894657298439))))) (node (node (node (node (lf 548899) (lf 819749693805658123) (lf 936849889374634032) (lf 548899)) (node (lf 11611185285) (lf 8486322023603420708908) (lf 11611185285) (lf 11611185285)) (node (lf 127008023060679) (lf 8855446067257749012544) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 630578720528236552) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 900825487650652224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1026919677798334516) (lf 95119232770189) (lf 95119232770189)) (node (lf 778319) (lf 131948912394316) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 909801897425715208) (lf 17248952545) (lf 17248952545))) (node (node (lf 29139004465171) (lf 136348770959450) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387137825643986964) (lf 8412580088802280210486) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 1130514566271811592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260715) (lf 909828289731313684) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186381) (lf 7896071240443822080028) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341815) (lf 117653516156986) (lf 4228341815) (lf 4228341815)) (node (lf 15504023779) (lf 1130500274499485732) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 101166210138144) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 819754091852234763) (lf 999906881764573252) (lf 1597603)) (node (lf 12282290339) (lf 864785693569187884) (lf 12282290339) (lf 12282290339)) (node (lf 44535120437257) (lf 1080973869248512072) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 828744803935240200) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1008916276754251848) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 8412616116499787612212) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 1035945569153761366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 7305604284502109274124) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 136348502524010) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 1026920777310109750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 1130485979774369812) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522869) (lf 7674584207470803320854) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 9150485866255372320796) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 131948912263226) (lf 106115691421881) (lf 106115691421881)) (node (lf 1062975421309026468) (lf 1130525563401519142) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359091) (lf 891820483057057824) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 1080962874132037639) (lf 8191246185913173721150) (lf 11074117765)) (node (lf 1450149) (lf 8486466138791496826924) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 1008916274808094792) (lf 1663051) (lf 1663051)) (node (lf 974935) (lf 936823494652723208) (lf 974935) (lf 974935))) (node (node (lf 2214731789) (lf 126450682920971) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 8855401024664405458996) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 131948912394330) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 855785093665898508) (lf 3244303) (lf 3244303))) (node (node (lf 5972959241) (lf 810733699934355484) (lf 5972959241) (lf 5972959241)) (node (lf 9076626847213796245654) (lf 1116992771199811638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054815) (lf 1130511268676403222) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 1035913683048022044) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 7896107289032050409536) (lf 5033746499) (lf 5033746499)) (node (lf 1974503) (lf 1130525564072607792) (lf 1974503) (lf 1974503)) (node (lf 3408255) (lf 936849888569327652) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9731907717) (lf 109960223064122) (lf 9731907717) (lf 9731907717)) (node (lf 783720904639398026) (lf 9150666019036560490540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 125351037190220) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130745) (lf 882806691161735176) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 1035945568885194763) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 864791188308705334) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1080990361923174502) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211553) (lf 6272586620770541846548) (lf 3211553) (lf 3211553))) (node (node (lf 711654513434574986) (lf 819740901202378780) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629418) (lf 963875879145439290) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288929) (lf 1130517866014703642) (lf 6510288929) (lf 6510288929)) (node (lf 3195211) (lf 891797393312579610) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 1116978477548781596) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 963875879414054976) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 1130514570432561222) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85771235721244) (lf 7453340380972290916390) (lf 85771235721244) (lf 85771235721244))))) (node (node (node (node (lf 1204357) (lf 94563100622859) (lf 909823887658270768) (lf 1204357)) (node (lf 15369281669) (lf 864785690750566444) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 9150611986836148224064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177905) (lf 6124985639985762959368) (lf 16175177905) (lf 16175177905))) (node (node (lf 6346382602072256233604) (lf 1035933476472012864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 864790089602433076) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 1026938369496268886) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 999873890375893000) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 1117015861950873696) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 9150449851752004452406) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 1130485979237498892) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440941) (lf 7453376399873705295892) (lf 3440941) (lf 3440941))) (node (node (lf 846763051944411276) (lf 8486367050803601473564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 126450682921018) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 1130512369127571492) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 909823886718533664) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 98961147199495) (lf 999907981276201030) (lf 2483101701)) (node (lf 11879637157) (lf 8265042159511796252716) (lf 11879637157) (lf 11879637157)) (node (lf 12101424440460528091144) (lf 8486466154184659615816) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2056403) (lf 7453160220494521352200) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 109960223342664) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 963869282075770932) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573321) (lf 9150666042126304673878) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227913) (lf 882782497342226444) (lf 3227913) (lf 3227913))) (node (node (lf 963857191810515078) (lf 6715389547731715719196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091751) (lf 1116992771199696950) (lf 105015777091751) (lf 105015777091751)) (node (lf 794701) (lf 1130500273425743892) (lf 794701) (lf 794701)) (node (lf 3473719) (lf 747680007421476886) (lf 3473719) (lf 3473719))) (node (node (lf 12819095703) (lf 1026906483658948636) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 123152416636986) (lf 106115557171377) (lf 106115557171377)) (node (lf 7986798631) (lf 1130511270018580522) (lf 7986798631) (lf 7986798631)) (node (lf 3375481) (lf 936859778536783904) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 900819985864507399) (lf 936853182003937342) (lf 13221798021)) (node (lf 12416589961) (lf 1026915279752085548) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 1035937872572366920) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 6493992579054663139336) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 131950455947340) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 98963160776756) (lf 16174686381) (lf 16174686381)) (node (lf 1728707) (lf 1026943867457142880) (lf 1728707) (lf 1728707)) (node (lf 3178773) (lf 101164465717260) (lf 3178773) (lf 3178773))) (node (node (lf 1261056276323008520) (lf 8412526031313100505116) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12416639157) (lf 8855446061760190873654) (lf 12416639157) (lf 12416639157)) (node (lf 123160269340878) (lf 137998776336406) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473729) (lf 8191210135125922136086) (lf 3473729) (lf 3473729))) (node (node (lf 2886000675) (lf 8412724189696705167388) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 8486403099391829803072) (lf 15235326147) (lf 15235326147)) (node (lf 16712081637) (lf 138002669437008) (lf 16712081637) (lf 16712081637)) (node (lf 105562176487435) (lf 936838888352776228) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 106507) (lf 9060433978) (lf 106507) (lf 106507)) (node (lf 95668988559498) (lf 7896026217641687826484) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388872717) (lf 136347495645260) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 101164197281800) (lf 2056429) (lf 2056429))) (node (node (lf 3422740499) (lf 125351037190155) (lf 3422740499) (lf 3422740499)) (node (lf 3691405331) (lf 100061598400566) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151126) (lf 1130480481410842632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195173) (lf 8191048004439824875540) (lf 3195173) (lf 3195173))) (node (node (lf 86871821664394) (lf 900805692213379100) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953559221) (lf 1035933474257109050) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 138000118136864) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342673) (lf 828753601236353050) (lf 3342673) (lf 3342673))) (node (node (lf 55528894341157) (lf 7896017206044386557996) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 963875880487796800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131957302001836) (lf 1130517869235929162) (lf 131957302001836) (lf 131957302001836)) (node (lf 85767946993675) (lf 7453277332776530870314) (lf 85767946993675) (lf 85767946993675)))))) (node (node (node (node (node (lf 155653) (lf 1080949679992307723) (lf 855777393594843178) (lf 155653)) (node (lf 11611185315) (lf 7084369473998944649260) (lf 11611185315) (lf 11611185315)) (node (lf 47834057990211) (lf 1035933474257322048) (lf 47834057990211) (lf 47834057990211)) (node (lf 7584145487) (lf 5460866824533992112136) (lf 7584145487) (lf 7584145487))) (node (node (lf 1269899) (lf 125351036928011) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 8855256909476329340980) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1117015860944044108) (lf 6376005711) (lf 6376005711)) (node (lf 140754267504828) (lf 7674701293364533772296) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10403111059) (lf 9060565082) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1080963973643714614) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 1130493675550572552) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227943) (lf 909808493555613716) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 1026906483658801180) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 963880277192015930) (lf 12684992669) (lf 12684992669)) (node (lf 17181712592) (lf 138001997414432) (lf 17181712592) (lf 17181712592)) (node (lf 3195229) (lf 909828290133966874) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1335431) (lf 1008900880973791239) (lf 936853188446388286) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1008900880973905964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1116998268758081600) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153054011597390000) (lf 666607517547266056) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 139275) (lf 109960223096904) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 864790091615698996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523156041) (lf 8412724221582542372950) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 12147925125) (lf 1080989263955099748) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163571348) (lf 8486403093894271664182) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8120967257) (lf 1130496974353940492) (lf 8120967257) (lf 8120967257)) (node (lf 3244337) (lf 693636811892932630) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 7896107269240841109532) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 1035945568885194810) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 1130500274633703462) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 114361557975072) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 963869285632622644) (lf 122058139484248) (lf 2483200005)) (node (lf 11879637129) (lf 94564040409132) (lf 11879637129) (lf 11879637129)) (node (lf 14027399367) (lf 1026930672914874440) (lf 14027399367) (lf 14027399367)) (node (lf 1126035161941164210) (lf 828747002958528520) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695879) (lf 117656804573260) (lf 1695879) (lf 1695879)) (node (lf 1369155863667154988) (lf 98963160662068) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1080987069898670280) (lf 1117015860944044122) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3195149) (lf 828753600296828940) (lf 3195149) (lf 3195149))) (node (node (lf 5972877333) (lf 8486276978811053899804) (lf 5972877333) (lf 5972877333)) (node (lf 105015642742935) (lf 963870382929657910) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 137998775877654) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473723) (lf 7453277321781414592534) (lf 3473723) (lf 3473723))) (node (node (lf 2214830097) (lf 963856088204754972) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151792) (lf 126450951569466) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15503777959) (lf 1130525563669954602) (lf 15503777959) (lf 15503777959)) (node (lf 3506553) (lf 7674593222366639472676) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 1008906378532012039) (lf 936857580050448454) (lf 581639)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 13826089154) (lf 117653784674380) (lf 13826089154) (lf 13826089154)) (node (lf 16577650871) (lf 747672310840082440) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 136348770959436) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 9150593965840568942644) (lf 16174817457) (lf 16174817457)) (node (lf 1720516) (lf 9150666047623862812768) (lf 1720516) (lf 1720516)) (node (lf 3162395) (lf 675621310113693716) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 7379517370382741323804) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 9150611981338590085174) (lf 12953526453) (lf 12953526453)) (node (lf 122609909481630) (lf 1130496975293464602) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 8486529180390187106332) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 105559156686912) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 1130514569895690302) (lf 1876169) (lf 1876169)) (node (lf 774704907143184412) (lf 855785095410728998) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 286731) (lf 1116978477548142603) (lf 855785096081817648) (lf 286731)) (node (lf 125905692565667) (lf 819749696221659180) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 8412724209487914467392) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 876623) (lf 6272523563778688778248) (lf 876623) (lf 876623))) (node (node (lf 42334217805837) (lf 9329000506) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 98961147248692) (lf 97318390292621) (lf 97318390292621)) (node (lf 647243) (lf 126450951569484) (lf 647243) (lf 647243)) (node (lf 17249018097) (lf 891787498916200456) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161240211) (lf 131950455947354) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 7896071254737473241142) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 138001058430984) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162411) (lf 747678907909849108) (lf 3162411) (lf 3162411))) (node (node (lf 10477894764999764770828) (lf 1116978477548388380) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356211743) (lf 109958276907066) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 138003608223776) (lf 6778806339) (lf 6778806339)) (node (lf 3490145) (lf 909811793030365210) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 1116987274648551468) (lf 909834889216999492) (lf 1597579)) (node (lf 1324114368157466630) (lf 7379562415175108132908) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535120453641) (lf 1026930672914759752) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 6124994647185017716744) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 109960223211592) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 7896107282434980642868) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 8486529212276024311894) (lf 62127843418185) (lf 62127843418185)) (node (lf 3449251) (lf 6493929530858903093260) (lf 3449251) (lf 3449251))) (node (node (lf 3691241495) (lf 1080990363466727526) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 963870381587398710) (lf 1499191) (lf 1499191)) (node (lf 6107521051) (lf 1130514566540247052) (lf 6107521051) (lf 6107521051)) (node (lf 3391797) (lf 999881586956828694) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 8486403079600620503068) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 125351037190202) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676933) (lf 1130514568285077542) (lf 15906676933) (lf 15906676933)) (node (lf 3457393) (lf 936853181466918944) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074084997) (lf 1026919680415924276) (lf 7453376422963449479230) (lf 11074084997)) (node (lf 1368201) (lf 1116987273641558060) (lf 1368201) (lf 1368201)) (node (lf 13490495625) (lf 1117002666804461640) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 882780298318970888) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581133446) (lf 123154631229516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 8265105214304626065460) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 126450951569498) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3326221) (lf 765688908372852748) (lf 3326221) (lf 3326221))) (node (node (lf 2214764553) (lf 6715425576528734748700) (lf 2214764553) (lf 2214764553)) (node (lf 7010591510958326464662) (lf 1035927976699183158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087639) (lf 1130500273559961622) (lf 6376087639) (lf 6376087639)) (node (lf 3244351) (lf 909828289865531414) (lf 3244351) (lf 3244351))) (node (node (lf 4362346513) (lf 963856089278496796) (lf 4362346513) (lf 4362346513)) (node (lf 4765294659) (lf 136347495776314) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 1130514568956166192) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 792723700276658212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 1080963973643681803) (lf 1630343) (lf 1630343)) (node (lf 10994736873683535806474) (lf 1035922479409578028) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 113263322349706) (lf 1080981565829988428) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924214) (lf 7453277314084833198088) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940553) (lf 1008923970718318603) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8855473082258443518004) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1080989262411546724) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 7305586274501646270484) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 8264961085922410414108) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1116998273120780468) (lf 1116992771199942710) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690018385) (lf 1130511268944838682) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 999881586957287446) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 1035913683316555804) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715013) (lf 105560230428736) (lf 55530236715013) (lf 55530236715013)) (node (lf 2040009) (lf 1130512371275055172) (lf 2040009) (lf 2040009)) (node (lf 864776894657298443) (lf 936849888703545382) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561892663303) (lf 101166881636400) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 819749697295401004) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 9150593972437638709312) (lf 127008023044291) (lf 127008023044291)) (node (lf 7583965233) (lf 5534689829625983565832) (lf 7583965233) (lf 7583965233))) (node (node (lf 81000834017453136398098442) (lf 105558217064459) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 1035926877187293236) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 136347495776332) (lf 14027448523) (lf 14027448523)) (node (lf 17248952513) (lf 8191264170624869285896) (lf 17248952513) (lf 17248952513))) (node (node (lf 3557007381) (lf 1035951068658057312) (lf 3557007381) (lf 3557007381)) (node (lf 169328347742228) (lf 8486367065097252634678) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348809) (lf 1130517864806744072) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309867) (lf 101165002588180) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 864776896402423836) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732417495893935570974) (lf 6040420410) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15369789635) (lf 138001058660388) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 909818389160312864) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 864790088797028363) (lf 909835988728627270) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 9150449846254446313516) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 1117002666804346952) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 7010438362724686807048) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 1008916277022687304) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 8486403092794760036404) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 8855473100950141190230) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3383707) (lf 7453178237092054122508) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 136348770959466) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 1035927976699068470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794715) (lf 137998641659924) (lf 794715) (lf 794715)) (node (lf 3359031) (lf 738672808166719510) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 963856087936237596) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 136347495645242) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 1130500274902138922) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 107758045659168) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 1080962874132037643) (lf 7674755366246876266558) (lf 13221601413)) (node (lf 12416491657) (lf 963864885371519020) (lf 12416491657) (lf 12416491657)) (node (lf 50033081294923) (lf 9150593976835685220424) (lf 50033081294923) (lf 50033081294923)) (node (lf 974903) (lf 74772696530952) (lf 974903) (lf 974903))) (node (node (lf 3288473613) (lf 7114162183) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 1008905279020679220) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151171) (lf 136347495776346) (lf 5839151171) (lf 5839151171)) (node (lf 3260687) (lf 891813890684928012) (lf 3260687) (lf 3260687))) (node (node (lf 1261056276323024916) (lf 7896017197248293535772) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 9076653869361651826838) (lf 8412724203990356328502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 1130512368188047382) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375425) (lf 7305766419586253045782) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 85769021243420) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 900825484630753344) (lf 13356277955) (lf 13356277955)) (node (lf 16711999689) (lf 138001461477438) (lf 16711999689) (lf 16711999689)) (node (lf 3441023) (lf 101166076330020) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13490069641) (lf 109955995090955) (lf 13490069641) (lf 13490069641)) (node (lf 783720904639398026) (lf 819754092120686644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996997) (lf 126450683035724) (lf 5167996997) (lf 5167996997)) (node (lf 17249018041) (lf 891813890416492552) (lf 17249018041) (lf 17249018041))) (node (node (lf 3422724115) (lf 123151745499143) (lf 3422724115) (lf 3422724115)) (node (lf 3557187603) (lf 900819985864540214) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470487) (lf 1117019159479009382) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244321) (lf 7231817312605183361044) (lf 3244321) (lf 3244321))) (node (node (lf 711654513434574986) (lf 8855256896282189807644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629402) (lf 105559156588602) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510223393) (lf 1130525562596212762) (lf 6510223393) (lf 6510223393)) (node (lf 3178833) (lf 909811792090497050) (lf 3178833) (lf 3178833))) (node (node (lf 29140078338083) (lf 6715425585324827770924) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369576645) (lf 8265105220901695832128) (lf 15369576645) (lf 15369576645)) (node (lf 16175177957) (lf 1130517868967493702) (lf 16175177957) (lf 16175177957)) (node (lf 963856091224653852) (lf 891803991590617126) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 1335429) (lf 963864884028997643) (lf 936845485422542896) (lf 1335429)) (node (lf 99517413499013) (lf 900814488306401324) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 1035933474525855808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057660081) (lf 828743704423596040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 702640716170477700) (lf 105560230330375) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130304007577741) (lf 7896071253637961613364) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1035945568885227606) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 666609712812425228) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 1117015860944044043) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447573) (lf 900819986133090358) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 1130488178260787212) (lf 5973401673) (lf 5973401673)) (node (lf 3457325) (lf 891794095985967124) (lf 3457325) (lf 3457325))) (node (node (lf 103364630315148) (lf 864776897476165660) (lf 103364630315148) (lf 103364630315148)) (node (lf 105565935550638) (lf 7114162234) (lf 105565935550638) (lf 105565935550638)) (node (lf 1035953273856082082) (lf 1130514568150859812) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457383) (lf 96762929217568) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 98961147199499) (lf 936859785516154954) (lf 4630585349)) (node (lf 12416508069) (lf 8412616112101741101100) (lf 12416508069) (lf 12416508069)) (node (lf 12101460469257547055112) (lf 963880278534307912) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056371) (lf 7674521149379438624776) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 109960491778120) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 98962086920244) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 1026943867054456922) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260681) (lf 891789696731185164) (lf 3260681) (lf 3260681))) (node (node (lf 963870385950048390) (lf 7379472334386467536924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 963870381855916086) (lf 105015777091735) (lf 105015777091735)) (node (lf 794653) (lf 1130507970007253012) (lf 794653) (lf 794653)) (node (lf 3522871) (lf 6494019608349008805910) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 1035913683047907356) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 1080987063388209210) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 1130512369530224682) (lf 6912794663) (lf 6912794663)) (node (lf 3408249) (lf 111056580591648) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1105927) (lf 900819990092513334) (lf 8191291221909447508030) (lf 1105927)) (node (lf 1515697) (lf 1035922479141044268) (lf 1515697) (lf 1515697)) (node (lf 58829979607107) (lf 8855473093253559795784) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130775) (lf 7453223270889304653832) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957257) (lf 131948912148491) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 1080962874132348980) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 8855464099248444571744) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 7453340366678639755276) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 9150593966940080570422) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008928926440472734) (lf 1130525562327777302) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522881) (lf 7305793441184017317910) (lf 3522881) (lf 3522881))) (node (node (lf 3422871587) (lf 8486511165991677591580) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 900825485704495168) (lf 13624729795) (lf 13624729795)) (node (lf 16175112393) (lf 16845832280) (lf 16175112393) (lf 16175112393)) (node (lf 117656804573195) (lf 828755801064947750) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 221195) (lf 9328869434) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 819754094268170292) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 1026943867054456908) (lf 5436448781) (lf 5436448781)) (node (lf 2056381) (lf 999900281473581064) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 126452897726554) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 1008906378532044854) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 1130484879457419272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227941) (lf 765693303332274196) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 85767007715356) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 105560230330426) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 138000520839200) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359063) (lf 7453232287984164061210) (lf 3359063) (lf 3359063))) (node (node (lf 55528357404677) (lf 8412526040109193527340) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 7584178279) (lf 138002265997386) (lf 7584178279) (lf 7584178279)) (node (lf 85771235835932) (lf 792726998811541546) (lf 85771235835932) (lf 85771235835932)))))) (node (node (node (node (node (lf 286725) (lf 1080949681804935196) (lf 7453376411968333201450) (lf 286725)) (node (lf 12148056227) (lf 7379517379178834346028) (lf 12148056227) (lf 12148056227)) (node (lf 56630687883331) (lf 105560230543424) (lf 56630687883331) (lf 56630687883331)) (node (lf 925775) (lf 5682227753418909384712) (lf 925775) (lf 925775))) (node (node (lf 1400971) (lf 125353654517818) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 9150404814656219037748) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 663631) (lf 1035953265466703948) (lf 663631) (lf 663631)) (node (lf 974911) (lf 855758701897170952) (lf 974911) (lf 974911))) (node (node (lf 12013723795) (lf 7114276875) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1116992771199549494) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1130494775062216712) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260711) (lf 81369766297620) (lf 3260711) (lf 3260711))) (node (node (lf 1946378261) (lf 1035913683047759900) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 1008916274136809530) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 138002265882656) (lf 1859683) (lf 1859683)) (node (lf 3211615) (lf 101165405241370) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597575) (lf 1008900880973791243) (lf 104465953390654) (lf 1597575)) (node (lf 1368103) (lf 1035922479140782124) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 963880277192048712) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 5682272789415183171592) (lf 974947) (lf 974947))) (node (node (lf 139271) (lf 109960491532360) (lf 139271) (lf 139271)) (node (lf 8707709974640019669132) (lf 8855301945472603127860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 8486511197877514797142) (lf 62127843434573) (lf 62127843434573)) (node (lf 3318163) (lf 666609716570521612) (lf 3318163) (lf 3318163))) (node (node (lf 810733704834072708) (lf 1080989262411497483) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 828761849185206420) (lf 900819988146356278) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120901705) (lf 1130500272888872972) (lf 8120901705) (lf 8120901705)) (node (lf 3260721) (lf 101165136347158) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 900805693421453340) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 117654858416186) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 138001058676774) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244399) (lf 12348751904) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630814725) (lf 98965375369268) (lf 7305793463174249873470) (lf 4630814725)) (node (lf 1450151) (lf 1008900880974053420) (lf 1450151) (lf 1450151)) (node (lf 114912455614601) (lf 1035937872303833160) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023543) (lf 7453178234893030866952) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 6040420363) (lf 1433759) (lf 1433759)) (node (lf 1369155862660481040) (lf 1080962874132234292) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1008921229322158224) (lf 125351439925338) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 7453232280287582666764) (lf 3244301) (lf 3244301))) (node (node (lf 2214780937) (lf 774704904928591900) (lf 2214780937) (lf 2214780937)) (node (lf 135802505322663) (lf 8855401025763917086774) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034767) (lf 1130493676490096662) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506491) (lf 792716003695263766) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 8265105201110486532124) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119024) (lf 1080990361923141690) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108012517094375590) (lf 138001058758704) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539321) (lf 7453250307880231714852) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122439) (lf 1026920779659116598) (lf 8191291226307494019142) (lf 1122439)) (node (lf 58827831877675) (lf 9150593961442522431532) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 1026938369496236108) (lf 113263322349706) (lf 113263322349706)) (node (lf 1117028512710705334) (lf 6494019600652427411464) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 11879456909) (lf 117653784674311) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 8486529193584326639668) (lf 16174686353) (lf 16174686353)) (node (lf 1720468) (lf 1035953265735155812) (lf 1720468) (lf 1720468)) (node (lf 3195163) (lf 6124994653782087483412) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 819740899189112860) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184565) (lf 1035927976967716918) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 1130500273828397082) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 909809594007109654) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 1026906484061798428) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 1008911876090331200) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712081609) (lf 1130517868430622782) (lf 16712081609) (lf 16712081609)) (node (lf 810733698323546123) (lf 882806693175001126) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 891813893100847152) (lf 286739)) (node (lf 125906229436579) (lf 8264961094718503436332) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 8486511185782886891584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843855) (lf 6493884492663606050824) (lf 843855) (lf 843855))) (node (node (lf 80999653353768227677749252) (lf 131948912001035) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 963869282075623476) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 1080990361923141708) (lf 6375989319) (lf 6375989319)) (node (lf 17249018081) (lf 8191246156226359771144) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 131950724382810) (lf 1220629) (lf 1220629)) (node (lf 169328347856932) (lf 864791190053584950) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108003719927611542) (lf 1130507969201946632) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195179) (lf 7453250299084138692628) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 7379562406379015110684) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592311) (lf 1080973869248479290) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 1130494776941264932) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 909817289648668704) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 1116987274916986924) (lf 936856486981271620) (lf 1335443)) (node (lf 1324114369164140550) (lf 864785691555921964) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933166964745) (lf 1035937872303718472) (lf 48933166964745) (lf 48933166964745)) (node (lf 1666396739890462770) (lf 6272568599774962565128) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9961593097067841011718) (lf 109960491647048) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12819243183) (lf 900818887560986676) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 1026938369899003990) (lf 62128917192781) (lf 62128917192781)) (node (lf 3482023) (lf 6272586616372495335436) (lf 3482023) (lf 3482023))) (node (node (lf 5838725143) (lf 1117019160485757030) (lf 5838725143) (lf 5838725143)) (node (lf 34638307581975) (lf 100061598548022) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 1130517865075179532) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424565) (lf 6272631657866327261206) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 900805694495195164) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 126450683035706) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 104459510726688) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 1035926877187244039) (lf 7674737351848366751806) (lf 13221568645)) (node (lf 12416589989) (lf 963864884297777196) (lf 12416589989) (lf 12416589989)) (node (lf 14027399305) (lf 8412724213885960978504) (lf 14027399305) (lf 14027399305)) (node (lf 8121147447) (lf 891787497707929608) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 125353386082380) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 8412679166894570913844) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898621072) (lf 1080990361923141722) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3162383) (lf 7453277316283856453644) (lf 3162383) (lf 3162383))) (node (node (lf 5972959253) (lf 810733698726395932) (lf 5972959253) (lf 5972959253)) (node (lf 9076653869361651925158) (lf 100062672404534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087631) (lf 138001058545686) (lf 6376087631) (lf 6376087631)) (node (lf 3277119) (lf 936849887629803542) (lf 3277119) (lf 3277119))) (node (node (lf 6510092321) (lf 1008892084881145884) (lf 6510092321) (lf 6510092321)) (node (lf 5033730115) (lf 1117024657037197370) (lf 5033730115) (lf 5033730115)) (node (lf 16712081639) (lf 1130517867491098672) (lf 16712081639) (lf 16712081639)) (node (lf 3359103) (lf 855785095276511268) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 1080963975456096310) (lf 1122313) (lf 1122313)) (node (lf 10994736881380184383498) (lf 8855473077860397006892) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 44535388921925) (lf 1117010363385823308) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161176) (lf 792708307113869320) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027202705) (lf 1026938369496236043) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1080962874132480052) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 1117018059967381604) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440925) (lf 675621313871790100) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 8412535038512355262492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 900825483422728250) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 1130512368456482842) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408201) (lf 765696601867157530) (lf 3408201) (lf 3408201))) (node (node (lf 15235113123) (lf 8855473069064303984668) (lf 15235113123) (lf 15235113123)) (node (lf 11953832472922519257092) (lf 1080969471202000960) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117024664420122824) (lf 138001863344196) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 900805696441352220) (lf 101166210547750) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1106053) (lf 94561892663307) (lf 7453340386469849055280) (lf 1106053)) (node (lf 12148056197) (lf 8855256905078282829868) (lf 12148056197) (lf 12148056197)) (node (lf 127008023109831) (lf 1026926275271098432) (lf 127008023109831) (lf 127008023109831)) (node (lf 202317723467824) (lf 5682263782215928414216) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 95118293082253) (lf 963875882433953856) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 1116991671687921716) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 1117024657037197388) (lf 14027448519) (lf 14027448519)) (node (lf 17248821441) (lf 936823495189987336) (lf 17248821441) (lf 17248821441))) (node (node (lf 3556941829) (lf 1080987064931844192) (lf 3556941829) (lf 3556941829)) (node (lf 101716973740181) (lf 864791191127326774) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 137997836812296) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375405) (lf 7453340371076686266388) (lf 3375405) (lf 3375405))) (node (node (lf 103364630364308) (lf 8265006121918684200988) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115691372719) (lf 123151745384506) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 1130507971080994852) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 91265370996768) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 900818890580885556) (lf 936857586492899398) (lf 872488965)) (node (lf 15503646887) (lf 7896107278036934131756) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 963880277460566088) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 7231799291609604079624) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1026930675263766600) (lf 1433745) (lf 1433745)) (node (lf 855780697969082534) (lf 8855337974269622157364) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 101553901350691461298487312) (lf 1080981565830152278) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178761) (lf 693631314334793740) (lf 3178761) (lf 3178761))) (node (node (lf 118209782210711) (lf 1117024658043895920) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512780695877238806) (lf 100062672289846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745549) (lf 1130494775867523092) (lf 745549) (lf 745549)) (node (lf 3408183) (lf 828753600967917590) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 85767947386908) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 1026943867054456890) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024071) (lf 138001058709546) (lf 6913024071) (lf 6913024071)) (node (lf 3424627) (lf 909835981346619424) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 1116991672695062580) (lf 909831584239665214) (lf 11074183301)) (node (lf 1515685) (lf 9150548925446248644652) (lf 1515685) (lf 1515685)) (node (lf 50032947060803) (lf 8855464086054305038408) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798679) (lf 999873890375434248) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 7114162187) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 1026919677798596660) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 1117024657037197402) (lf 5839151123) (lf 5839151123)) (node (lf 3293455) (lf 909828289194442764) (lf 3293455) (lf 3293455))) (node (node (lf 1261056275651919880) (lf 810733700873879580) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076653868811560468630) (lf 8486511180285328752694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162959) (lf 1130514567211335702) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408193) (lf 7453340372176197894166) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 1080949679992815644) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 8265042170506912530496) (lf 13624713411) (lf 13624713411)) (node (lf 2040039) (lf 138001998348358) (lf 2040039) (lf 2040039)) (node (lf 3506559) (lf 7453340379872779288612) (lf 3506559) (lf 3506559)))) (node (node (node (lf 900799099506311300) (lf 109960491499578) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95669055742090) (lf 7379517383576880857140) (lf 95669055742090) (lf 95669055742090)) (node (lf 42336231399437) (lf 7114276940) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754200477880) (lf 909828288926007304) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570207763) (lf 123151745499147) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 100060658876470) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9150666050922397696102) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 7305604288900155785236) (lf 3277089) (lf 3277089))) (node (node (lf 86871888846986) (lf 9150404801462079504412) (lf 86871888846986) (lf 86871888846986)) (node (lf 1414164371814563866) (lf 1008911876090232890) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287299617) (lf 137999715434528) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211601) (lf 84668301180954) (lf 3211601) (lf 3211601))) (node (node (lf 55528357404707) (lf 810742494819418156) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495621) (lf 8412679173491640680512) (lf 13490495621) (lf 13490495621)) (node (lf 16175177901) (lf 138001997561926) (lf 16175177901) (lf 16175177901)) (node (lf 963856087935844363) (lf 909818390100131878) (lf 963856087935844363) (lf 963856087935844363))))) (node (node (node (node (lf 1597573) (lf 94564040146951) (lf 882809992917844030) (lf 1597573)) (node (lf 125906229502117) (lf 94563100737580) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 8855473088855513284672) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17248952529) (lf 7010429355525432049672) (lf 17248952529) (lf 17248952529))) (node (node (lf 774698310208405636) (lf 105560230330379) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 8265006135112823734324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 117654858448982) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 6272559594774731063308) (lf 3219847) (lf 3219847))) (node (node (lf 12147925139) (lf 1035953267681312868) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 7896107283534492270646) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 137998104789004) (lf 8120901719) (lf 8120901719)) (node (lf 3522861) (lf 909808494495481876) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 8855301932278463594524) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 131948912148538) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 1130517866685792292) (lf 1876069) (lf 1876069)) (node (lf 3359083) (lf 104465953177632) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 98965375254580) (lf 111063023157322) (lf 1409392645)) (node (lf 11208532105) (lf 8486403088396713525292) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 8855401035659521736776) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859795) (lf 675614716802023432) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 1080973870792310856) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 1008905279020564532) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353737) (lf 1035951066443415642) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293449) (lf 909804095509102604) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419851398) (lf 774704902915325980) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107859607) (lf 8265105215404137693238) (lf 101717107859607) (lf 101717107859607)) (node (lf 630813) (lf 1130512368053829652) (lf 630813) (lf 630813)) (node (lf 3359035) (lf 7453250300183650320406) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 85769021128732) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118384) (lf 1117015860944044090) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400238163494748198) (lf 1130514568553513002) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424633) (lf 114355115524128) (lf 3424633) (lf 3424633)))) (node (node (node (lf 73735) (lf 900819985864507403) (lf 999903577189843006) (lf 73735)) (node (lf 1450121) (lf 94565114265644) (lf 1450121) (lf 1450121)) (node (lf 99739700883462732043010058) (lf 1080973869248757832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130743) (lf 738665111585325064) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 131950724382796) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 1116991671688183860) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 3277079) (lf 891789697939456012) (lf 3277079) (lf 3277079))) (node (node (lf 32437673631771) (lf 9150395794262824747036) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526455) (lf 8486529194683838267446) (lf 12953526455) (lf 12953526455)) (node (lf 123160269340830) (lf 137999044313114) (lf 123160269340830) (lf 123160269340830)) (node (lf 3547567) (lf 882787996242837526) (lf 3547567) (lf 3547567))) (node (node (lf 6644097059) (lf 1008892085552283676) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 8855337980866691924032) (lf 14161600707) (lf 14161600707)) (node (lf 1974501) (lf 138003608961118) (lf 1974501) (lf 1974501)) (node (lf 131950455947275) (lf 7453250308979743342630) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 352267) (lf 123151745236999) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 8264961099116549947444) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1035951066443415628) (lf 1695823) (lf 1695823)) (node (lf 2105581) (lf 7231979435594699227144) (lf 2105581) (lf 2105581))) (node (node (lf 10403094675) (lf 126450683035659) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1026920777309962294) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 1130485978969063432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309861) (lf 101165002129428) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236565) (lf 963856087936090140) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1080969471201902650) (lf 12953559197) (lf 12953559197)) (node (lf 15101313232) (lf 16845832224) (lf 15101313232) (lf 15101313232)) (node (lf 3490135) (lf 828755800259641370) (lf 3490135) (lf 3490135))) (node (node (lf 55528894275589) (lf 8486313016404165951532) (lf 55528894275589) (lf 55528894275589)) (node (lf 56629748359235) (lf 9150548936441364922432) (lf 56629748359235) (lf 56629748359235)) (node (lf 925803) (lf 1130525565817438282) (lf 925803) (lf 925803)) (node (lf 1008892084880637963) (lf 909828291207708714) (lf 1008892084880637963) (lf 1008892084880637963)))))) (node (node (node (node (node (lf 548869) (lf 1116978477548142599) (lf 7674755355251759988778) (lf 548869)) (node (lf 15369281699) (lf 819749695282135084) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 1080969471202115648) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876647) (lf 630578716770140168) (lf 876647) (lf 876647))) (node (node (lf 1663115) (lf 126452897726522) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 864790088797077556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 125351439925324) (lf 5302214727) (lf 5302214727)) (node (lf 778303) (lf 882780299661443080) (lf 778303) (lf 778303))) (node (node (lf 14161207443) (lf 9329000538) (lf 14161207443) (lf 14161207443)) (node (lf 819754100241744018) (lf 7379562420672666271798) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1108007568553951430) (lf 1130496974085505032) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3309863) (lf 828753600833699860) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 85769020981276) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 1026930672914726970) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 138002668584992) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 7453340374375221149722) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204363) (lf 1035922481624170540) (lf 999903583229689918) (lf 1204363)) (node (lf 56628540137507) (lf 94565114003500) (lf 56628540137507) (lf 56628540137507)) (node (lf 40136939708425) (lf 109957203198024) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 675614713043927048) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 963880280480464968) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 9150449850652492824628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 8855446079352376918102) (lf 62127843434569) (lf 62127843434569)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 126450951569415) (lf 1237015) (lf 1237015)) (node (lf 846776247694688404) (lf 8855337975369133785142) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6376087627) (lf 1130507969470382092) (lf 6376087627) (lf 6376087627)) (node (lf 3309873) (lf 909809593067241494) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 8265042150715703230492) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1080981565829988410) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 1130507971215212582) (lf 15369789637) (lf 15369789637)) (node (lf 3285391) (lf 122058139484192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 1026919680147488820) (lf 7674728344649111994430) (lf 9463472261)) (node (lf 12416508041) (lf 1035922479140929580) (lf 12416508041) (lf 12416508041)) (node (lf 14027399365) (lf 109958277054536) (lf 14027399365) (lf 14027399365)) (node (lf 991351) (lf 693629115311538184) (lf 991351) (lf 991351))) (node (node (lf 1695903) (lf 9328869452) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333661712) (lf 1116991671688069172) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1080978823360086160) (lf 1080989262411497562) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3260685) (lf 828755799320117260) (lf 3260685) (lf 3260685))) (node (node (lf 5972959255) (lf 8855211860285916020764) (lf 5972959255) (lf 5972959255)) (node (lf 135802505322647) (lf 1008906378532306998) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338139) (lf 1130494776001740822) (lf 6510338139) (lf 6510338139)) (node (lf 3522875) (lf 855785094336987158) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 8412679153700431380508) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620096901296) (lf 1117019159478976570) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175128805) (lf 1130507971886301232) (lf 16175128805) (lf 16175128805)) (node (lf 3187075) (lf 7674611236765148987428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 1026920777309929483) (lf 999907975236354118) (lf 1237127)) (node (lf 58827831861283) (lf 8855464070661142249516) (lf 58827831861283) (lf 58827831861283)) (node (lf 13826089098) (lf 1035945568885194828) (lf 13826089098) (lf 13826089098)) (node (lf 2039929) (lf 828755799051681800) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 117656804606038) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607889) (lf 8855464075059188760628) (lf 132504104607889) (lf 132504104607889)) (node (lf 14094467220) (lf 8855473108646722584676) (lf 14094467220) (lf 14094467220)) (node (lf 3244315) (lf 828744804740546580) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 7896026204447548293148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 8855473083357955145782) (lf 16711622837) (lf 16711622837)) (node (lf 6510338137) (lf 138001058578458) (lf 6510338137) (lf 6510338137)) (node (lf 3227975) (lf 936831191771381782) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 8855464061865049227292) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 1026926274868248640) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040049) (lf 138001460691006) (lf 2040049) (lf 2040049)) (node (lf 85765799510027) (lf 891813892429758502) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 548883) (lf 810742494416699403) (lf 909828291610361904) (lf 548883)) (node (lf 12148121765) (lf 8412535047308448284716) (lf 12148121765) (lf 12148121765)) (node (lf 118211393167559) (lf 1008911876761583680) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648379043383132238) (lf 7453115184498247565320) (lf 1648379043383132238) (lf 1648379043383132238))) (node (node (lf 81000833945388945089052676) (lf 136348770959418) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 1008905279020417076) (lf 103915460059301) (lf 103915460059301)) (node (lf 647239) (lf 1117019159478976588) (lf 647239) (lf 647239)) (node (lf 17249018049) (lf 7674755336560062316552) (lf 17249018049) (lf 17249018049))) (node (node (lf 3556941843) (lf 136347495645195) (lf 3556941843) (lf 3556941843)) (node (lf 169328347856916) (lf 8265006136212335362102) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553853078) (lf 1130512367248523272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244331) (lf 855785094202769428) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186389) (lf 864776895462899740) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592287) (lf 1117002666804314170) (lf 4362592287) (lf 4362592287)) (node (lf 7181459523) (lf 1130496975964553252) (lf 7181459523) (lf 7181459523)) (node (lf 3375461) (lf 90165859352608) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 819754091852234759) (lf 107764488273988) (lf 1597587)) (node (lf 10847144912192639614982) (lf 864785692495446060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852101) (lf 109958276939848) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056439) (lf 6493929528659879837704) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 1008916274136809479) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8265042163909842763828) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 8855464093750886432854) (lf 62128917192777) (lf 62128917192777)) (node (lf 3514795) (lf 7231817308207136849932) (lf 3514795) (lf 3514795))) (node (node (lf 5838921751) (lf 131948912394247) (lf 5838921751) (lf 5838921751)) (node (lf 65424633159703) (lf 1008906378532192310) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 1130525561656688652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 6493992586751244533782) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 8855337961075482624028) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 7114276922) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 137999850078246) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539313) (lf 999903577189629984) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10000375941) (lf 1035926879402246196) (lf 891817185730150462) (lf 10000375941)) (node (lf 11879620745) (lf 8412679162496524402732) (lf 11879620745) (lf 11879620745)) (node (lf 936859236700815496) (lf 8486511190180933402696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974951) (lf 909801896485847048) (lf 974951) (lf 974951))) (node (node (lf 1140957193) (lf 125351037075467) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 8486466143189543338036) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 1117019159478976602) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 792710506137124876) (lf 3211535) (lf 3211535))) (node (node (lf 5972860937) (lf 7084360458003596869660) (lf 5972860937) (lf 5972860937)) (node (lf 9076653869361651925142) (lf 1080963973643976758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 1130507970141470742) (lf 6376054863) (lf 6376054863)) (node (lf 3309887) (lf 101165136805910) (lf 3309887) (lf 3309887))) (node (node (lf 87046201075363972919820304) (lf 1026906483659063324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570601027) (lf 900825483691229248) (lf 5570601027) (lf 5570601027)) (node (lf 16175128777) (lf 138000521166896) (lf 16175128777) (lf 16175128777)) (node (lf 3383707) (lf 891813892295540772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 105557411708939) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736881380117200906) (lf 1080958476085968940) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436448843) (lf 123151745499212) (lf 5436448843) (lf 5436448843)) (node (lf 25233924184) (lf 855785093397463048) (lf 25233924184) (lf 25233924184))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 9150666023434607001652) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 9150666049822886068324) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178785) (lf 8191029990041315360788) (lf 3178785) (lf 3178785))) (node (node (lf 87421711769747) (lf 8486322014807327686684) (lf 87421711769747) (lf 87421711769747)) (node (lf 32439015923739) (lf 105558217064506) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 1130514567479771162) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457353) (lf 882790193923620890) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 1080949679992946716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495683) (lf 1116998268757835840) (lf 13490495683) (lf 13490495683)) (node (lf 7181262891) (lf 1130525565414785092) (lf 7181262891) (lf 7181262891)) (node (lf 900805696709787676) (lf 999900283486847014) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1138821) (lf 900814492802809900) (lf 891809489148756016) (lf 1138821)) (node (lf 15369412773) (lf 9150404810258172526636) (lf 15369412773) (lf 15369412773)) (node (lf 7896134315035445444742) (lf 8855464081656258527296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177937) (lf 666607513789169672) (lf 16175177937) (lf 16175177937))) (node (node (lf 95118293049477) (lf 1026926274868150283) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 7379562419573154644020) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 1008923970718351446) (lf 14966989007) (lf 14966989007)) (node (lf 3162371) (lf 8191291192222633558024) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 1117015860944044039) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996995733) (lf 8855301946572114755638) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288983) (lf 1130525561388253192) (lf 6510288983) (lf 6510288983)) (node (lf 3391789) (lf 855765298966937620) (lf 3391789) (lf 3391789))) (node (node (lf 103364630364300) (lf 8412580074508629049372) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115691372703) (lf 125351037075514) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 1130511269615927332) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 909820588183601184) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 900818886352863243) (lf 108863999901766) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 900814489514475564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039095364) (lf 8265105225299742343240) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056419) (lf 7305586267904576503816) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 1035937874518523976) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 9150485879449511854132) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1117010363385987158) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211529) (lf 765688905285763084) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 1117024658312331376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 1080963973643862070) (lf 101717107957911) (lf 101717107957911)) (node (lf 745501) (lf 1130496974890811412) (lf 745501) (lf 745501)) (node (lf 3424567) (lf 7453232285785140805654) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 1008892084881031196) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 1035951066443415610) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024039) (lf 1130507971483648042) (lf 6913024039) (lf 6913024039)) (node (lf 3252619) (lf 108857557303328) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 864791193341919286) (lf 8191264200311683235902) (lf 13221666949)) (node (lf 1351817) (lf 1008900880974168108) (lf 1351817) (lf 1351817)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798647) (lf 6272631650169745866760) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 9329000524) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 1035926877187555380) (lf 11879686289) (lf 11879686289)) (node (lf 1761491) (lf 8486529217773582450784) (lf 1761491) (lf 1761491)) (node (lf 3326223) (lf 936849886958714892) (lf 3326223) (lf 3326223))) (node (node (lf 1261056276323024904) (lf 8264952078723155656732) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115288719541) (lf 1008906379203444790) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025162911) (lf 1130517865746268182) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440961) (lf 855766398478565398) (lf 3440961) (lf 3440961))) (node (node (lf 3422855203) (lf 1116978477548650524) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 8412616123096857378880) (lf 14161584323) (lf 14161584323)) (node (lf 1892553) (lf 138002266783818) (lf 1892553) (lf 1892553)) (node (lf 3539327) (lf 891802892078989348) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1138699) (lf 117653516009483) (lf 1138699) (lf 1138699)) (node (lf 94569476931722) (lf 819754093328646196) (lf 94569476931722) (lf 94569476931722)) (node (lf 5167996941) (lf 131948912263244) (lf 5167996941) (lf 5167996941)) (node (lf 2105595) (lf 936849886690279432) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 123154631229530) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 963870381587251254) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151174) (lf 1117024657037197418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293473) (lf 693635712381304852) (lf 3293473) (lf 3293473))) (node (node (lf 85772310036618) (lf 864776894657544220) (lf 85772310036618) (lf 85772310036618)) (node (lf 1414162721943142426) (lf 1026926274868150330) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12986944728738332016672) (lf 137999849668640) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244369) (lf 7453223280784909303834) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275619) (lf 810742496027377708) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543813) (lf 8486466149786613104704) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 1130525565549002822) (lf 15906676909) (lf 15906676909)) (node (lf 85770967400476) (lf 936839987864404006) (lf 85770967400476) (lf 85770967400476))))) (node (node (node (node (lf 1138823) (lf 94564040146955) (lf 891817192172601406) (lf 1138823)) (node (lf 125905692565637) (lf 963864884029112364) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 9150620994035402981440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16174948529) (lf 7305577260705321746440) (lf 16174948529) (lf 16174948529))) (node (node (lf 774704907479523466) (lf 1080969472745799744) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 8412580087702768582708) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 999913480378728646) (lf 1080981565830021206) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3227907) (lf 828743704692031500) (lf 3227907) (lf 3227907))) (node (node (lf 10537312389) (lf 125351439925259) (lf 10537312389) (lf 10537312389)) (node (lf 103915996881045) (lf 8265042165009354391606) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 1130493675819008012) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 8191264177221939052564) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 9150449837458353291292) (lf 2214846491) (lf 2214846491)) (node (lf 105565935485086) (lf 136347495530554) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848542276) (lf 1130525563267301412) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391851) (lf 108863999754272) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 963869282075574279) (lf 999910180299456586) (lf 2483134469)) (node (lf 1368229) (lf 900814490588217388) (lf 1368229) (lf 1368229)) (node (lf 13490512069) (lf 9150548940839411433544) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 8191029983444245594120) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 1117002667811340360) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 1026919677798481972) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085524113) (lf 123152416637018) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326217) (lf 7453223273088327909388) (lf 3326217) (lf 3326217))) (node (node (lf 2214780949) (lf 7895981168451274506268) (lf 2214780949) (lf 2214780949)) (node (lf 105015642841239) (lf 8412679167994082541622) (lf 105015642841239) (lf 105015642841239)) (node (lf 1567305452923486236) (lf 1130514567077117972) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3391803) (lf 765694405930991638) (lf 3391803) (lf 3391803))) (node (node (lf 2214846493) (lf 1080949679992700956) (lf 2214846493) (lf 2214846493)) (node (lf 9445602264933595545776) (lf 125351439925306) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007367) (lf 1130517867088445482) (lf 15504007367) (lf 15504007367)) (node (lf 3449251) (lf 122052099637280) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 963870384875814966) (lf 891820484265033796) (lf 188423)) (node (lf 1515657) (lf 1080958476085837868) (lf 1515657) (lf 1515657)) (node (lf 99740291233317385855918090) (lf 1117002666804592712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577781975) (lf 828753600028393480) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 136348502523980) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 8412724202890844700724) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 8855473106447699329120) (lf 14430134419) (lf 14430134419)) (node (lf 3293463) (lf 909804096448970764) (lf 3293463) (lf 3293463))) (node (node (lf 50029859676187) (lf 819740897981153308) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 1026920777712959542) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269275294) (lf 1130493676758532122) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178821) (lf 7674737329858134196246) (lf 3178821) (lf 3178821))) (node (node (lf 6644129827) (lf 8855446047466539712540) (lf 6644129827) (lf 6644129827)) (node (lf 15235342531) (lf 9150485886046581620800) (lf 15235342531) (lf 15235342531)) (node (lf 16711983305) (lf 1130511271360757822) (lf 16711983305) (lf 16711983305)) (node (lf 774704906874748956) (lf 828759099599880230) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 614411) (lf 123151745237003) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 8412535051706494795828) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 123152416637004) (lf 5436465227) (lf 5436465227)) (node (lf 2105533) (lf 7305766411889671651336) (lf 2105533) (lf 2105533))) (node (node (lf 12013707411) (lf 126453166162010) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 1035927976698921014) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 1130488177992351752) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162407) (lf 882786895388737556) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 85767947239452) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 1116998268757737530) (lf 12685058221) (lf 12685058221)) (node (lf 17181712606) (lf 138001460477984) (lf 17181712606) (lf 17181712606)) (node (lf 3490139) (lf 7453250302382673575962) (lf 3490139) (lf 3490139))) (node (node (lf 10773132750418740527108) (lf 9150395803058917769260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151028807) (lf 1008911876090445888) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584178255) (lf 1130525566220091472) (lf 7584178255) (lf 7584178255)) (node (lf 1026906486007955484) (lf 101166478983210) (lf 1026906486007955484) (lf 1026906486007955484)))))))
set_option maxRecDepth 524288 in
private def p32678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f48b78dcb0bde09ac8b8c27b013945be0408466a2db34248b5c0d71af544ee02380810cf619e4129913aa2d309945e2514b8152452c8b1c67b0cee18ec3178351078e0e6a89dc29f0139440e88181b922c5440e89c80810152368c8b591111b6644ec06080c922c6076489f8061220e3594881822b0b6616ec6e490b522d2372c05685ef0d9e1a743b891671ba214bc2308601079233442f48418a20744fc03087030d421b4488180aca27702a46d19139222236cc0ec808122d644fc030863b0c6e18bc1cf83a306ba0cac87c913b06a208a406591070e06359435086d1015a06ac6e8849d093617146e48dcb0b7617bc5e181651995444633d8677056244428b5c07b00fa35946d990ef056245960168278a2c737148a5c25f2295454e0308229220a07446d982b104f144e689f80a91b4601848908d25221201e46d9913922a645948b180ad074602ec881cd7b033e06846b291031a9545a68838d65035637448b3c5050ac545960ec807900c21b3c368869d0d421c34381822b0b76372485a8dcb0bde09ac1408d9104aa37128a9d1531a4944e60548da3224244246d981d91a4a44fc030832b04521c0c35086d12272458e03c819d22c544e66d19121221236cc0ec8061065608a438186a10da2349403c913f2272458e056915381a235ea89fc48b091e372c85a8dc8a27b124424984951b9637242f783d10a5e118289cd139220e35940cf8d7aa273352c0d08d7a81530acc054819d224d29b6536860714dd02a689f913d0151209e4148607104d02a633d867701520f1c1cd83431a9a092c8a940a9a2424424159823b0672091c1cd83a3074a06f40dc80a9229644e468e8d19028a33e28a5cd7b1a1205146a5513980fa09fc069914a815302a42458491091e44e48b0d0b51bed44fe89e9121221244fa163c2c70159453e8a784851a25457e2f78dd6a2bb023416086c322b71f2439046db8f6e1b6a8accc210c0e30728abc6db22ab1edc36851539a1645460a28d7ca27b08fc89e514fa28e344c0568613058f1b5416387278d4a1c9a8a6c0070811452e16091010e3e002402f80630d3235246a9870b216a09ac2f78d54a29301ec03e8d62a28f038406c8d12a28b020404e513d856619ec33b913d073e0e8c19c83c6a287181c4fe51419b2609f46da513d837244f46a28d75028a364c1238d02a27b06e489e8d7b1a96051468482471b8944f61598081226e44fc0ea81b5037206f40ce80c70cf619e414f827d049202046a6805f227a119c6eb513f849236d289ec07d091617bc52e826b0e1a1a7436780ad01ba35742978d8aa27719ec33b80b321e5365e6cb8d03084e366289cc07d1b96366c6c28dfd04fa03742489100a26f079c13c5135887a0fe2899c3b506720e6a898d0ad058144be03080ad22021b441d286a107361c0c1958228a25b44141d2832b073544ae040809aa22b445437f51298f8e1bfa893c67b0cee44461d19111073d44963e486e4a24319ec33c82a3054e02141589120a2470a9c890c1e104f1447e3e38762a23b1f2436750f58cf619dc87a50fd815a43f43774175810605d288dc67b0cee0e6c1d182ad078d43e631d862f00ce01a41a890f8a23306d4877511784521b743d38704a22b1f1c35a51138f9e1ec2888c35d078d44260429108a13b021c84e510f8d4a1c1a886c4930b011e7e3e5879ea2171c1c05686a50da944261588274a20f020c881510583b208a2881c10302f1440616090ff815a1c7c87ec7c70d9943ee0278098a1f302fc06083a2a1ef02cc3d5c0b507451ab635687aaa1eb02d407490f3878e0e7a878c3f309c543be04181788e7718e4317841908361274285439d893a15ea1cdc39d018a0e6a358c6b10e754326864873ca1c7435487187cca1db191c34450c5a18a1cf2875c66d21d30c3c873c7bb21cb1f2c39546ab8f7a1aac3ab83a8a1c71acc3dc866c8cab195420084f6a1c30bf419150df821a0c3a86ec65d0d1e0d7c33a50db8c8e19b286cd0a100651d4e3598752a1af135c86850d58ca61a22869c1cd0755434609084e4a19f0eac19990cd8ea61cce3e787328e5b1cb41d586ab0ead432e3e690c98f9e1ca2863c2ed061d1ed609783328dc31ed431646af8d5e1b82862c7cf0f71430e2608582a1831aac39b83328ef71f3c3bd42e78f7e1cb2169c2e705a6032a85fc02d005e166a85ec6590a2e42ee09784f884e30ac413844cd857e072c1d744c3898602dc26650b98ca60e3419850b7863203fc09250b5810e12641ed846aa1670d8c858c379064142be16290ad8dfe42ae3e3871ea1530dec34150a780d6106432f8416a14b10642df85c10c85428e05e80c3006542860f181e50c85427e0358499082d427624d846aa137125c26550998ec6143e3e387728a13143c3198508a12f19dc2c150959a2214bc68b4465810e0f54232455d892a01ac21e83d3083115662ae80c70ab1424e24b855ea1230194075844900e911962498464a11f12542228416a11b08841068032a1170e0c341508986fa1a0a843c1e704e1421633585a121071eec840c7cb0f2141fe3208633036606d41a7507d897212fc065507b8f9e1f3283cc64b0a3a19b20b9c10b02e541de326866ca0eb136426d8032a0e717fc056507185761852837c2f5070e0dc2836c1e7055e08da835c4ab095e320a21bc401086d) (ReplayFast.packedGroup 6 0x42d48838d6f1b5637f40d581d90922468a133c07d0d4a42d4883827b04fa09fc133861305760af43d28d6f1b5637f40d58061220612448854827a2aa1c0a3d2c5ef0f4a249c03088271201249e24585ef0f4a01f433d8677124e1a8438191031ac236342978255078e3012493c6d1015a06ac0d28d5c8f4b34bc6cf8dff01020144307c0e70139099e352910704ce122c2f7860f0f4a1a8438189271b6201848814927925e174449389ed199524be4978cd113db440c413c52f1ac1099e03e86a5216a441c6b78dab1bfa0184881849103561c0c35086d1015a03841338df88d4b12748b34267a16a441c6b7849522ce37f424881ab1b7202b20aec1b9220e028c05486790cee18dc31785c502ba209c040826704f609f44f686a50c46039c8b790af0bde29b46cd50afa32644ec665860f0f4a1a8438191031ac214ac6d549ed84fa09ec03e913b0cf619dc309918305760af41328c1b199627b430280e7215e02b40b28d5f04aa0f1a857c08122761b44350870322063634536c051013927b603e913b1b5a37cc6b89103091e44f438146a5a2d233c2133c82702ba01f4054913b0c5e18dc2e281b9220e028c33c867704ce35840ec91030dfe1c0434c869d0e3e1c3413585ef1ade45bc3118d7101c2184c8b642678cf20574133882700fa1a94054913b0c5e18dc2e280a30cee29b431190af234a27b43098dad03b2440c380869d0e1a17f413549ed810206e488389ed19e233345e2809522fe182c8a38467019244e28d2c07d1bf2464c6d580e10c2607648978ccd02ca2f12536c15d04ce209c03e86a5015244ec31786370b8a06e488380a301ce45bc8d290af1b56076488187010d3a1c3413585fd13da45fc53651a58cf619e4131829f0c22095c53690af8bde14ac6654a6d9b56344488180d9215d099e413815d00fa02a431786370b8a06e488380a30cf219dc52d8a2514d629b413385ef0c16188c8b78dab1ade05948d1d12f1b7303746c2482782ba01f4054913b0c5e18dc2e281b9220e028c33d9121032e46848d1827f01a636e40648826a34701f46908d1b1a3a440c06e819f2215209e4138a5b144a29ac4a185ef02c6119c6b751a188fa464c8cfc08708cd29b653585fd14d936e652d8a2514d617f489c415d815244ec051815d22fa36846dd8d07091e03646dc8d232316452a8cec19f02fe02b4047918d8d9a1f1c3604db9a33a0574054917d1a0e36ec040918d0856109c6df8db901ce014c04e519d82ba02a48be8d071b7644848c6918b885a37028bec085056209d48c5912082bb06e433d867702ba0ac41cf83a306760f1a0aec6a5015244ec31786370b8a06e488380a30cf619e48a48da11ac636ec247917d01d645fc0ae8257053e363c0e9822b0dfe1a6438f91971a46034c14182c4a32f0204023809882bb19ec33c8257053e363c0e9822b0e061a84368918302ba17f44f5415d82ba058c05682bd14b5460e2fe8bc293db33345e2816313d945fe03380750cf6011c0248198a2fb36ec35280a90c5e18dc2e280a30cf219dc3118dbf0c26316c2148dc08d4b02a489d862f0c6e17140dc9107014619ec33c86770842460c89091090d4a348c6d08d631b76034c247914b1a0e45fc3118dbf0c2633345e28163032e27b28a5c035229a01bc11586b500221a643b184088d4b06e48839183224244248a48421015218bc31b85c50146452c8cb917d0d4a466e04391998926119a8cbc0dd01a634728a5d14b01c2034c6965183884202a431786370b8a06e488380a32306462c8a4918d232e451c8a551978d4a45be249916e8d4b464c352919581ba036468051938916123c6f846a5a2761a946d48d6d1be2440c2f787031786332c89ec6a102ca463a352d19322061c1c8a686a51a221da489e51939ac236ac2f783d11786332c204816523231dac353c0ad0d4e1b5a8a6c6ff0e0e1a6435286b50ed245328c6c0a92316020489d862f0c6e17140dc9107014636846dd8d07091e03648c680e7232203248b78dbd07a210243b187690d321a9435a870700de001411551918372441c6b1914900ce0e8c065832b092e08b46e1870303561a848c7c6d10159463633c86770c4646228c5c08103720ac413a83a305220cec1305189a28e45246b18dbb1b7e341c2478613199a2f140b29187815a1b3436886990d421ad43b3914da29a01ba8c2c7b70ecd44e60dc9107073e0e8c1d2832b05921c7c34c86cd0dfe02b41169138a30718e48c0c44b09c545fe224863909c545f6210863922961124271517b8e0e1e243b4514b80fa44ec31786370b8a19e433b86232236452c88186ff0e061a64350871f0da245b43098df31ae237fc24781ab015945b66788bc504ca0b128a5c07d1b5a35846d884850c2606ac6788bc5015a099436a8727058944ee03080631b51446e03e911b090a184c6788ccd178a0994162871f0d321b3437f80ad220644e60b28d60a23736b46f99103091e1c1c35287690812102c1e884eb1bf2126c2b1511183a209e2881c1d90455028e0548da32272440c05180cd229606e48888db322da44ec88d8dcd22f3037c6bd513d87a2102288dc04703b206e48838d650102446c38087070d3a1a9489e87691ba245de24b913f00c245bc6e5856322ce13ac8bacdc922e716ec1e8840ca23706e48a9832b223544f6040870d0ee2)) (q (ReplayFast.packedGroup 6 0x45a4574839e95db0ab40ae4ae9836a441c8b6867b0c7618bc05182e3059e0ed41d1832306a208d4576860115d146a617a839106e534ce0a281411a651f363e787cd21d9469e1778373234b1cf43e787b90cd5468e6b185ef1add43d605990f4a12b425467f517fa276368411481d304ae363a8bec1b906760e8a8b6c0fd223143ee05980b921f5458e03381b922c545a615b815ca2c70cec09b50f3a1e635040cf8d42a2b706746bc819f0342358c8838d48a2af09ac8aac0ad223a1c328a3cdbd216a36ea89ec061220a08b42dd8dbaa2431edc38151139a9234dc0a08d069b2f1edc35c4d518bde36aa15ec48b091e36ac85a8da883bb017c05691570261057615e815d015207748b146a181c202b20eec25503b91a663e7873c88730e7c1ae83a283bb10e40ae825f03ba42d46aa8d11065f05146c241dd84be018421c815d014602a433c86770c6e18bc2e286a10d32366c6cc8d031aa2123c2dd8d970c463674309842b18b645342f185eb045608b46738cf503ba0cbc8424d979a063664030916f08ca347c6cb914a8d33028c21c80610152074c34c8d1104ce464c6f880d904564534874c42d1bf51a66051815d08721a8434c85bb21d11a660518d5103a602a431786370b8a0184115869921d3343c857c1451b05354606c80d3228e45bc67c4699891e1bfc34c871f010e35448cc80a30cf219dc3118d130c260b148b6827b2212341a6a8d14d085605148cd8d868d4301846aa8d4519fa354c0e980d9091e16ec115914d0856109c6ab84651aa11a7606383a28873028c21c9113224217bc8748439057a122c03f80a30d42068434e827d215d44b660d860122b142be12a8d748d3b0764030826b0e161c3434c869d0e3e1c0489682c08d43018405686cd0da21a64350871f0e06440c8579104a25f439c3355121a1d210e489091091af2051412f8d06a24310e433d86792242095414f5121a242020413d90e908720af4245807f01460ac413c802d03a24464879912f2227037406c90ff84be3402879c1a1034e3572874c439057a122c03f815d014643a46a48085056209d413c827b005a07446a1911901ba35040cf912ea1d301fc2f781d904be095467e8d4501b209f4536826b0c0236e6386915b058910e6054815d22c50af60548da501520af46bb42c3a1d219aa15ec0a902ba351c12f81451a0905760548db902b9099e6d585bb1be105760ae81b9220e02a48a48267087216d415e8dab0c0e0b0a480c7c90d851db687f82c4858702a4051876d0c020b0a3b6c0e101a636b48b78d20858702a485a8da9091e44ec05186790cee0b0c162871f0d321db452e8cd122421aa68b78622858709f46c682551b490af605481b9220e057421c85b504ce452405182c3216a0af413e8d9b04aa375a161c5bb03b201840518df10d52181c135870b0e1a1a6434e871f0e024414195839b074a0b0c160861301a637cc8b78d288d5316ec05186790cee09f413f8d991a52095c8b786231be6451c24286130c0e07640308cd11792444c0b28699015a1c7c36882c90d420e94381839b065644122dacd611ade16ec85a8d6c8873099c0dc91072292057405180a90cf219dc2f784391ac216ec6b686a51ae616d413d827d04fe357c68d80510c02183c3118cd10a8e15ec670460f8102183a2dac1d900c21aa221cc2670372057405180a9070a10e488391490bde24046d886a51b5216d42f7852b0cf619e487981f104fa0a7c52e4901891616cc33c86770c7206ac297860119a2188c4808da90aba138a480c90107a211843b8869d0d9e02b406e8d768edb1b34385826b04da07540b28d8d015a095c06c8d048873099c2f781b9220e45240ae80a3070a16dc21c876d04fa14ac87951138d9a1c2c056816504dd1ace35987cd0d1143ce3008cd10bce17746698cc50b4243b483d878e8f4b37cc3528dfe8f2334a43528d2e8edb076403085ef0d5309ac385870d0d321a7438f8701220a0cac1cd83a50c020b0a2dcc62d22261e3a21cc15d0b7616dc2dc82670bde122c0dc91072292028c33d86790cee06ac297860119a2188c2f385dd0bd212846698cc5188e43cc06c843914ba0a7c3d282551a1510e631c827d0b421e44354876d087244e61f184e2a1e70764897827d2109099e0dc91072292057405180a91b42358c03085bb1b7642d435290f31b7a370c24581ab0a5e02b436686cf0da21a6434e86a10e3e1dc43818267045242be195839b074a180416442678b7636ec85a8dbd09160044303846082bb06e488380a30152057485a86a504ce36e46d08dc31ac636f4248807f21e601840dc86a51b8606ac85780ad22021b441d286a107361c0c195822ca1e703746bc50af83721a946e1852f035601fc030910704f642bc05680cd01c203640698dbf1a0e348c8cb844522fd42be13d807f00c21b3c368869d0d421b943b88703045a08ac195800d002243dc1d1816908ba02ec0bd808b013e348a6dcc085056209d48be87a5837219ec33c867704ae097c14f82b121e5099e0dc815d0d4a441c05180a904ce0af42f78a6d1ac21e946d84a6d80fa01840ec910313db09ac497c701124f1f2438647a58152028c0ae81b904ce0af42f7848b04c601f433d8679035614bc4808a5d053e095412b87a5015a1b443508da50e06440a3d2c0d91a150af603e81b90d4a) (ReplayFast.packedGroup 6 0x1d3c3c486eaa40f463405652058d9e02b2287c0ad096e143c36652039b660db46e35201810a079a6c4d1e9075d0a26042828904ed35666c48d58a3ff06d48fec2ad073d47ee03e8268a3bb477405651f9a1de03f40cd51f787120ea28fac2a904f147ce3e8873f8f961cfa8f8c7a70e2134ce87780fd236234cc698814b1a8547be3bc87510d9547b604691eb8e261e2436451e98f7a1d5a353c6a70ef1079e0f382af04f1479e389801323cb1e2435151e3a36206dc8f0c6871ab543f687e81cea3bb1e9c3694d899b12350c0a88cfc9b1305240a38d009ab335646c481451a29473e1da839a8f7b1efc3de51278daa02b2540cd692362353a3ead1b11acd1df63be878d0fa91d4e09f830e88730bbc18740a3814610e454091270ea6473c6bf51d38492374a8e7d1b11a9e05148dccdd304be34328becd95226f08ec6e9482984f236da3a9d1b10cf619dc3a991cf105219ec31d862f0cf20d541a78233226e08ec1ae829f23691d4e414867b0c7618bc33c83a5236a42ac1aa834f046644dc3a95127950235a48be91d321570e9489391b88e171c2c85582c0a3a719dc33d8439150235a48be91cf8786470a8bed17d018a10e46b28a811ad2028c31d862f046635841a6835500c20d746ae81a3074e037444e91010d0e123c6b986a51ad9472608684e4a36b289c1c48a3093db27b4882517d950210e4051917d236a35828becd69105219ec33b913722fa4724513838914620d741df51c98cf619e48e4517d9ad219ec33c917d23930a7c11d8d66a387449c5bd517da2fa289a8dac439150219ec33b8225078646d2414c67b0cf2021404082a3105146d66ae8a811ac2018421c8d651ad2028c0d183a701ba2dec44e82c122020e4439187b70e0618341164a8188722a048b48d648ea708ec14f4439814618ec317875315da46d48d891cf036a10e41cf835105aa0b8c11a91bd94de180453551b581461d4c8da839b076a359a8dac0a30ea646d416a82e3221229bc6b182451ac2180453651b581461d4c576863b0c5e0e7c0dc91b504b60d428dacaed073e06e46a08d5d048646f2574c24506a11d4e574863b0c5e1d4c6b491b505aa449c12d91c8a37f096c1a651b58ea635a4574863b0c5e0e241c88a3114260d748e4517d8722284a893c39107122c523a9c25b224d1cf61d487530e79449e8d88ae90c7618bc1a7912705aa45f450951278c7618bc1a78ae9224e2c548bec3911ba5449e57483891ba52ba631d862f144e0b541658b7b15d247148d8825b069e46fa574c39f036a2ba2051c63b0c5e028c89391b515da45f48d891cf036a10e41cf835105c608d48ddcbc90c022f0a8bed1b5224e2ba66b38d5d15da09648be8ae8a36b449c05191b5238946e61c68b00a36b18ec31791b104b60d3c58091c323762dea893c0a30c7618bc89391b52362474c8ee8dc723c246e45bd51e18cf619dc1e151dd8cf619dc8ee83c316f5477e873830ca3bb474c8d8863b0c5e47748dcc38d23722c028eec27b235a46c46a78db704fa09fc6ca8d2704a646bc69d8d0ca3a746c433d863b0c5e19dc1df834f16f646fe58091bb871a374a8dacd671aca028c445827b236a02d48dd8d5f04fa0a0c6b18d1b04ee006c04e51bb8146449c6b291b5111609ec11d91d3056946d6051888b04f609d46b1827d04aa357a893c27b22122bb45408d631ace45f48dd8d5d15d346f46a04a8195da06d489340a38c7618bc5408ae9236a46c48e7916906a2091405151b595d2359a5b5c6510a921a22574ca8115da09ec884843922fa06d46ae8d41237e358a540cb6b1502371c12d8b6b1ba52a068da8b6b1ad209ec8d68db715021cf43e7872904fa2ba48e3c2ef061946d65b591b5238d47466e9823b0482365413e8dc6a36b0cac8e7827b235a36dc6e991d104fa371c12c91b51a19476e8cf8de2a3b3353c8ebc1451afd47562458de2a35b020c8d651d19ba6020c13d8d9504a609346868dc723a2349c13f8db723a7078413b51d1a362353c8d78d3b828234ea8e7caed239b06d41d151c786562dac13d8d6922122bb41d18d63037235046ae8d67237f46ec8dec14519fd2dae1c88b6aa35b09dc13a802d018a43ba5b5d1bd070a2a0439e87cf0f7209ec33d863b0c5e19dc1c48b6b238e020c8d8834f162a0efc16782751b6946ae0e8827696d72dac1ae83612166308a5b5cb1506d22dac859c6470cd52a0631d862f235a0e148de837705ea0bbc8e391b107122a048df823b23560d5458a4a818c7618bc8e691ab21660d3c54051cd8cf618ec5518b1506b20c828e3c27b1ac6021413b82750036078405a82a91abe3594141809d1a3546f68de91c7239709546b351c9848a0d328e3cd5f04fa35948e2c25b1acd46f61c891bca38719ec33b83c0a38309341e151bd870a0e248de51bfa36219ec31d862f0cee46fa8ded1b10cf618ec3178677237a46fe1a783c1162946f68d8867b0cee46f458a825b078546f631d862f237309241aa51ad86e60dd417a82ef15d346b48dc8ae919fe359c8ddc25904a6359413e8d5ea37335a468691b11a9e46e469391af1a7604fc6bf51b9850209fc6ca824f1b8d46b68d691b79ad246d66bf91b1236705146a751b18366441a8d7c08301fa06340bb51ad95da2ba48d6839f037235040a28d5ca35b359c8d5c35d06c62a02574caed036a))) (q (q (ReplayFast.packedGroup 6 0xec213806e8daf1b5c056450f8ade143a6cad1331bb9116e1b6800f002205b422d826e83bf077c3a582491b89360602e918683bf36543a580a91afe077c3a59201015236548eb9149033a017433d8677243a02b43688d5d1af20f0c3db836d16f61d9c2f78d8083bf01748eb874b1b2a02a49008d7f229206740ef8d790bde487405686d10f6e1d9c6c0d21d018e02e402e86071b0a42d42358d8307920f5420484271b011a1629b816683bf45240518d79033a0db434281df0e1a1f24367921d015946d685a8dfc83bf09bc13681df03aa0aec5e485e70bba2f2c8428bbea2fb14ac5d7512d89ea07726cac74b015236541d391d29b2b36543a580a90cee19ec1e191b5225a475c3a592012292067402e8605220144b63a59201225a36dc13e917ca25b0aec3a585fd238608d489651b58cee19ec3a58d9501520f0c90091b523a22df461082651b6e1a1c6e181bb028a35228e8d201074e47446db51b58e9648046ca80a90cee19ec1e191d7033a01748da9149058e182c61051b5818e0e9c8da848b23b546d68eb874b240245240ce805d0ed936563a592010cf619dc33c8d9501520f0c8da823f053d46d630891d70e9648048a4819d00ba05140a892231b8246d413e91e2a44737a40dd8d4ea36b0e9c8da860b058d485e36680aca3c71d2c8f181bb1b3e08ec6ee51e3828a351411d8d4ca26f0e9c1b68a189b2b124430891d70e9648048a4819d00ba02a40568d950d9a1f1c38f9227226d3656056876d0d9a1f1c38f92271b6e09f46ca507383b24912414d0b51bc11d2e90b907303721d2c8eb88291b6237a46b991e31b860db4911848b091e45868b08dfca447478c6e181d923ae35cc03d819d018e02e402e80ad0d9e1b443e487b70e1a1d9c13785ef1bfa42d42358df707920f542dd92231bdd478e8eb8d7300f6067406380c5017e02e402e8279006207440f0846b1b3e37f401c848b248a02b42d985bb0d9a37dc3e3923a9053485c83981b9245a478c91e882924931a1c6d34829a49206e43438828a49312440ce805d00f602b436687c70e3e06e49228687018a02e46db8dc704ea09ec30082c4a47b41cc0dc91d70d0e35a28f1c6770cf641cc0dc922d078612448eb819d00fa478c6b08d691aba35940ec83a7247948b6248921723ae067406380b900ba48b40518d61249245246b191a3015a17bc85a846b0da216d46b683c907aa1edc6b58767244549268eb819d018e031405f80b900ba09e4145803103a2346c03c8035015a491436685b30b761f1c6b6923b8d6a48ea916d073037248b43438d7ea45b124490b819d00ba01ec05691e30d9a1f1c360907303721a1c03d80c5017236dc13a828b04f648b469351e38922485c0ce805d00f602b436787c90ee21b9483981b9018e02e423391e2a47316ec88151e380f612440ce92150d0e378c29785ef23c5485690a8d7ea44b17bc5d75217a0e606e43a591d7018a035c06c80cf01b635746bf8d8b1af634746c3828b22de35e490acd8506da17bc2978baea0e71d2c91c91d7033a031405c805d1a82351c6ad807b20e648549128d4904f200c4924924501b2033c90b8d4aa493031c05f862f0c7216cc2dd8d530a16107a922d10b0455489691c874b1ab648548eb8d4100f6067402e92251aaa14bc2f78d4301ae02b436787c90dca1dc48f1c461001e06040b4474ba47206ec0de8d4f1a861d2c6a683a704b6352a3a5d2390376351c83991d71a8201ec0de8d4f1a86035c31d862f06aa067402e874b045649146a585bb1aa642d46aa848b015a1b3436787c70f921b0438691e31a920db4923c5ef04dd491683991d71a8201ec6a7819d0cf619dc15b83c32386182491e5073818a02e40e881d904f235223a5c05d247206ec0de8d4f23ae35046a38d4301ae1d2c03d863b0c5e0d540ce867b0cee1c1c37f87890f8e1b5438f924524220f0c1649073238549160dd92391a86035c8eb8d4100f6351c0de8d4f033a017438387890daa02b438187b70e1e1b248f18d4903b20db4305826ea3c7475c0dd8d4100f6350c06b80c5017209d4145827b245a34623a5c07b033a031c06280b923c61c1c38187890f6e1b543a580ad07260db46a48279006211ac921c48b1aa94876245848f2439490613d8274a47f17bc6db523d80ba036405686cd0da21f1c3db871f0e060b2411586110bf616cc896523b8832108403747b38f961ecc3165239824e01b46ac523783b20db413d8268a43f0e3490f4b0d961a0e445b952358da602b2919c36d072520a606280b903a2076441452318866379a917c4eb0aca1562916c03502fe0232475c62f0cee18e403e807900fe35e46918dbd228e42d48b784f50a2216046df856f11d548ae2f78dfca45305146bb5227874e0b22912c0c70172119a911c427081148862b784b6a3c7031405c9105045244446a451d7a3c606dc8eb81451b15475e34391d6904f209c11651d7836a475a90fc38915f148766c290b51b051d363d3874ca3c746c40da91e31a9d486e6aa92198bde352290bc28b1a314856244848d1aaa42d46a95213891202b2908cdc7065a352a373c2ad23991b6e36d86e6a23b004c056911d0d35483e3c48712a41b0cec8e7428983c20a223a7c1a900f61d3a3b0c7b70ec1482e0f082a2a41303ec8b1476b8ea21daa145c081051609d23a7c39302ce) (ReplayFast.packedGroup 6 0x11540b286c50b7649f46d146c5a3062f1222ac07b00ba11546e586c38c261db2233c05d00da36cc6d085bb2311058619781612402493c6db4161865e35d424d849d08fa032405e807b03be017431b862f0b8a119c36286c302c20a2c6d0927f22b646420b0c161033e3472361c4710d851b166de82671bc609d48c1839f05ba2f12361cb9b0c0e2e62233c32f1aea11f4064807b03be05940b186c308ce05841458db7073e0ed46da41619aea126c23e81611a451b0e6ba849b08fa05846de4467806a0f44238808f0d8a1b0c3db87c90ece1dd4917432f9aea077c31d862f070a0cbc06680d701b2033c06d8d7b1bda0db468e808108ce366493d919f1b0a360c6bb86a506aa350c944c32d0bde2c026ccc497093a37ca233c32f01ae033c68e808101b235ec6f6836d019a077c6cc927b08ce37ea93dc0690556032a6cccd75093636626fdc3fb0c6e18bc2e28d851aee17bc93c46859bf217bc3424ded9af20a2c68e4d2d9a5a0a2c6df4d99865e036c6ba84970a5637e2342c3fb0c6e18bc93d8dac865f35d4943832e88a710b42138dec865f35d40ef86851bf60cbc6cc868506da114c22c8b9a9bf7121c6c281511bf51a166ba81df0d0a14ac197cdf10d4a0cbc6aa5199835201ec8cc46859b3201ec0d4805d015a1b443db87670d9e1f241b68d7503be14ac944856309d643a420386e500f6003c342528980f606a402e80ad0a564a2436687c70ee635d424b8df9085609146e586130a6a12ca946c05d000e01ba945c565096d4a261fd8d9900f606a402e852b1b5641ce1339072a45f01742158407245e12c26cccd751b324a1e04392678936119a6cccd7503be36648c9848b0d4a0cbc9214d99835235d403d81df00ba02b436686d10f8e1edc3b987671b3248046de918b1b761a946e0518ba40201741e8918b092e09146df8db30c2610ac25b922f080d462e0ef805d0ac613ac8c584069b3301ec0d48d7503be4a046cc92290a5637c4352849d24ce3552914c1df1b521a949148d46a50b373c0a48d4a9b33021403d81a900ba02b436887b70e061d9c0ef83fb08aa36ac133822b045a0744008832b065a09e42068d55018213ac09e445580f6017405686d10f6e1d9c0ef83d108aa3634064856309d636642034d8d810a1b343e386b500ba09e40f08d8d007201bc6ccc42d1b5d11561e8808500ba02b436887b70ece077c2dd840d09d6158c064827903a249120b0c08500f601740568d7503be0aa4144828b04ea09e413d802303a2058468f84551be1347e33b849d0abe032c076858288ab1b3c3e4869b0d9a1f1c360807b00ba3664694803908a9058603d805d015a1b3c3e4869b0d9a1f1c3608d1f00724a0c6d58d2107a20582941c05d1bdd347e36787c90d361b343e386c100f601746cd8d1f07a200d40b0c16101194a0603d81a900ba02b436887b70ece077c6de8da124fe36ec352849d24ce352293fc1df00ba0f442dd840d24b613ac6df9277892e158a933c56301ee0cb4930c4eb03b937066e081491a91466607b832d03b935d62949261216a37dc9338d751b0237a493a8d959b2a123c03d805d03b237be2dd92449b0335d403d81a906da36026bac0cf01b635d26c0cdef216a37dc247808724ee37446c0927d233237fa93ec6770cf2128430986230c0e2f2293bd0b51bde37dc247805d015a1b443db87670e0609146fb848f03be017431b862f1b6217140ec85bb045e221c205832b065a13ac09e8d5aa4cf14a493090b51bee123c043807b1b86079c6d885bb24ce49dc6f481a924f9499e2948dc324c2036493382a91ba149f66f790b51b0237da6f7d0b51bee109c2158def08ca37fa93dc5c524f316ec5e1428b85520a2a6cacdb11b2a02a292cc1df055a49641cf527780f6077c02e808503ce0ac46d882790746074419582290e0e1e2436a80ad24eb067c6c54455a4ca023422a816182c2004a939d22d1b0d49c66f0839f076a3752937c1df24d3369c934839ea4db0cac1d1522d810e124c076922d08d549ae20383c908d149a61da8da4a4cf021c0ef80cd01b2033c06d874b04f2008c06584931b9a0a2c6965265806a0242931c5bb1b014986294852b1bf9497e16490ad2209496e23f805d07a2496a92ec05d24b710ac2045259876a377211cc05d04f2078411c8d9ea4af0b4c1da90f8a42b021413c80232429495669582a3226f09fc89b52158cf619e4042827504f2032c0f09214a4a7101c91dc4eb027148b601280caa42b039c15351d78b66491211cc0ad007248ea0efd1d703be033c06d82391a3635c48b7922ca3cf492c6db4d759a5e45bc6ff474b9b86348c6df852f22de36f211cc1df01b2035c3a58d7b047244cc6be423983be035c0678d1d01b6361c8b78d850e9648046bc85ef1afe08e41b68baf08aa2e6a11cc1df01ae033c68e80db1b0e45bc6c2874b240235e42f780d91af6475c8a48d7f242a0db46c581bb1a8603dc8f382391ae9479e02e803903aa479c137525186da05b222dcd4f1aaa116c8f1524fa26636d2915c687245549362459146a30f11ac8c383d51bbd47868a4924d02da03dc8f0524d86da492e3438dc2a47b02b491dc6cd0f8e1ad40374d379af205f469b41df8e9609140ef51d182f64742916c74b2402475c911d1a30145478e2f78460a3a302cc05c809aa30f1b343e386b500ba)) (q (ReplayFast.packedGroup 6 0x1ac0ef86871bfe370c076832e85bf057c0ef86370c5e171423185bb11f6332c5d6836d0d0e17f46e182df1999058604e816108c6125422ec6871bfd058631b862f07f6171469481a900f6017405686d10f6e1c0c06480bd02be16ec5d6836d07221a1c6e19111045d0276242809d1b4e05840af81df08ba158c2af84eb0aca379c31b862f07f610ac11c85bb0b8a1d8c66587c70bfa1dcc25b445d82be01ec24e849b1bc2378c2dd83d124b638043b2840b8f921dc204ec48502c212840ef8677013a160c2af432f810a0aa4065423980ba10ac197409d835205840af807b00ba127424d80ad0d9a1b3c36887c70f921edc3b987710ece02746d48dab07a21184917409d80f606a402e80ad0d9e1f243b8870d0d9a1f1c360849b093a032405e815f047210ac6f8809d08be11742f78007081508e603d81a900ba02b436787c90ee21c3436687c70d6a127424d815f047237c404e928d08b908e603d81a924c505860af807b00ba058411c8d3708da37a46d38de1035601ac85a8de3015a1b3436787c70f921ad43b88e0107920044946842123ad34de241847f22c111b611c816108c634a485a807b0352017405686cf0f921dc40af846d23b237ac69b51d9884201ac03d81a900ba0f2400891d7a3ae1062236d0b50d9e1f243b8815f00f611b46f590b51a6f1b3c3e4877102be01ec69b42df85520b7a8adc05d015a1b343e386b500de001492242df810a09d416f80ca847305840af807b00ba02f4064847d047237a46f081ab216a378c05686cd0d9e1f1c3e486c10ee23804003915b1b6e11be2f7846f08bd456e14582751a4e09ec23880909c03478c22e8db708e20a2c6934deba3c61a1c6fe4d378d0e37f46e1845d051611c4697423982c2017423e807b035202b42318239086a1a1c7004d298d0e36c211cd0b50d9e1f243b8846d0d0e06a423e80c9017a057c03d82391bfa478c6e1446d8d9a1f1c35a928c88c71a1c6fb440b9b760a2c13a8d2904f6024204ec0b7017a01ec23684711bd634a414580531b7648dc04e416182be01ec02e86370c5e0fec240842b02c217142058de91b4e06ac2dd80ad19961b3436885fd0f8e1edc3b98767096e1524197440b82c2120403d805d0352102c0564461a3c611c46d0828b1a41102e02e848108560fec36887b70ece0cbc36787c90ee21b9436687c70ee606a431786370b8a467c25086770b0210ac24083fb02be01ec205925d04ce16ec2308db11aee17ec910440b82be01ec00783d1080a05a46c281c719790cbe1fd840708160f241e8846282c310ac24083fb02be01ec02e86370c5e05846f48da7035617142dd80ad19961b3436885fd0f8e1edc3b98767096e15242054161885612041fd84a100f601740d4849f015a1b3c3e486e5065e13ac0b08d369aeb00bc23441618186057c0ef8161027134de03d81a900ba02b436787c90dca032405e815f02b6478411c827909ea07449418d46865f1b443db8767017a10ac240805d24d505860d480c9017a01ec01680ef01f609e40b6816906da34da0afc1df1aea0cbc0af80cd01ae036406780db1afe35ec68e82ad073e02046c383b5092e456a0afc15f02c202a48ec416182be077c03682ab23b20e8c1a18d5882bf47640ae91d902be35d40ef81610ac618ec31782ad073e0e8c1da83510a0a37d66c181511be9425e84b855ea3b3057c6ba81df065e379e6f086a523b1057e197815f24d202a46f381511afd49a60af8161065e35d403d805d091e36bc3b387b70da202b40cf815d1afd057e122815ea237056c0cf90f31afe42661a183a29bf716cc84c415f82c20cbc6ba807b03be0174247911b1b5e1d9c3db86d1015a067c0af8d851afe0ab4939415f82c2123c03d805d1aea36bc3b387b70da202b40af8165033e1d8c3e386c102b619ec2288dfb1bda022401a808f08ae065c4c34daf891e0fec0ef856309d601746d783c907a2493c13390e90815493e043846aa2b743e40654daf891e077c2b184eb00ba101c206842d0b7636ba88dc161091e35d40ef856309d601ec02e842b2236493c8ad85bb015a067c6bb515b80ba05846ba81df0ac613ac2af856507f610ac88d924f091e18bc31b85c500f6456c24791832133102c84c84b6a49f123c1fd86d10f6e1d9c203840b0792118e2318266a23710ac1fd8161091e18bc31b85c51aea077c2af85650ac613ac03d805d07a2101c3b187670f8e1edc3b986d1096e446c8adc1650159446e30886010d8905861978d75093a05846f0815d03be03241978d75093a49c40b0c32f1aea125c0b08de502ba077c064832f1aea125c0b08de5073e0ed46ec4161865e35d424d915b02c202a42958de282c335d424b86770cf2456c31181610856126c24e847d00f6056c02e86370c5e171488d85ef231202b40b291baa237077c02e8dcb04ce446a8c4c6d10f6e1d9c36687c70ee610ac02e83d124b6101c2dd84eb1b461564309928aa2b709141978d7502c2126c06481df22b646246f1839f076a375a8c4cd750c5e127431b85c5065e03240ef85ef178616ec934515b865e35d40b0849b08fa032403d81df00ba059405686d10f6e1d9c381926f03b216ec92d822f24da378a0b0c32f02c2456c90080a91b6d456e6ba84970cee19e40b086230856126c24e847d019202f40ad86370c5e1714233827504f6) (q (ReplayFast.packedGroup 6 0x3bc00780f7080e48ec6a5432f894202740af86770cf20cbc90080a90c4620a447d81a902c236dc24d861314b7378c2f78cd091f7057c04e832f240202a425bc4a10cee19e43118829085601ec02e80ad0d9a1f1c3b98613096e14e42594829a4062ebc413c5fd176111566e884f51a95026e0bd809a865f10ac1fd84a1013a057c31b862f0cee19e431185c508aa06a43628613065e371a362ccd108cf181c666432f80ba368c19785bb2299115604e815d013a115403d805d015a0fec31786370b8a128433b86790c4610ac41384671b62369c24d836d2312099c3624827a492119e03d926288ab027406480bd02b61284215846704ea09e413d803107f611a422a849e88cf0fec31786370b8a19dc33c862308cd0cbe0ef80c907460cac05e91531b4502760af81df013a01a4155832f08fa1214245840b01da032c30589068817467c6fc432f813a0aac0ef8827065e0274155920100d2057c0ad81df0cf6102c47d83a3068620a46e08a5b01da48b40658081120e065c2f787fb1b0a05fc695482994b612544144a5b9b0e05146ab48fb88160cbc04e82ab240201a40af81df0ec623ec3438d9491f73794076922d1b52032a3b1cd9908be118e3438d3688bf379424a8de088170274155920100f6077c23183a30656102c47d80f70ec6117c93085628817118c04e81df05560e8c195832f2402057c03d805d11f61d8c22f8497093636fc2058df891f7118c04e81df05560e8c1a1832f2402057c03d805d1aae35249168d55081702b43d2840b0d9d1d8e03d80f72259118e197809d055648040af807b03be01743b180ad0d9e1f243b888fb0d0e296c47f919f08c61e948744763865e01ec02e8dd5015a1d8c6f284971bd11d8e36787c90ee20cbc04e920102be01ec3b188ff092e126c3d28df89bab0cbc04e82ab2402057c03d81df00ba02b436787c90ee21a1c47dcdb71bca48b43d28de2865f027415581df065e209e0d4911a88df14342b1432f865e02740ef82ab104d0cbe197809d055601a40af81df11f611bc6ca8de91bc242d468f8da988c2378a6cac2ab240201a40af81df1a6e158c8cf8d8106da2ebc43d85ef1a3e37c26c0cdbb0a0a370269bcdf71b8642d41b692251bf911be03d805d013a23ec05686cf0f921dc4900815f0d0e11ba47dc32f013a48040af807b00ba10ac47d80ad0d9e1f243b88a5b1b6e1e948ed4a5b8da21edc3b386cf0f921dc4372809d2402057c03d81df00ba23fc2b184eb233e101c231800f24a123fe0af807b1b8636043d28dfc91f70cbc04e920102be01ec02e80ad0d9e1f243b886871b6e1e946f18087230d0cbe04e82ab03be0cbc413c3a322660d0c4134829a15e354a413d1511a991e961e891e288bf36546e1432f865e117c0d48161093a378222fc32f013a48040af807b00ba02b436787c90ee2117c237cdb71bc242d42378de288bf0274900832f02be1a1c22f836d175e17bc3038bad0b8637dc24d8df088bf370c24e8dba865f027422f81a9065d117e0af807b00ba02b422f86cf0f921dc43d28de90936378c1e88e008f4b027403d805d015a1b3c3e486e50d9a1f1c35a845f0856057c3b1836d02da000c0374763a402370c24d84638da21edc3b386cd0f8e1dcc900918b1b79117e04e8687065f09046e94161835206ac6f4409d83be18ec317809d055a0e7c1d183b506a2058419782ad0922123c24587a5245a464c3528dfc865f11f42508481212e34da0b0c09d055a077c1cf83b521f2057c197816108be36b4076922d019636ac04289070bde368222fc09d02be0cbc0b082ad03be0e7c1da90f908be37546ec90b501da375c0658085120e17bc6da445f82c20cbc04e82ad03be0e7c1da90f902be18dc31783fb0b8a16ec6ec88ff01da032a0b0c32f013a0ab40ef839f02be19dc25090970b0205846bb8db10ade32fc47b92570bfa33020b0c16108c50cbe22f832f033e058424b8d86865f117c04e82ad03be0e7c1da832f1baa12546ec445f817a027415681df073e0ed487c845f0ec6067c0b08d1f1b051d8e22f809d017a0ab40ef839f076a369415681df073e0ed487c84631a3e3752231c46d0942077c15683a3065619dc2c0846324b111b60ef82ad073e0ed46be446380f601740af856f197e181c16f445f813a077c156839f076a0cbc0cf8d7c865f027415681df073e0ed46d281df013a0ab41d1832b00f601742dd82df904e02b20b0c1ab24e902760af81df013a05846f280ed05be11f48ea832f10510b7e04e81611bca03b40af81df05be37a46bf8497065e378435291b285bf02740b08de501da057c03d81df00ba06ac16f80ad0d9e1f243728771065e378403590b51bc6118406582a91b6e17bc8f1845f001e14f40b44461810a48fc483432f9b4e18dc31783fb0b76171447d88ff19962eb406585fd055233346db82cd04ca296a16fc09d02c237946d3815f0c6e18bc24a8de10b8a16ec66585fd0c3e33320b0c15f03be18ec317816105be468485a86a506aa490c15e832d0c162d3216fc491091e122c8da846282c3058404e82df035201ec02e81df015a1b443db87671b5e01b46fa86a51ab10b7e0af86370c5e02f40648497093a126c6cc8dad1bf217142dd8ccb175a17bc1c485fd2502300c66682dd04e90586694809d02c2057c16f90b5065e0db49158bae865f) (ReplayFast.packedGroup 6 0x16ec6a848ff81b611f40af845f88be355224fc3fb017a077c0bc802f094211a424f48798b763682413c00f0146209c90091a309361dc2413c00f0856036c23e80a31ac216ec41391a31053126c3d24827801e0174145914b1a351e9600787718d0e35ca3b1c17901fa34ea205c08302ea05e401080fd0816032a25bcd6d236205e46a980fd08db050469e445f828234fa205c0e503350eb6203833da23e1ad2168c00f03be35b46dd916502f106c60d681b11ab646c46b9415f80ba01fc8c8925a801f003c06b80d91af6057c00780d708d9057e00780d901ae35ec122845f03be057c00780d9019e036c19e80d7019a102c693808122de378c2f7890308c6125406582cb05a20b3c52e8cd1180a0eb43ad875d0f5e41c2231cda70c6e18bc2e28de10b76332a230c7af0eba1d6c1d7440b83be003c066815f08be0db443d887901b60364067833d08c2032c31d862f081511865d786370c5e12542e2882888bf003c06c916b001e033c06b8dec88170b3c8df82c8867b37346f28d2d06da1a1c5d78dff0bde37e424d840a813b03648b5400f813a0574007423980ba497a007c00f02be08e419e836d0c162eba22dc3a716e50cf600791d5216a4682164d21f161908e6007809d02be077c33d863b0c5e19dc248913f091e122c926808503ce45848d083c3243a42d435283551bc602a61d38b0c801f02740ae82390152057c03d81df00ba12dc1649201015a1b3c3e486e50e1a1dc419e845f08b637946f090b51bc611842f791e3001e00440b4826b02f609ec13f8d2701ce027a22dc763096e01ec1b68baf02da03dc8cf845b0d0e17bc69b86a51be1117e19e80a9096e01ec02e80ad0d9e1f243b8815f08be37943d2919b1bc5117e19e84b700f6017404e82c9240202b436887b70ece1b3c3e487710dca057c0ef836d175e05b4007846308be1a1c30388ff081a170e275856288c72ebc33b86790c46209a19ec0a9059248040af8db71b7e36d419e87631b76118c03484430b861072231c15f1b02118a19ecbad059248046db84b7013a057c0ef867b0cee0cf490f83c316190cf6900807b06560cf48f38d490ac603dc9304bad859248040548dbf1b6e12dc03d805d015a1b3c3e4877108bf125c34388fe859302a425b823902be01ec02e80ad0d9a1b3c36887c70f921edc38f87710e060b2422f8bad1bca37846d390b51bc6440c8f185b3079a15746ef4bad82be02a4131876306da2ebc8cf8d5102be01746bf910288bf0b2405484b700f6017405686cd0f8e1ad411c809d03be2eb46f28de108be369c6db9215016a33342ae8ddf007648c40374ccd810a16cc922844303a209dc13d876d0c22131a5d6c2c9175a48a46944bad896e01ec02e80ad0d9a1f1c38f823902be33345d68d7f8c0e18046ea8bae999b0b240af914708a24a042314bad810a02b436687c70e3e0b7c922832b03a2487c13b8a5b84f60b02164c4b700f6017405686d10f6e1c0c1fd82c914b60db491c8da694b718bc31b85c502be2ebc414c60717590b26317863707f6171425b823902be01ec02e82c91b4e36dc04285bb199649140e885fd065f09dc13d876c859312dc03d805d015a1b443db8767059236841978daf1a510cbe0648d8c8593057c317863707f6171425b807b00ba02b436887b70e061b343e3871f047220a4042832f0c221db4164827b243e09dc19581d104510cbe317863707f617140af832e91f7111c263482987f644f42dd839117590cbe2dd832f199912de0d4819f1afd08e604e815d015202746e682391b9212544148dc6847302746e381a900f6017405686d10f6e1d9c05484b7240208e225bcdcd1b2a125c6d742399b6623ec2168dce8153121404e815d0942027433b86790c4602a40af81df096e370411c920114b6184c3438bb11a6e0db46c085628473370425b84a1013a19dc33c862302be077c6d48d990352069c11c81609b3312dc250809d0cee19e431180a902be01ec02e8dd91b4e296c3098d99010a16cc3b6924504f646aa6ecc07b00ba02b436687c70e3e12dc250809d0cee19e4311815f0c262ec46eac3890591370625b84a1013a19dc33c86230152057c6e092011baa296e6f08db70c2642d452d4dd5a402128404e86770cf2188c054815f1baa12742314dd59b76184c1b68bb09b8312dc250809d0cee19e4311815f1b5212740b0815f0942027433b86790c4612dc6d490b5019202f403d805d1b82378c3098cd10eda17bc13d82751b6d37060af84a1013a19dc33c86231b52127406480bd1b8209e413a81d104f634a403d805d015a1b443db870322020e341144dc18152057c2314da98c6e18bc2e28d98896f02740548dc71b9212dc414cd5703be158c2829284896f027424e8d568473459c6a740a9894202740af86370c5e19dc33c83fb0c4608e405485c51b321b146d185bb065f17f466542398942027433b86790c460cbc215815f03be017411c9201105212dc0b085630abe184c6cc84eb0aca37ea25bc2392402057c04e84b68473128404e86770cf2188c19783fb02be01ec02e86370c5e171411c80ad035236646e3423987f618bc31b85c5094219dc33c862303be1b443db8767047213ac2b18d951b33184c3624d959b8e355e3438dd091f701ec02e809d015a1b443db87670d9e1f24372826302be077c901887902da))))) (q (q (q (ReplayFast.packedGroup 6 0x8c13a827b05160a240d4845d08be097400781651a21117e076849501950596007848b1a0a01840b2445d81560214154827900460a24145827504f601ec0d4825d232644ec0078d1102ca099c22ac0ed08a7125c0654267801e093e3438d1682cb003c6898d0319f200fc23880d502c3481c04840ab8c6e18bc05592230352069c0b08de31b4e36dc6a786a50bde17146f084630b7605945e140ab801e02ac911824f04ce029c31d862f06aa0db41978dab1aaa01840ec80f7065a2c0434386071bfa08bc24e85630e0e13ac3c486df02610cbe1b6852b2449099e00780a70c5e18dc2e2824f244618ec055835506da0cbc6d58d5504ce0cb457f432f849e488c31d862f01560d5419743fb8c5e18e4237433992be0e344bb432f86da0974168c00f1a0a4a2467e424fa44618ec31780ab06aa003c6838db71b7a36846a4806101ee0cb4168924b093a158c27581310dba1e9c382824f1b1e074c11442d18c6e18bc6dd85c510f214ac5a541b188ae2bd2055c0ab0362488a0efc2cf019506c612e800f0c6e18bc6828d0d1a220db42f78baf212a1a942e292791a1d02ae0078d0704b236d2053c25d1a190276134800d03b205b46d5852f1b61003e05581df013a003c053815d0139003e15983a30672003c6b34179a3fe1b9c1da83508157077c69940a7813a003c0ef863b0c5e0ab41cf83a3076a1f541a8409d801e46dc168800f013a021c0538069240202ac93381b0815742d4043800f03be02ac0bc8d6c8157021c0ef80ab065e05e66ba8178875b184c259432f801e077c02e8d651a82452406c848f015a1b443db87671052493c1e483d51ad6109c20384eb09ea158c6b940ab801e077c02e91b11aca452406c848f015a1b443db87671052493c01783c907aa35ac2139252814f027485a800f03be017419780a7015606c424d8563249e1da427583c907aa46c46b58d6d08a600ec1d6806e865f027485a8087001e077c25b82d1013a021c0ef832f02f200bc235849f0926126c22e432f88a2003c02e8d651ac216d424780d91052493c1ea8d6b084e456c8a6800b0455027604e920108da020c0ef817901fa46c422f809d240211b404181df02f203f48d8800f01464804586409d87f60b4419791b112060b441fd832f0106077c0bc80fd2362117c16883fb065e46c431d862f06aa2eb424591ad0106077c0bc80fd013a46c422a87a500fe017405686d10f6e1c0c36687c70e3e1b0413d800f01460b1488085fb243e49141168457000a074c19680911a8a0a4468c44559a96050469c432f801e077c2368d651ade35b46b0807f09160cbc0d681b10d4a3502197c0d9010a003c051805d015a1b443db870308aa350419682df045217ec0e8832e88ab003c0ef86a50ee10fee1fd9201199a11b2205cdcb0bde36ca1fdc3fb05a2003c54091b1081606c43b4849f11fd102e1688a810106077c0bc80fd005a18bc8d883fb0c72209c23782d11502020c8d881df02f203f43d282d1150246c4478808303be05e4077809d07f6464c2058455235a09ec68f48f18c7218bc1fd85110c6e171403f8d551bfa099c27a88f09a3f0fec31786370b8a0174880876d0b76460c1c382de88ab372c9088d4b08aa01fc0ee440b950202741fd919300ba102c925807d20e5209e064882695030fec8c9800f1ade358454081a31ab92a062dd807f001e359406c805d248a074c8e58d5e920706b40d18d428ed3003c0ef862f0c7211bc0d8440b87a2121c03f808303be05e407e91b100ba02b436786d10f921edc34d870308161da43d2cd47028234d23b4c08303be05e407e80ef236201740ec8013006e34c43b1c32d2209102e04181df02f203f48d8890285a3003c0ef82d11ad22a04041876285a3077c168876924020aac205919f08d91da6168800f03be1da43d28087216a11ac6b6802f02f11e963b482d103be1e9420582a9199b020c0ef817901fa46c422f8bad8106077c0bc80fd2362003c0518b0d8bde240a3d2c00f03be35b4236806b010a0aa413a82d701951da6168800f03be01743d2856309d62c34228808708d600c401783c921de35842da848f081a1da43c4870723ea003c02e91031ac52c3616881df0f4a158c27583fb0c5e18e458691b10a192c361fd9193001e01746b08d6f08da16ec1e88289081a357c3b481d30f121c1c11547a585a2003c0ef87a5010e11ac01790ef0ee11e96168800f0146077c3d2840b055248ac925440b8cf6102a236c00f24450b46122800f05a223fc06480bd03be11b45d691b102f200b407e8279161a42d49168df2975b35c424a8d6c91ff032405e800f0146077c24b849b1ae237e40bc85ef005a09e46df446d85a203240ef846d245a1172236c00f0362032405e81df08da46c40bc802d01fa209e13c8b0c88db11f406480bd001e028c6b08d6f234601fc14582791a360744067928285a3003c41382d1036211b2168c0c9018602f400780a303be347c24d82d10bde37c2236c0c9017a077c47f91b102f200b407e8279161a42d42368d52961b003c05189030bde117a481c06d222523fe06d847d019202f400780a300ba35b485a91a31ade0a24145827500fe357c68d827b015a00e4238918d0121209e4138245093f032405e81df02f200b413c80fd2362003c051849f093623fc0d6921a91ff003c05188ff10f2) (ReplayFast.packedGroup 6 0x99413d91ad1b7902a612f80a88483004c8f2870683cf46c46a18d4b1a8a068c06e83a7220209ec13e91ad1a9102a603f815b014646c4041800f0cf618ec31786771a1a342467e805f035a0f0c8ca8d0104820e9c8d681e704f60d5488084590151090e9009219113509068d8800f1a1233f468083a7048204fc67d4241801e341c684867b0cf246bc07e8cf9054643bc13f8a2f036e149c68b40a7801e029c12082431a15093e12e8161801e342a053c00f02c2029a055c0ab0591058604d816104b219ec33b83c1013646c431d862f06aa375c16491b102b6028c055c4571a9a02ac1968da4815702ac584416182b6028c041800f1a2217bc68382a904f200b487781b7049d026e007809b02c233fc1238d6682c305848e9809a82c319dc33d82670786026c90081611b9636146de83a706da2dec2fe860716fa17445bc41618136099c33b867b0786092c900800f1a0e058468442678136003c134809b001e099c04d82432402003c1978d0684d3090c6864267848634420e8d15504dd06c60dd86a48137026c6b3800f04be33fa0b6c04d2121026e04d800f237102ae1c481b0813b12742e2409b815606a403d867b0c7618bc33b83c3013602e4062809d1b56372c6c28061074e03743438dfd03760d546aa91c3065a2bc41b6860b0bfa36f492082c6813b026c055809d037618ec31783550cee19ec1e182bc813b02ac1338d56813719dc33d80ab078606a403d800f013a34446d58dcb1b0a01841d380dd03a202143438dfd02da09a42af809b0dea1e9c3698725015a0a46302922684d311f4168416d9b96361406e807b0cf634ac0cb816d02fe03244cd855f0c16159487e41d19b9636141d3800f1a22019433b867b078619e415a8dbd08da0db404080e316f611bc06585fd092e188c5be409d8cee19ec05583c3013a07441338269052235f400790fe857b14ac1644291810a06a403d800f074e03741488d05057a102c2af809b0dea1e9c36980ad00be44ec3528d46881718dc31786770cf2125c24e86231b5a171422f429181ba0e9c04281a900f6018424580ad0d9a1f1c377829105a2026c2af42d180c20214064827504f64402148c1a900f60374030848b015a1b443db8767074e003c148856309d6466467e86a522e6343a148c085001e032424b827504f6453a04dc56501c6011c04d81ce84d315040d4807b0cf6065c0b680c90abe158c2b284eb04d235dc90e8d1d00c2034c05691990da2350c3db86a50ece45cc6c14269835201ec1d380dd052234840bf87e904d10a460d4807b00c209a40bf848b233202b468c86d10f221edc1e885bb0ece1032133c0ab0522099c16884631b150b46071804700ca19dc33d83c3074e14ac60285fd0c0e301c60185cf00e90a4633b867b0786065c14886871b150a461d386871a5e05fc295899283a319dc0d4807b1b4635ec89f80610d0e3744168840b0abe158c275858303a20a443528d4b242203dc88b8130852318bc31c8dc90a1a16ec8bb917b0455074604281d103a609dc1488d9084570184115440b80c235ec04280c9092e127413c8dcd1b92074406f8dee85a301840d4807b1a4a034405686d10f6e1d9c0b680c90ac613ac8cc8d4b0d4a45d20b6c0850cf619e48918274813b19dc33d80ab078606a403d86370c5e19e415a840b013a1124032845b0102038c0658497093a188c89d85c508d60db422e82d10d9e1f24372870d248e0034295816c88d735e46df83a708bf184c8ac445b815619dc33d83c30816065c22d836d0cf20a8c295845e88bb1a146f9445b9b4235e46918061074e05fc22e8533132511260078d0702c311ac680409d815619dc33d83c30892058404e848882c3116c22481611a51102e205920322f912262318db088eb038424180ac88df2dcc33b8dfd0a8e15fc5ba446d9b7a372c33d867924a911ae1b683a716f62dcc22b8b6e88bb06a403d8db31a4635e40bf80d3074e09a60e7899b13261bd422c91dc813b018433b867b01560f0c0d4807b0892116c22e836d08d609a42978d8b074e03745bd8459015a1b3c3e486e50e1a027413e8d9f04a63772235cdd108c714bc134c25f04d11176023808901d6019433b867b078612840d4807b1b6635e46e1874b01ba02a424480ad06561b443db80750e0611148bf445b8cf619e4151819708b60db422e845f0a5e362c89b8d2e88bf2dcc51083a704fe347222ecd7b1a4a37440bf852f12fd116e6d98d231af2370c0bf83a70a5e264a224c00f1a0e3424680909506da116a168c47f0d4109a633d863b0c5e19dc1a683bf0591058603081a900f605841b681d905a21b3c3e4870d04d209ec0b242d185a237346c38dff01ba484a168c47f015a03848bc4165808e038c8a241618cee16046d98d791b8636fc1d3852f0ade2ffa055c0ab0172031405980c7033a05946b78d6100fe01849118289051609d42458d5f1a3609ec01f82d102c203446ae42d1801e33fc23a84711ad635c422482d9098d05961688165001e344412c8dd682cb19ec31d862f08ba0d540b282890516065c12e807b001e341467e8d011a0633e4030832d091600fc0bf80d112e2467422b896882cb18ec317845d06aa059222ec0ab0376097413341b1960206c457c42d1801e029a0b2c25d001e341c1b682d08157471400780a700f602ac04282a904f2)) (q (ReplayFast.packedGroup 6 0x19d2138c08504e111b602a90b6814302040504469810e11a211bc069046d09e6042827884e702141394275810a09d2228c085210d09de0428276883301ac20c413780ce04da09ec067027901d603280748133020404c409f8102027a09dc067027504e6033813882e7020c0b94171810605c20bbc08302ed106e035841a883b01ac20e441780d6105a054c451015111ae1ed909e88c701a4836445f801e345a22cc00f1a2911260078d10888b003c687441f801e34221a7c00f1a010cbe0078cfc8523003c67c4267801e33fa01bc00f1a19000e13380031fe240547c3900100f607647d480dd006e3b6c13f817f04d61c4c3c486c9011a00d401f832f1d0100de7d48037015a3a02129c70b04d502b60a89054806f00dc78a8fa9029a415201bc04700ce038c03a90151f5203747c3819f2002076403d806101f604dc0dd9057006e1b3c3e4870d04d60d3c8104037815a11d42469053088a412a001c26704a600dc22f80031ef63acc7bf8f7300f209fc0ec845880070a4422e8061035201ec033836d03b2107c13781370e1e1c3438980b3018e1edc3e487890d721b3c39086c908920364056846b0006118a235c0d900c201ec231803504fe05fc0379265058a10842518611098e3ee2231cebd02a23b7a224ce4f0892383a001c27f00050a4603d8fdd1cc23e4c762836d01b205fc01a827f052100de129803708bf39ac7cc8151203100de129803708bb39a47cb815120110ff63d6871a806f094c133845d006e05ae7228f7302a23e2a01bc1d900c201f403381a906da09bc387870d0e261edc3e487890e061b3c375803708be03ec09b816b01b202b4306910282d706ec02781a91c9e3a4c06e80ad0a9a47440b5403780fa07641b6826f0e1a1f24367870f0f6e1c0c35c869f03520184078826902fa393c06c8037015a440c009806f08fa16cc1e483fd084210647da445f80fa07641b6826f0e1a1f2439086cf0e1e1edc38181a900c2388478180d9015a440c301922688bb39847c981511fe90f161bd829e84a7094c12f900e84a7099c1e2825308b7097c7fe440381f6041c272425380fa076420182531d663dcc13f845984d61c343e487210815094e0ec82531daa3e84224c0d304fe05fc001441f81de03ec134841f02fe05f4751441f9d7a060c781425383b2107c13f827d04a63afa20fc07d06da09bc38687c90e421c3c3db86fb08163af406980030306107c0248f02800701f41b6826f0e261e2436482690006023220fc17b1d7a060c78180fb024a0c2418e8f8d007e07fa201c40303b201f403081a906da09bc38687130f921e2436786f10dd6107c134816b01de097c0338fa101ba0e9c0e78137015a06ec2a2903e883f038c0bd919704f6097c38687c90e423e84205c0dd074e0b02201c25f1f0509a603e81a906da09a40b343c59fba3dec1decf93074e03741b68fe900fa094c7e081d504fa1c2c1374291a3da09b2133c26705220b421a7c27d04a63f52197cfd504a64082168c25f20410a461488f811fc23fe47a1807b03520db407b81d9065a09bc38687130f921e243a486eb2466059c0e28f9885230a44168832f1efe3cf4764807b035203dc196834f1f8a094c7fe434f81a6018403281d3050600fc11487070dfe1e243e386d50d461b2436f871f015a004c0488131058a0f2420184a509d640148479006865f0cbc19681d900fa01841a78eb304fe27b21a7c32d0517076403e806106da0a2a168cfdd1ef63cdc762807d03520db407b827f04da1c4c3c486eb05a2059a148c291069e3cf47cb814720110d3e1a78f21065a076403e8061220a1c0c3db870f04d609f41b7cf7704a63e0a1a7c1d900fa01841b6826f0e1e1edc3818763065f097c7a542919ef63cdc07b81a91fba0db403e829102f6059c37487a70e2209bc0ea8fc104a63fa2148c04701c644aa133c2671d020a447aa42c7810245c2148c14920a9099e163806104ce0cb47908f431c723cf403d81a901b20db40ec826f0e1a1f243678721015a0a44793426784ce391479081451ee50b460bf8f92858f398479b81491fe90af6035841e84cf018403d826706da0764145c26f0e1e1edc381910484cf099c79e4289850607fa134c24f04dd099e73481492011093e8f886e882f30f1433f83bc8153026c31d862f015246c40bc40a9813602a48e7824e8487152452640ab8c02332a054c25d02c2026c156807f076a48341cf90f3037a02a412182590156028c054809b055a0ed41cf81bd056e0e140078d01212a341c6028baf06de0ea43aa87cb0e560d643a98ad8815702a404d82ad076a0e7c0de920d21e601fc055824385120a2c884827b04b2003c67f8d01212a340c67c80f7007e05fc068808d02d21b040f3c7c70dc502ae12c800f0bde341a054c09b241a003c12c8cfc813702a404d8dd6814f44141329130813702a46e9809b014e02a40b0807f02b618ec31791b1069e028c33b867b077e0b2422c80ab240208f40f38dc51afa06b402f80dd074e450488041e780fe46c46a18d4b03ce0e9c12140ab8136056c31d862f236202a41a780a30cee029c33d83bf0155091e03c80d3050600fc04640a98136029c054800f1a22091c6d582531b36074c6f191b11aaa017c19682290dfe1f1c38f863b0c5e0d546e5815b014619ec33b83c31b0a03741d38af10582) (q (ReplayFast.packedGroup 6 0x23f62d288f1a10619aa414c067105123ae35687c091a31b2483b487989ae1432414c06b0a11209e21a84311eb91fa60d380f702cd042608490ee8d6f128c35b47d584fe07648fd47cf80b200ca3e5c5970cc2190a24cc49d08390f6e24c83da8f930bf41c08322873306d4158839886b719741ad867485370a6c07291448f8f0b9c3ab47bf8722438a3dbc3c7058e160a3d8c5870b411eb616a83c68f4f083c190417181fa05c21edc3db08311e9634586828f471b543d4479d8d820c323cdc6290b3d14c62a585308f271e4c468479987120dd23cac07900fa0a123c9c53511f91e4633185108f1b135c273478b87e613a23c4c6950af51e1e34886828eff1a4425e85828ee30bb41c683328ed3135c272474d86f21a0a39bc2fd06491cc61bc83228d0b1a1438a472b8e820b9c21c47138d260b8c1e347118f7619b2385c11f09cd1c1e2ca859300651b268f483aa8c430484193428585760a12301c2ef06ed122e03f807d08b911f616a83be88bb16242f843d7856247321dec0e7067b014c895428b88120cf4037426f836604da134c3d30a0a116a06bc27d03aa1c2a001c00301ae1da422e42598192131a0e8c0532289035e00181d101ae000c36481d1077a000c145826903b2096472781cb07ae38e490480fb1d020db413787110e9a122c195813703761a1c74943d784b21caa145c1d90516096439b42698efe000a0e8c00303a2096c3018fa0849b166c32141d1877a076400186211c8a393c1458e751c8a07443988e8083a30f5c0cf81d900c20db40e8826904de38e43879121049a076407d870700ce11f40768081019606ec2488e928e0f031409b832b0c1a08ba1ebce751d1e0f5c072824c87af0f5c0cf8707049b0934707470783b2018403e871287af013c02a8e0f07ae396a134c1d906da09bc388874d01ee0cb413481c509150a2e7278e210ee204fc383828a8e6f3c4439b8fa087af05fc1eb43df87be0f74321478387020c820e8c07d06da074206bc0d704b63e823c0c4d709c51dfe12e8e748ef31d34245428b9d020a2c71047719c4205f4727476f85fa0c823b4c2591ff91d9e24e82bc8ec710fc20c475d89061b423adc04f22891d461dc86828e9306ec09b47079c72483473a424d82fe0f5c1268e5a8d93391412c8f828c43097400144a58c42186c341429781ca014414b9144877b3fa412d8002858f0ab40de8454819f15d425840938796101a001c003201e000c7fe80031f060ef40ec82c704fe09ac90786c901a601f403080030e0e067c0bf8749224e033c04980411cea40ac0b6903b094a1c2a163c0031f06000c76a870700060b1c73a860382a240f222dc49d082d0b1e38383bd008e038c0cf80dd058e076403e806104d61c2c53689270c0648121ebc28108b5033e01a80cf07ad1d3e17783708e9711e4047474981ba05fc13f83d68e77125420b461d861a43943aa83a88c2f187430b86828e3b02d4059839e80071c1c001871d0e7648240a881451ec91d1e01883f88e77052c0a88f1c8e6f053481e4731a4121cc238ec0030e0e1c74904825f0e6338e4395c1471d211c4e2429127241e1c4a38ec25f1c420534748471b86560772383cfa100061c1c38d8f0324123c9c0a48fba8e37053c7dd47179b2e01ba389c2c704d50f3e1e7859e8e1b06e4150c0fb026d0a76150868105391c1e3838e4e8e1736e4135470784be3e82381c02d020a0c8c11143bd9f26000c1de8e611fd2052c7849209028a3cda37fc3d307f11bf602780a084a709fc03e86fb000a094a22dc03f03aa0f5e04691eb04d50ef612f8fe887270f641eb864286df06ac368426d8e661ca20b5c0d3007e0a0c37d40ad86a604e2006c70f22421222001c26d08ba0034136800302d63a040568fa882d7076419584890e02249c137836d02d50d4e331834c851703c4134426d801a000c195826d202a3e041458ff886970d2c31a835284db09b422d42d1a2f61022136c00d00060cac0ec84890e02249c137826b04fa0b441b6836e801b000c1958f7b1fe23f747f0836d001a3b1413f826d0e221d3424583a71f2500367bd8ff103523f741b68fe100060cac1de8e611f260e9c1c9814b0e923c24493804f04de09b4006827b0e9e05ec05043bd9ef63fc47ee83bd1fc1029e03080a68df701e48ae46f980c2491216fc06105bd1bd632691a68dd701ac852415f890e057a374c06322991b9e2a088ea8dcb01ac39d46e389024972007c00f212901be02e806e82cf01ec0b3422980c208a2048c079012109ae03e826a82d301ec0b4440980c61022046c0790119101e0318406881b018c206422f80c208ba116c061045904c602f8130811f01e4047409380f2024a137c07d04dd09b603e826c8dc31efc37046df8f7e1cda36ec7bf0f251b563e5871689671edc25946d38f6e1bea368c7c7242d127e3e3849e8d9f1d743ad46cd8eba1d1a360c75d0e611ae63ae871c8d4b1e343c546a38f1a1dfa350c7ad0f451a7e3d6879a8d371eb43b746978f5a1e52297c7cf0a5d1a163e7879c8c5b1f3c3cc45cf8ea21de22dac7890df915363d387868a8b1e9c37a44b78f9212da251c7c9094514fe3e486f88a5f1ec4316452b8f0214fa25bc7830a7d004e351801289671a7c00944a38d36004a24fc6970025122e1b681a907251226030910488eb42ac8e1446f8cb6) (ReplayFast.packedGroup 6 0x3ecc0a28f5c9b0f076437c4d8183f20c4c69ecd0d0b491f7606180b11b8115e6257805b07f6160c02d806700d615e43eccf61028a3eda2bcc05b086612bc206857900d6019c7d881451eb515e62ee8d3c881b02c421080c3098d0fee3488421018602c41fd842b085a10342639068881b019c2bc8dc887f71034035814507f5103603580671ec23d8c21a85791ebd0fee0a48fb680b712bc035806700ca0fec02d840d1d15016e2e180651b023a5424082551cba160c03480651cc6074c0338e3d018202fc02d86950d22096c7298e6d0342037c3ec8e8507420cac1149121231e184c3ee47d98342016c19683a704521f648854d8180ca019c2148e3b028e39424f6c7cd2165170e03580651ce639e42148e7687f712bc6c083fb1b5e170a390c2c50a7e1c822e1c06700ca170c71a81471c95170e032806b00ce1094206ce37028e39321fdc0b10842030c263857907f602fc035806900ce019402d8e8b1c7a398c72981a113da384403c80d11b5e3a1c1e58d87091e463c8c285c3081936be05884210186131c01280151b5d27b6058801513da183c6ecc5f50d050fee06180bf00d6019c1fd491980ca246420f4dd58c9a373e89790c69b8b0a047324d818842030c058806b00ca3a6474684291d2e15fc34884c69233030c0348065004a493c05484488ab70c6c34144af8ab612bc21080c3017e2464215842d1b8a244c6dd85610ba2360248cc55b095e030c05f806900ca246474c8e630b76244c6dd85608ab7373c06180bf00d6246483384e309ae156a6e7c4af1b9d246625788950a4a24626e8c7bb21ca431a6e7c421004a00541fc85dd0b96245430089129b9b3bac0a48f1a9b8f030c05f85629b83185c26345778a5e1ee2257c5650aee12bc290842100ca35c474a46a58c7a18c42864577895e10846e0842d1b8e19bc3e186a50aee030c05884c500ce05147b34dc79b8210b42578421018602c46e384cb1b97019c6e4cf67028a3ef26e3cdc1095e22542e8892d085a371621080c3016201a42dd84c51fed37062908dbf80d63edc0358067028a3d826ddc65f1ac936e687283129b6f3d3c6d9c1451f4936c6213902c9b5310846b84d8d9b1a3dc40c18eba9b1b061c0be8eb0895f36a421884351b1a12a4257842100d6417c012801511b236be2ee83f89b5b18ac31384f69b5705147764da99b1a01ac0328da90aea39326d4cd8d00ca01ac7454da783a61be26d1c38921d936362148d7d1b193686872830c9b3f161c2cf4d139a2619ba6cdcd9b1c2e380c0bf8e149b37366c70381831c81366e0c3817d1c0936660fc85a48517365473940118e5a10e2002c011000a0a2a6cbc37b05ba0f1a6bbc06700ca35da6cac42b086240a26c8c6b5223e101a6c7c5f70d05363603580651d3210ac833461d85da18726c5cd0d0b3d1e763ce87b09b0f01ac03285bb1d1522566be88949b0b01a403380651cc63ce40a28f949aff01a403380651afe38ac0a78ee49aff01a40328149028638626b2c06b00ce21e244acd6500ce3dac44a8d83028a3efa6b2c8951b0a35fc6c1806700d63d8c2168f2b0bd635926bfc3691afd361644a81491b0701ac03380651d3238fc2788e8c912b019444a8e9900ce019471f81471ca922566bf836900ce01ac28488e9112a360c03381cd1e55360e033806b0a12225447481cd02923efa6bfc0651afa39ec6be8d7e9b03019c0358509018602c426590691ed2419421684f1114d35fe033806b0a12410c81c8f51085a13c42f588a69afb030c05f855e9af739e40a38e309aef35d46bb8e1b00ce01946bcc13f1c6135de0338d7500ca39226bacd75028a052c7734d759dfa05047924d73828a3e9a6b8c0c3016213126b5c5bb207135a61c690d50752359e36787d69acb22c40e688909abf01a403382fd06a1357603380651e9a39dc0a28fa28dd31ba41154d5b834e06a48674d5783a608aa023c04701c601d26aac01d004a00ac0188d53a0ea139a6a8d0a30831353e15990989a9b0f549274131834e03dc0984d4b80be06bc8934d47831a05c26a2c6c90cdd350e2bd882920f935061c18d3fa3f2065a69ec025002a1dfc1fc4d3b8f7642042cf4d3989ae34de33186429a6b1a548544d338cba0d8433a4d319a1a0c3a697c5890b3d34b6331850a9a570fa42cf4d298d021d6e0cb875b0329349e33185068f371e6c1874d25860204741934d21871a0eaa68fc053014134762c485a10f3b1e743cb4d1b810202142fb821d05493466107829c9a2f083c1944d158c6619d23fdcd031a221fc63fd85350fe1344e3dd90e50871344629e8537118d343e26791389a1b1a5c3974d0b85da044c1874d098102020c0cc4d078f7643948e34cff84ca021467f8d0702fe060c77d4d0799fe02040428e9d02fa3ada32cc6590f693416132845720023cf41968fdc9a070df45d64d01901a14dc4884cff810202140418ead1eda061c778485787220e2442b4cfd8b12168267cc64d19f133ee86087d299f30ccc33686b10f8933361be81969807193417a830f04da0cca5d6c0810106065a5b9c027017204da370c6e10fa51eb61bd87ac961b0fcc3c04af19db205fc7d24a818cb61a3c33a487b8a8e21ea0f6c1eb03da190a4f6c60f070644aa493c561016613223b1c3d30ec507fe0e981fe920741d43e548ff809601d23e6c7cd0f71)))) (q (q (ReplayFast.packedGroup 6 0x1374321419980a606622a1c4d10a8642f26d3c1a51b4d3f5633e83c683ab0754259870f23f53f1685a85069f830bb432683309f77165410385b09f73016c451853911613ed624d8d4c9f6319343258a789f5704842744fa98a92151c5644fa78a4614745654f99a3820f0255ecf9915793e868a2819a9f3314e42998aba9f2714742928c369f1b3e3482d85751f5d3e362b6856b1f553e2e7d690590ade41727c3c59503dd38fe326864b1615144685a919f1c7e14427c0c5390a662cb27bdc2bb07513dde29a8cc09ee314e463147a5899e18ac7b845f38be61e927b9c5950b2235427b8d0df09cd291652b853514893db65a38535165d35be6b787189ed307e46d0c6471b413d8e1ea84689cd339a41894da1a16642143dd86291b4132fe65f85390a6631d265fccbf0a6a31fa76fcedf1ec53d9629c8c2e9dbf14ec76f4f6398fe14f44ee4f5f8a7214cc6384f5d871a2daa6cbc113038a365a7adcadd0a6a2b1a7aacf550a6a14cc6414f55998614e463c4cdd999214cc66e4f4b8a96151c6544abd957a14d45694f4385da43aa79ec53316912f9679e8be50a6a2ffa79ec5330a722f8a63dcc7b0a6a32ea79bd07509c53cae1f188f09e4f420c3344f2180ae0fe278ac10d218d3c4632f86429e1304342734f039e06270429c89e09e0714f429d8c829b4f03746d34571871a3c0c2b885670756359c86a4f03871a41dc72087b90ad23bf683d90d49dd73bac29c853b13713bee7788be50a7a2652778c5390a76263a775cc7b0a7a27624abceeb157a14f44ab4eeb8a7214ec4a84959957e14f44ac4ee780b2015427346ab8d5619aa30ec38d0c3923c64788d2e9dcb44348cf4edf8a66274a388c2ed0f661c42316c62d0f713b162c386492109195e17686570a5d3afe17183be9d7719841a84eb783f23a2674490769d63192433540a180a20282751c1f91d3b0bb41864e9989221db274bc2d9053d3a5615b829e9d27181c5504d97871a365a748c0e72255124e24986229d1f12f46a74e8d84260a7a744c2ed23bd3a1e32f85c4924f0dec4934e818cde1eec8728439061e0bb458049a982c626a2735cd630cd939a6873866e9cc3071c4cb4e5b818e0e8272ac52318a139460e28e409c9f0d741a54e4d870e2342725c05b117d224602d88909c8b0724720c38d11a122e602d88b89c7f031c09b4e07805a00bc70382789b7303140638db89c771a343414d899b1219b22bbc58d0c9215da71ad0c90e9d38ae1c490b3218a1d3a700c4391ba3439c8594db99c0209e26cbc72d218d35be173831298b717f43038c5a99bf17f43038cde9adb17f43a84d639b721eea6b0c4df0c85353e348858085b70b6c1534c5d8c0643248e347cd8f9a19b2493c2d5054d24666f98c5c91b71b0418748359ba241da3edc21f0b611efe02d88348ea3181c575474b8ca61efa381c0fb0e051bee06986fa8e37125c493425381a6094a0afc0db02bd08e606c8238812300fc04846e780c21f6a0ffc03903fd035606a874a8a631344298445f824e1b9a224c03d0ea111163498d96865f06e46a7426f871a4352133c10304dd009603d807f1ade42d46b6807d1ac648046b086370c5e236a011c177005e05d4063924f036a026a007c023018209e401080bf21de45240338065065e099c07b806b088a0094061924f0892121c48c800f08be158c27581a70136465438d83a29c4306dc0854d1b86fe346a228c68d08dd05ce0db8172855f0abc2284e198a6614e446246858be6184434288ce9c1f38144414e078192493a002c5bb0009381603d807d0c053806018924e91b716ec2e28792903307e4143468591b601e403e881903f2235414386850915236e2fa88da9bff34542714dfd8dba16826fdc61511d619ba6fcc64106a11ba6073809e800b00143744df783b208ba6fac7b10b4216246454df38c0217f462c4df1836e05c22ccc599006537be1e9873a9bdb1a4c311444d81d6113403a410b821643ba6f5c3831bb31a446ec4de981f60cdc09b4de78a7e1c026f2c04d089601d269dc6490b0e34ec33545778aee19aa6f1c5bb0455372e0a58f289b7f05347134db78e0208aa6bed10f045514266be85089b5f088c1304da9890e1b42474c2bb075d1d460c387508fb701f40ec84a28ea3034404746a78c7a139a007c541018602fc035806700ca009401086390c5e0cbc92790ef0a2213d400788e681230a0c04845c38f8219ba1ddc3bb0ea112d635384b48af7074c11444af84ca41ba206c64b0cd9016e02d8541105201a403380651b5e10342e18dbf1b9612344748e6d1d2a38f473180e109ea1f6c12a8d4b1cba443c0e9822906560cb474284af1b5215ea474cdcb0a8220a4032842909da15f46db88e89b9701ac03285411052019c7448e8b1c6e15ac277857d11d136fe03580671b9636fc21a81491ebd372e216842b1b9536a606080bf0d2a0e82206cda900b636bc2a08ddd01860194012840d0c2e493c6f0c09b1bbf45a420f4ddd8cfe15fa6e4c6950afd36de2b68e509b5f019c032825b1b5e38c473c81471c9136be03580671b5e40dc0a48f489b5f019c2168db68b8701ac2e18daf085a370621590409b5f40dc2bcc435206912be2a0882900ce01947298e951c7a15bc27a88e887f7008400a837f0706049202dc05b095e0fec2c1805b0af210b421380671b5e) (ReplayFast.packedGroup 6 0xb02791c3d907f1391e2d6917884e307b41384e259c4a391c0a28f22a33b0ecc8cc41738afe05cc272519b87f200bc09243b98772466625280ed098d465e21e8deea32b03ec0924e2582a2051c71251938166031c2635191803246421b9c2f506e516a62d49178a32300bc1fc518d87f2462e018802f060e0e4a8c4c9690a6a2592129c5ef04a5460e34a9182a30f0b8c263518382da160a8bfc9db039a2662849c9a70a8e26927c6c68d0b053e2e0dd909283673e347c54103820606ca067c429019d36de02f806106691b9e3738db6a2fb011c13043c58bea0f128bdc0fb027545e602c8222a2ef04343b4509d8a4623423c2c1210f911b8637086888aa7154c0b491250f092ed65da839116a53f163dd90b29b070de46c149e193c227642ee89df0c02172c4ed49e193c2277c2fe89dc9ed70d740bc49e193c21eec84085e90ba2269c4ed85871a5626da4f0cf6b13be42cc4f085d50c02276a7b5c5e71ed5137e26f850c9f7f1a3c1e34f6ba1662782799c35721c1360e1ab876e99f742747e2426d8ca609b2489c65319f643521d6c0e10759121e02e923c88a703ac03281bd08a50f4624383d1080d239e21e82689187051479948958ca233ec5b545159162230c4738895018602fc2b08913116214540338f6b1b06051445885151f7d45d60928768a2e70e344f650cba19610e28b6c48f03a60b423fbc5330a761fda48ac2ef06e5230e29c88c291cf22c42a4854711cd244e458853911bd22c68b689131162180448a48b180b617a445848eb91d619aa8b8c13f075545b602d85d7116145ae31f863106a1459e177852ea2cb439417787a50a5d1ade35b806e8d4f17dc35385b0a2c307b413c424183a609042bd509586f24252048c0d30121457685a809a920700c44814d5b833e356a147c28f22710b462dd82d11bc5456e02480748f4f0dfc3d3505f85a6417c34086228d931b24335515985de455608990eaa2a725c48a8c53d16693fd67fa90e6a29f151c86a42db812a0b6a8a6d0131fa605ac76c514b82661a928a4c1330a1a446c2854d61a21635828a3c2ef07121cb2818c37d0e2522ce29185251165407629a89109153147429288a89fbb0df40cd4f4b8a8215fa73dc1bd073d330e1fb8e7a83533d2c0d48cc29f93467c04d4e1b8cc63f72166c2a5054e0b3413c41198702066c0cb81191f9135e617e87ca9aeb35d47248d791c353fee249809a9f9709f41d44d5587e235525cacfcb175214d45ca4fcb8a6614e45c94fc9810600ca782cfff202609fc76c4ecfa03a1a1c8184ecb810e3c12760cec11ff63b3c1408fca9d833b0413e82831d953b06760827f1f9145061c68389140144fe1c48372a27b125c2b042a9855209d289dc2a904e5131605984c4836706cc09c4ed1a0163b441418fcc81ab010406a513983c209da84bcca1212e32da89bc00f032e066c041912d01fa45b402b809b1e0b0f540194dcb88d2164c1ea85b09b57372c7828dab1c45372e8998dcb1c7944ce09f81411ca544c61588278a25b00c401690ef2232031c893d24f0135448e1a8834d037204e2396c72d061941a60599068a23f1cfc3d9852d06e50f6e1ed909d0a0d446e24e841882df05bc0ca47718ca61dc2873c389075534de17e8d36815b02b41a550e3a04a1a1c821426d9d3a09b43b844938926467a6d9cf4f1b6639e278bd0e71e2d2dfe8718b7ea22f0e24579511387a644327c9c5231f2544461a88107820e190a6b0c6631ac1443617f8301006539ee1c083f11cf5442e1818305006539ee0908e929ae739ec6b98f5096ff2dfc1c88b1883531524650415fa08240f47f69025206e39e47c285bb0352057a749cd25064e0bfc0194aa39d262a8a5e3cbcb0c0e2f1a882c66309be0c14321510389a2152c32a5101a0ea00cc08d84e4a1ff19041a650fd87120e3457b50e7a1ce3d5a87cc4ab086d43ce8129013074e3e92874c38906e1439e0a08e84a1c70e341c48b048f2304d43c850d38dbe1f4a867c0ff0202190a864cd07216543061b48450a17b12842c150bb8c82138a69ecd3d061942de29a8c32a15f14343a48506a1572f440978b06a1532c540978bf8a14b30bc29a8c46a13f16246954ad995b614d45624ac3958614d456c40e781ce0742699c68d1a650e8605a80b30741324e6698535192542661e9841a915714d4455509788ae31b2839c54b20e542561b18712a1231a542fc874ca11f04bc7a750878a8209ba842d04b0641420e1c683a8a0e7134485d4aef87c634ea538ca7103f22bba836c36108a1183e3078582a0d302dc2b14d4f8a82353a833c51d1945419629c8abea00b14cc8024511a50e144282fc69305a60f1a82dd145032d415e32f86430b33165c2cc477d8efa13e23e6c6470f99170e2e185a09d7f1a4c75f4573857641c42b983aea0a70f8c274504b840a0854019503f8daa1d5281dc4dd0b2e3c42816c4dd0f9540ae29a8c88a03347bc25845c38d2e170a361c0e10d851c463268710a02b19a48418cfc8a9b48d42a68552a01f0e345a3479d83f21e72803c15b0329401629c8a42a003151c2a48c9e8487151c1214ffd84de432c74e4d6f83f235bc1434d1d83f23472230c4610c291d6615d90710eb20ea27fcd0d31feb1f1c1874ff187260fe23cec2ed0f393f86285850d093a157a3acc6ad0eb1131606384c49fbb)) (q (ReplayFast.packedGroup 6 0x2d4a706c389071a2bea705c0eb22b534461c6911691ef2cac29e896691972abc21c8b84918f2c6c29e896291173bc45ea483d89ae3c423f8d077218a41ba08cc265010e0204042808301163b24756845702c6222a00fc01f010200ac00b80291a2220f408c87f0908b21144658533118d211629a853911ed20f642285351079382600b80291c11342632084e4921b0e040908d08900b243429b880482fb05f41374e0985b2088a6f8c3e30f0137be33f8bac9b1b0204042867d0cfe0a926bdc2650d3241ba6b3c1411e1d35861778ff482d736340b54ba997523584704827d1c19358613f82811cb13566349874c9a8702ec05c839e9a0b00ac00b83f884e31dac138447d86f611f25d4ce0b1cae0a0c73248db806200bc18346279a5e23c43cb862711b52de63258a5b9e4e34ba4c0c981175214ec4bf49818a6e14cc4c047db8bee0fdc3ed49b381ca44aa4a0c37f041e0a7a088c2f302220c3a475c5c50bd9076e0e981db061908be0e9822e91cf19348978e9c918718a418645b98b72167a3f1c5870cad1f7e11b82608efb155c2bf46c98c9a1b223b7c5551a851d1e177826506ed1cf61c3906f0752098c74a47278b1219ac3dd87b911e21c961f191648df7006c3a346f79e120c42378cd6100651b1e02e86c68daf0bc418746c780be018c71b41cf8ade073a35dc05d01b248d22d7c6510efa1a22247c5351365123689383d5013511de26b876909c6015c8ca446d8c8e23c21e8c7690773015c27143b187220bd41b840918a7a024218ec3590edd0b46191867b0c850a66271863321fd0a3e5bc839116250016247800484e3068c06f86d684a7125420e419fa0de0e1c39e41838c5613ea0becd671a4105ce0b9818302fa3ae20b9ceaf030e3dba0b5cea11e0205fc77a40ef891e0b42046c8eb0c2900d634a83a5230606240b9857f07a2356411d808d02420df43418fb5006a230c07783b502d60db2077d18307a202346ac869506fa15fc2c1823b092e0f0c22383b8806b1a541be8f990476015c06883a50aca0ed41b6819f04f60a4c07781cf0342094c01a86fa84a738b41298e38833f16bc8bc803107f21dfc2fc40ef8dee1c9c1b680d114b50236068918302e60f4411d8d5900ae06241d2856501de09ec69a808d11860a6418e836d024a03f4712819f0582059e0e785450e490236068803f011a1b1c2a281cf033a067c0b88e2481df460c1e8823b01de059c461423b9bde35ea077c23b07a21a540b9857f0b0606248c1856501de0e9401f82710502356424b805723320ee41bc8125005a44ec6f78e6681df15941d280d1230606240b986950b0615fc1e8823b007e09c414080ef1ab2015c1f9877f051e05140a38e790bf20eea147c28f1c5a38c41b18125005a44ea147c3a502a23d3c1da806f1eae1aec0d18e4284e303443ef87e3011a0b1c3638545039e068c0d08e3302a23d5a11dc3d10312460c1d2836d1c4605cc34a805702ce0f1c1bc8125005a391a0b3c0ef230605cc1e88d5900ae062434a831d024a00b48bc835d04760fcc2d789631342123449d8683051e25e41d889a51a0a26b2077c0d1230605cc1e88d590d2a160c2bf849709c206241d28565084203bc47383d3214e0db423681a1039e059c37882711202091c461446d88420f4c85384771ab211b471844779ab205440a28f4f08db05ac13888c286db0db40a881451e890db67148e2e84e30c7423690a10b52190a0b3c3a501a2073c37889011ab2015c1e381791bde0de40928271005a433c23b85a9118503be2108d59092e015c06883a523320ee48ce8379024a37c401680ef1c4a067c0e786f1224a059c6f7913b1cce0db473748e79282108434a857f074a159470a8681078e239c711c16b1187388c0a888c29c8715140e74e159ab2015c06883a50e9a37c40928e25005a067c0e786f10dee2404393824704ee468470a494192820514714c1471cd9385670a8151028a3cfa711ce5d028e38a270ace471cad37be0a881451e9d371601681249b531a542c180ed0afe125c8c349419e8a38bc2168f4091cf015c18e85af23351c5e29a89408de71a54377c4470b05123634a84650b050f460b9818923060f4223bc03f048e371404643d18d2a15fc2c1856508ca11dc0a883d102c2482404d43d188ca03ec0dd813909d61d24473849700ae034404483a5220e3334092837906ae390c7398e75078e067c1e881ce88ef1a542c1857f01f606ec09c846509d61d24473849700ae034404483a50aca11648838ccd024a0de41ab9037078e40f41e88f85033e073a1e8c6f3230a466421083d082e7460c34a8173029a15fc77b8daa82e71a542c191830ed21a5423b848d02e6067c0d28eef02063be20b9c69501a2460c0c4817308ee00d41d28565039e1c5c379448d828a3bdc0a88eec88ef15fc77b8e2282e702247ee869502e61da42108def01a2460c0c483a50aca38540cf81cf0de224042468e1f006a023c23284771e31123603183a501a206242b291830ed238540cf81cf0dde01e424684651c4610b46d48f1c9c47388c709c1471c2512368c187691c2a123477bc7690376139426d8138891b018c1d280d1031215940cf81cf0dde01e4232848d1b523c7a246c063074a03440cf81cf0dde01e424686d09c2b10846f78e151dea10b477b4eef834a068477751a184fe) (q (ReplayFast.packedGroup 6 0xaae1c48338840714cc29c89b482eb0e0c4c080ffa2ee05d4101859105ea03fc2ab838306fe16fc155830f0e521ccc6b081470ee116fe0ba82030b2219fc326866b0f7215fc83d85411b4516460ba867f0aae080c1bf91770b2215fc2a091728b232a54281d0c704231ca42bf907b210d05d6101837f04220e0c2ab81751bba15042819177219615764ba853716a1155e32d838306fe19fc26b87810afe11dc28685550baa1d8a281ca7b0a6e252a1fdc5571a590ef670e81491dd10e76040829c86db0e7c156862286ab19fc24a839c86730eac8f490b284230e0c1bf821085572b7429b895c8423198c33d84d707a21da43c0812501f6441443c850b0aaa16fa101c37b070606260c489930a6a263a0c4c5370a7a2f8a0bacaf90a6e257a098c131067105161018211006504c61c4839112c103fe1c1837f0cfe03fc1e887690f02049407e81310b060ef475a81891ee904c61c1837f01fe0dec3b483d1024a1e0433d867f0afe160c09885030aba433c2c8908e82631e042c183bd0ed20f4409280fb09ae43fc43c866306d62bc207fc38306fe0dec07f894d129e19ec098911512b904c633f90d881ff1da46ee855707060dec33d837f01fe0e7c06080bb0736198c2aa8e9509ae138c1e8910b024a190c2df914a81ff0e0c6ee855702ea155433f867b06f60dfc2c184d709c60f443b4816d021a0fec092802701f603fc09884390d8243943e2875521b605144cf865b21fe16fc867414587120514873413189d625dc1558fad1eea04c479442ab8556051674281451ead0aae1d3838d06da257c22a866305560d52098c38d026116fe2df8762a22b196c23b84d70f021da487f83d10a163a5421f8125093a03fc37550d99e964362140c6490501277e29c853d13bd444e1c38372a2230724873500ba046184c8054cf799ee436a883d1a923e6435287fc65b08ee143282fd05f181e07144ee50cba196368a86cc3890f9943361c48914a18b18d431d864122c12dae1c88b6aa15b0e4486a4ef9839a3be2069c0d323411aee03e86ba875b12141d642db86fa0b6a049c481012516a60f285a8878b0b741e243d189ae0f42481c02b1205429e1829110859b17d416646c3890a1b0a839c67b226d3dce32890728e0700643814c35828644ca371c5931ee51ad661a8549188116d602a90d881c316d40708ed88b6b074c6f191290d6a00fc2da8e7901221af612e901281c3074c6f191210e4607c411286e32026098407086130d7a0592384c05307aa0fe2371c5bb1aae44a435a86e3000e16d485346e38b76355c384876b0dc6429e12e8e78876f0ecc1db86829bf318cc6fc428b851640d284dc11f02361662847c3d32269417e0e381cd13353be687391e91df13fd66f4846e9f3317d48454f6f870e3cfa74fc12f1d3d3d161be8eee8ac3426c24b80b30ac13d0634686749e7f0bd432c4403880604e23dbc69506fa1edc7124f3b87de138a799c10d200d393e11a8e4e9e5f14748474f2d8b0e34aa746c1c520f233de8f490e699eb17dc1bd82d51d1933ce3248d3b07c63ac43dd91650f710c462d08d0d0621091e1238cf50c0e33da123c5fd0c0233ca048c701120202441234ea98d2a1d3213ec07d22ad0226044827d1d513c462c88f109e4b143407d90ae86230bbc1884f1f9f223cd40a28e5e8567098411bc2b3046d3c763478f1c8dcf07643734f1d86f20d941908f198c6a19d22adc6330c72156c33a4de989ae1da4271805707f200bc1ec83d507a6141c28681bb22c604dc6f4809b1a713c3e86683309e130bd43d948c383f2420487288c30b413bde1c490db0f9a1f142b48ef69df3148c86d4ef78d9e439a77acd0721b53bc61c48b6a85a70b4c3498e309ddf0b841e34eed9d2a166c85f801b024934f61778d3c850701ac8894089811209f479682831e753b8e1ef84169d732e140e68b6c9b2316d42408d909d5f065c02781949d5b1c1c10e8e569d270dfc10e8e929d23013c7484b0ba1fa2c2a6fdc4ab1bf5118625584609d570e1c0e286c89d4f0de46c180551e653a960e28d449d430e0c0ca4e9f8cde054c35787c29d370dfc107831c939b273429e8c6e9d2b00bc00e81249ceb40046604e678a6614dc4f04e65836e43ba712c69506fa0f0211dc23b1c493966176915495db2bb41cf4e578bee16c2310c3810c41392606e876c849f0ec48d4826b049e05a2721c39105ea04bc28e8cf89c7309941d84e37837a1582318c63f0c620d32718c37d07851d7606f875c9c5f0de47994d87807610c46c346bd84f60b122dac42b1b0d08be0e980391b0e08042da86bc80df08bc01c806e9c5b1a4c82f450f834a143a714c6910b05380e00e80748127108c04946db9c521b6c7014e299d4a054474d4107820a041a037d11500dd143e241850e8e77110c39d47cf87261f3a6c3c0db00dd1fa603e8d868e5742b411646db84be3a7a0d1c72b1229059e20583a70346059a098c1310db61fa25bbc53718e118b62fa82d912810a06758862d05012bfe57f8b1107222dda57fc38d07122bf2147c28f071a0e2457f4a19a282280c1c88a189c4b3e9472481491e49388e11d8f9c9c2b2c3c1c88b748503161c2de427f8292053c0a88ee284fb09fc140827d1d5509fe753827f1e5d34b609a8d2c87bb0f7427140d781ba035a704ce090549283653e8a0d03f2) (ReplayFast.packedGroup 6 0x140a247bf800a426a3dbc0050f6d1c1e0028e928d7f00147564599800a1662322c00520ad0b4e00282d28a5700143e74517800a1c1a0efc00503bd14560028f368a13001471644c9800a3b2a22ac00522011026002910c8777001466142c7800a442a14dc0052095079e002890282d300141634107800a1152065c0052119030e00280ca817f001483e4033800a00ca058c00520e900460e28113002102668c9858081170bd4889838719f2356c1d580f7030205a40f3852a80d70e1c32682ef05861bd4355810d02b60aec7508a3a80d314d462140678a7a14dc61340658a7230b202dc0052109008628b8960801b00343ea401581f604e2007c107027100162848005001e43046e385091b920012007c005018602fc00787810a2a158c6e4400f801e001422388bf0a11003e0028021002a1a541be8069001e030c8cc8582802b0084725800506fa01a40078015116201941b1835d0776016c3df885b0a46193417690eb021a0a6c0cd406580b601a4061800505c6267c45888bd1aba12b44514021800a00841b1837900ca01a46b2863504a20c82010c015004204943b4806580ca005401084c9024a35da032c08b000a0d7475a801500421324092806500d6217a032c06700ca01ac3f988411cb2044c204406b8a3a01aa045c0150042132409280b100d2001416a80991056202442a81130db6022c46f44f587960fb2264c00506c63b22206c51d1d3d01ae03380651b5501a6034806b088e17a42648005018602fc6e480c18f02158a035c00500d60df4034800f0fb901ae206806b00ce019401080150182202442a81250226016c27a86bf125a16ec6e68e1e818310340348021002a04943b485150182113e22384e8881b1034002837906c61a541e3440d800a0d8c03488b11ae2111c44f87f680d3213c423840d11de0014034806506c6178c130864503e2001445a806b00ca113c1f188fd119a14f43ff484f908e1034477800500d601a403288b1089e0f8c1b185e304c207c432285230cd21eec84085a50a722332322c6451abe193432485d710d1211e20688ef10ca01ac032844f07c6178c2eb884f108d219620688ef12160014034806510ca0d7413085e90bc6175c0f88da1117121960358065089e0f8c2f185d710c9242e20688ef0bc6019403585d70bd2113c1f1864d0cd61eec84088b91a5e367c49448b99246180448e48a7a06e16ec7f6440d881a23ba438c6570fdb043426784e4881b17a42eb8931125903063b480c111720014034806500b61efc453840d10b60d74130887103e23bd2206c40d0f721ccc325805b000a1a541768e590cb21fb41c28e308183001434a80c1017e0de4717836307460efa477cfb9000a22fe34a85829173149428e88a6916f342419148b58d2a0df41e348ab8a823722448c06f064d0b7e09082de910f0484684862090531524821476b9a120c9a27ac0691afe3c2a204c27f1c26242a16fc62100df1904273400580b6030c05888ab126a221c00288b70d7e131c204400591223b2402d88ab126a221c2f582550bae1e4c496840909421dac477864b20f2147404687b9057e41ec0028d8513da1814137838f05bd0016035806700ca001474584f51c790016035806900ce00147f98f611fae04bc037400580d2019c00284f51e711dae41485410ed62242443c8bd0bae24aa35fc5d50bae22fa204c05b11561afc20488871b76175c4534887912223bc41485410ed727b41c488868d7f172c2f188b68813102445c88ab0bae24a2204cec90c9619ac3dd908104b622ac02d806b00d2019471388b50a3a33f447885ff1af20f2c204916d0ed6398c7fb86bf1b0d389e0358065089e0f8c47885d7123924d6455805b0ba217a445b4931926a17ec498490b80ce019413f8e270286385a455c601115523661c38fcb20dd22ae02d88d9121617a4455490b8a6a242a46cc05b114617a446c44c9818602c42644f0f87060a7a68bcd171eb1142603580670a121452774cf95065a3ca2432c8651a7621a2427cd3b109d3b2603380650475227e090838109ce190419148999a2e3d5a448c89f112218042eb8898913f227c2f488908333015c0cc4eb58c96193442f4eb3847e23aa70ec2b12189386e29c8b809b13072c6c480d902b12b4e17a82ef14f929ee7d48a7b15a5377603c807f1d651bc683f81708d4b198c28686a50c7219043784d79a0c6184c80b4d6780fa01e403f8ec89a5b0e445be46f19c361bc268bcd1709ea13bc8274d17a0a213c482e4cdf89da3d221f0c3e11af1278629c853d13c11306260862284d707641354c3f9ace39ba5f1c37f1a2d2be666f8ce0855f0abc884834c93bf277c4df853b19010dbe03d836e95e32c7c5aa840116792b2e05980c7099529ee2a58aca846f0d0c11b499f81da132a28bc4eb1f26145c62940e19fa6410481b80e11fd9263e1ac87c892ef0d8c81849758c82136426d904b0c4125867c98c3f0a4232a24aec4ed09de3d4a2e2c1b7093643bc017924e88ef14d44eb41759dc6171207fc38301fe05d423b8f028ec73c3c1d5447787060dfc3b184d70ed21e0487f84771d2a10fc88d44778cb6135c23b49578cb63fd23b1c17501fe0e0c2abc5d51e0511de23b850a840714ec10141758aae05d417791770c8e0b0a2dfc537188116460f6829c8aaf03fc1c1837f12ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a60548dd69483198c8a44a39838a45fa36bc53b181913de4cc853d17d110164f1853d190900e60e290790f8a1b3c1d5838f0f861abc3dc877b0f76439428e86490226455408881591b1239ac36b862b00721adc24384050a9e13da51bc539172d281629c8c66938b00648a249b99d5e451466649af8092139a4d4c0ff0549079e00e81e6934b0bf419d813901f60c8a2cbc63d0b2e1394460c12311810ee61dc84e48ad3436c3e286cf075615a43e6497789ca138c74a8f20926b271429b8c96892b125477149238e460b12485d06515bd02fe05f85829207152c6d148fd86ae1e12385c3f50e15237e1e883f90f01232e09986a49183047401948ab939e14d44dc488b932e215629b8c008f8f471c3e391f69083047c22a47f38a7231923eac5fd18291ace17e8e2f0d661d4e07d83508deb429c89146b38536360a2dfc4dd0c890f16617853d13590dce7b28c5086e3343c29743398cbe37a20eccf150ed101ae03388df00ce01ac42041c983e21882035c16300d61a4c0338b29171e0e4462b8977156e317c1718b81030a290475182651c6906162fa815d2115058e033884100ce237c0b18067156e01ac3488bdf171e0e6c59482f518ae0e440c2836b1ba63e643f985be830b019c5948b8f07220e6c0b1836b2049058e03388df030a019e033806b03b2058c0e4897912160e443498c2483930764463416383b201ac4d888c7078a0dc4491888b06e60ce40e4816323521cfc7e2416382c631021b9c9a7067215b44f64371a1b61f341b887bb0f8a1cfc36783732126058c5e9911118810f164d8869118490dc65b689791c8a2e120ecc1d900d60dc41e286f50a462e1462686b3155e263c2e88c4e8d6704843b486b28deb148c58f43c5a1b61ee483d8855109e0e443a986f5229e1f541c890db0f761cfc5568ef51d6e1d3c0f883c5146d1f561c890db0f7241ec8a787bb0c8e311c2c487d51e111bd686d86470f7631442c48f090faa1bd455747d5899e048427383e314b51d4e1c890db0f7241ec626914f18851ace7218c3686e30764035837111550f1613183c486e30e141718b8083b326c40ec875306e21acc5ea85230e96151c5e946b38faa1aca35ac6b50a8e152c61b4895921a1f3a3eac0210ed204340908ef9155e300c0a38d608d670bd483b8cf719f21eec09f8ef921ca1cfc465913f07020484803437183b21d4c17a806b1362193434883711c862f4486b8769152e0434359857e86e31a4417a83710afe1504489814702f91d4e03589b103b22db43a98b851d7242723a9c64d0d221d4c28e8b8321ae1da4544810d0afe0bb4359c30f0a821acc39447538d223d2c3e646f5a1ca1cfc75191c7076228e40f882630bea0e0c74b45bf84da051c39643718d223d2c3a541d980d62c845798b0703b23be458f41d9873626c45798b070d221f7453a836b1ba637ac49a8769021a15fc2a090ca834f04bc44a406b80d6312c03590b6830b048446087d480d701ac2df8903034e231c1c890b30f761cfc1b989af072242cc3dd873f06e6439417a81d90a6e06141878aac834f2c84558839113521bd2035c17b0b7e01ac0d383710ea621940ecc39105ea193485989ed0f761ee439f8733076246a41998331035603dc0ec8a048ea72c9c2fe8b2486e30df45908ab107221bd47998e00834f2c6c5c6406b82f616fc4d8806b21661eec3dc90e50e7e1ccc47e89a50c9a0bd41b9837106660cc40d380f703b2281455a8bdd0ea61b22502c9ed06e617f42948aad1ed2093a4d2d0b30f761cfc53a8f691c022454502810d02b63a8247ed0b30f721ccc4d88b8d10e62bcc5448b6d0c9a36847e089ed0c021b2435586051b4d16fe5c387dd11fa2f3c1c889a5115616fa612cf4b13d9269632686690f9a1eec39f83730a52019c4d24bcf970e1f7447e89b1216627b43dd873f06e614a44d28eab17a516fe4f685670b7e424a4d7c9af02c631225c3c7dd118d23f64818af30c9a23f45c34ba985aa45f44934b818d2a38c258dc5fd17152aa61b18be291fb048444384e903e223f251dca6d1f811fa61c882f50c8e41dc72687bb0f721f143a581a50e7e1ccc367849107620cc48fb80dd0fd11ede68187b71b9122ae45589ec935326a462149b19a222c1c688839116d926860f68276933f14f4612492980ce24a24c7c58719e525d628e8b82926b29d45028af3126a07e46834961811205245d448fd87c623f249acb2920f22c72498c4d70c8924b605884e49257315c2918c4c9253269429a89a089f3134429484f8924725e429d8b84923b242c29e853b1851242e4d385391341086e1bf84e71122136c26c821b041200ca481c9790a7a2e0212cc0b504b123be16582d70185237e619853d136123364c6853d179d22f627284e909b20fe4029819a9173446471848b1a1de3332451cab70a3a2aaa44fcc330a6a312a434cc2d0a6a3112432cc490a6a30c242fc3e30f4a1c4242dc51d184901a60348c2a90ab2c7c29c8b1a909f386c5c24847a31a138a032c065189d2106619853918a520ae557853915511fce3f98ab680d72e1c62b8c5517ae2c840358ab0901303a403a47ff8242263a3fbc4d909c505d631e864102e91fce0fc8a408fbb243409087d58f9e13920efc2e103bd027e072809e800b00146a946a5800a1a922dac0050b691f3e0028974828b) (ReplayFast.packedGroup 6 0x226c19a810f1afa004a45ec10d070622f24a3c3e50b16167a4a0cac30cde1eec8729081106a0c3c5af86291a562cd242fc997039a27621bbc5d706ed201625590708f9f29fc84f8a768e2319bc3dd90e52102162442f8d2e8d67414c69743778ba21f3c35987cf0b96199c0b1871115fe17f41bb46b380061acc40248878226272c4cd8f6f130d1ace33787b90ef61aca3e7c0030b96199c0b187cf158520167408ac28e23162433787bb2102439484f8d2f07c61e943888c3712c91f3e7d886690f7642044ac909f0f9d1ffe2fe8ae68d67044c35947cf92a21cc629b8aba8e0717f456243bb921a0eea359c97113963dcc4e944f9838a3482001c00309f2175c322c2d515520d8c1bf81230d6648047ea89408c430a9c15282cb04f113e600186210f4e2f8c2e585d71d36048c27c83010c6a18ec32084e3165e341432246b38f4e083c130804700ea346405a90c48c43172c2eb833909f1165e65f8d2f18f515c66bc89bc89f3000c10785cb0ba23a6c2eb866700d616cc4438525137e191c33587bb2102361445583e90bfa191c5cd84f91669000e2e580028537190426d84d905360c92246cd7709c50d465f5853d1335019e61382df0a7a019c58442df92ce25c44b283e916f1019e29e8b2b1d1a2bd2001c5d10006019c33082fd046a0d641a882df06f2360c38182fd0cc20d6411a834d06a206e41bc89a50ffe201435942df80ce0bf43308359046a0d341a881b915da0b7c20ac1390b2e1bd21bbcc171d4a279a16fc5d70ae1019e20a848d0006191c03386690f761cfc16f87310242188429e8b9d188a14dc683418183020dda398c36314461cc216fc7fb1b4e0b7c29d90d10c4326244f789731c72251a033c6670a4a175c033448d8006191c333866b0f7642042d984150bae01ac2928a67091a243409087cf09ce0f8c697862116d11236323866b0f761cfc5bb848d162e2c0c483c3891d49188627c8bc8891b394462542df94c633845ac8e39177505d648682df19861882001c48d05fa19841ac8235069a0d440dc83850bae05d41bc8d83134a1c0c89c8d870bfa1f3488c86b3010e241c29380029b0f0bf43308359046a0d341a881b906f2269435985250bfa22ea359cea70cc20d6411a86b30b32104c743457185fa19841ac8235069a0d440dc8aed23fa1c741cf85710176303a0bac2fd0cc20d6411a834d06a206e457691fd0e3a0e7c05d80c90ae2303c4d28175063e1392607c2fd0cc20d6411a8351026640b414d457186b21cdc8ad8260891b10542eb85b3091a15c24a2c38d1b7641c475289448fd3447426a84fa891b199c03586470a4a19a43dd873f091a0d8c3db85fd16f61fa48a94b7b930e14f45cd47e9872246a43e685291c863272246c6470cd21f1436785fd091a191c33487c50d9e13e45bd8dc7144d13e633487b90ef61eec39f87e923522fe485484f91809288e31d90908ae316cc2eb84151f2615c43fd8da709ca04846c345718c8e19a43e286cf0f7241ec2fe857116ae2c5477c8b008ae315c46078bf916d62dea2b8c7e90ae2371c51144158bae1052246cb011bae284a20ac65f09ae1da41e884e3023a3c9420984151c5a0e6c2468645015e2dcc03a823b062a1baa322c2830c8938b61bc83630ff60a0c02d4597805a165a713c21500ae0ca270fc8c105360ca226ec02f0826137270dc413165d375e58a8dcd857647da6e3c2bb210536ee3099082830704bc0c186589b4f0d8c1bc864109b6136402d4d878bfa3b7a6c2c8ab1a5e35fe6bc89d30a6a26f26bcc5370a7a31d26bbc3f507de23044964bd597aa444c1c38e4d03023cfc49f4597804e165a6b8c0b501660e8c7184ccd9fba03f46664d659a223cba63dcf5f18f5357e087858e9abb148c833458f8e6604bc19a81d304561c04251858f09a614ba6adc5fd1585354e26987b298ab19f433f829e8443048416f84e7044231523a8c7511585344609d917b09b61392683ce43193d2dde4b989ef128e26742578988915722ac29e8b76936f14cc4db4c2b98562afa67cccf308a933de092803307de0012679c3ef0a292bde57b86c10f8a19b4324c64d0c922d7257bd1c71d3a2bf2546cba1143e3a8c57b49f995862a6c54689f9095e29e25a0c6491681330e1fa83ef0811104632f841109ae330a26ec4dd215d2cbe3208301215d0b4e05a80b3016e0e8c169496b965e25aa661cf250ed125ae4b2853912d52d06325864d1681326e29a8539197932164b7853d1665317e29d8b5498af17740334c55841a02c2623c0b5188d032e0908d55110e139426d80ca98a319348e48f42989f1da474a88de989b199c03349bf989a26fc29a89d4989b14f429b8c7698972fb429e899c94cf33ac5b08a6717822f5460b4c49a0d21602623c3a31701311659b853d12e5310e1f882ff118131064a8853512a930de29e853716592cbe29d853d165d30c632f84d70ed2237c2098f24985f2cc429a8b48985b2c445a98ef915f930ae29a8ad4984f25b429e8b30984b0e345e987cc98070e6c57f902497ab09943f84bd3a0ee1f1436784911c82420c0d28e48979f0fc422a405180a201540cd4b8787ee0fc45c2c2c71a72135c52085169707319c29a8c9a9643319c29e89c8963f1a548444b1b842e0c72583c2d5116905a61e0857f02d2160a557c5370a7a31ca556c4d707f5)) (q (ReplayFast.packedGroup 6 0x16f420083ff10c2077227eca111ed22d72270c939129625c42708f690bba25b21bbcaa10bf62a92045c08b00ce14f427e8377153113f6728808b80ce002c5a086690f72022c30384fc8a8704bc3b844fd8f26256c4e4822f9d12010c41a408b8e0e26b2033c00b00ce022c11784c1a2a214f459985fb0bba3112117c08b001625bc30389708117019c0ab800b168219a4045822f098213f2117c00b168208bc33487b90ef6150c117808b00ce055c0058b410cd21e542fd85dd13bd08be045806702ae002c5a08669045e130400584fd8bba14f462585fb17d113062ee87bb0a7a1ee4399873f17aa13042fd8b9c8983071441f422f8116055c0058b410cd21eec39f84c1131a24ec25789788117019c10b859d00162d0433487c50d9e022c82f85dd098608bc77d88e913bd022e428856509fa022c5ed4851935a26f427e853913b920fe3e286cf191a23a452344c189fa002c2608607133113060ab806709fa002c5a086690f2a177426047958f761cfc4a184af130913f60058b410cd21ee43bd87330eba1e545fc90a90802060c34384fc8f2b002c5a086690f721c1c2b2808b80162d0433487c50d9e1eec39f853d0a6e022c5cd475d9962306c390cf6f17851c1e3bd8733133627ac4e58401071a060a2a1c9951322150c4c94181936e26d2033c18100cd1b5e588909f1611019e0338c4c89c325cc2fd896e87173cb459a418182ae002c1c58c4d0dae138442a8b410cd21eec8408d2f07c6427c2c4873f16de3c2426784e7021a0bd45168be104ca060420646d79ca213865a086690f76181c84089ab13c6427c4dd44c18bf619a43dd873f16ed0e2e0058b410cd21eec840838b17b6306c2608c1487172d04334838b168219a43dc877b0cce3aac0e2806b17862efc5d28d3b080204bc20683e309f6043426784e687171eec84089ad13d6279479689bc85bf33c415d8a6a82af0e2c2ee82df00162d0433487bb2102199c035815709c21b5c3e7853d1682456457a46d7929625bc4b6898f12bd1386561897122b22c020abc667071601ac16f836b00162d0433487b90e66138436b815703e2405457b8a91159a3dbc54f415786ee19a429e82d90f861abc3e0869f0e0e1634390822504c201b454c81c51d4a0cb40ab47218b7a100455c470795423aac54946d78dae1c444e389971ede260a36bc953129e3dbc4a644e18cd21ee43998ac3110e20d216fc38b05b2002c184820f0c5a0dfc23184e10d521b5c16f860718bd0b7e4b682df12c51b5e1c586a9041e0dfc692813b00162d04334862d05b20c2423184e10c0e1ee483d87070dae28e47748d448e0f276c4e48f5d13311aa62fa820f05b20dfc15386910f0e0e6c354809a89c317d415380470c2209ec270905f1f1e3e6c7ca8e5303fe036439044e18bea1e1c23a839b006d0e2e1c5875d0426002c5a086690f721dec2708707190a17ec5938b17150625cc5a284011d4a45543438dac8e0f19a43dc87330f764394383879505da36dc685827b133a200c612479584f6214c552885118491c1e33487b90bf61e4c6ad8e89106a010c59044e1968219a456184e116ca1c0e3008b6889c320d408687030e0e1a9c1f184e10f2a0ddc4f747958f821a6c87c83c489c30ddc4de438b8eba002c333838a845f3e3c7de8fa50492097c7ca8e53045e10c42158fb321323eda1c5c2131a360dfc332813f07e20fdc2d3838b08121384190864304be116209fc37f1a4a04fc09188908ebb199c00585ec8e0f044c4f547038226272a37ccb6116ba17ec5af46d9a13e1afe59b85fb16651ade42f81c51cc2302a1eec3dd0835192e4f28c151d562efa260cf2d17d50eee34884c0819f037c06741cf81be073a110c3bb121a0882065c90d019517fe03d8ddc8b1f19ec33c862084830184120455380ba1ada266c1ab0aa5129e2158d908717346c38343778c9a39620f9c1a50eb9059e06e8166819f120406741cf834a073a09fcd1b0d7d002e2eb800a822f42047b485891a5e282450083e30c96459208ac66f0f721ccc7b4889b1461002e2e8800a80272d7c7b48a128017172c333806b0026045408b838b06ee004c333806b022a045c1c5866f0f7216cc3268e89094e002c44b804317e9002e2d9800b03e60bb43e286cf0f721ccc3dd86d5027e1334021c0430e660bb46db8d5e899b1e54492413f91da32bc2ff84cd11d2070409f86f90669002e0058a4e894f09ec744866700d60e2c337864d094e002e02187b90e660bb46db810f025e163c19a800b1aae379c10044a78bfa32ba1c5c66f0f76439484087b90b1234bc67e909f0e220f8c18587a50a5e192c5954117822a199c0358013106a045c1bbc5fd16c1045e33787bb1a2620d4840909f15e903ce08687b90ef61eec3cf908102f616246978cfd0916251c1f1804509ce133c29781d701e6045c36c849f00be018c27d883e822b199c0358013022a000c3ff41158cde1eec8408013213e000c38180138b96199c0358003158619bc3e286cf0f721ccc3e086ad0f7643942d9894100263054656891f16be33ac32582ed1d1204bc26681150cb20cd41c581db04561be438084a70a7e41c4100401380060ddc333806b12822b0c33787b90e661eec84085b31ed236840fe81f70616251c00988bd1137284c5298f6f144d004e33787b90e6638fc8548b15113a) (ReplayFast.packedGroup 6 0x2c68886670fba0dac5a086690f76439484080671a223d3c6b2808b07c6112c6978e79159a0504863408b89c613a426c810d08d2431c81e8ab908ae2b22033cac3218e0434274844b1ae9010e01c85e30072002c5a080430116019c096888b0cd21eec8408d2f07c633f4022879f0916182421087c30d5e13a408685fb01b617a44ce412d932214f45f04067801600e4021808b022a019c0968d11025e0714794412d8bf617a44f3411792a614dc564411581e614f429b8c6281e7123c4e140ef959a342c4e340db825e10340aa81bf0386121a033cb410cd21eec8408cfd1a5e01141f1879f0916108427184e9099e043403385768117192c021858700162d0433487bb1a760f8c27184cf1e122dea021c03900162d0433487b90e661d7427b8043080a19a43dd908119fa1624697804507c61e4c21086690f76138c27484cf021a1ecc033c2f905ee19a43e186af0f721dec097840d09f605540e583cb0aa5010e5fb8e51139100e6005804300722c8c5928c4d0bba17ec59340398086002c0ab808b00ce036c01c85fb0bba2c5a01cc00b0086055c045806701b61774021808b00ce16340058b410cd21f0434f86670072055c1b580db01de045c20085bd022a1eec87281db0452443c30485fb142a21ac0798158822f17ec2ee8b44822b17ec2ee8a8281df17742fd886d168a03bc20080f3a13240da06dc66706d62d0433480f3022a036c5018f691621036e2c68b410cd21f0434f8153080216f4030869b0f7643943dc860903b608a4890910f022e219c507815907c6426421b843b01b6463c0ce812d027a3d220acc4010cd21ee43bd87bb21ca1e9432a84fb1a961a1c15c86aa82a72cfc7b48a08822b16343e0869f0f76420453c8831105e29fc4f9840119fa251c0fa81fb0b7a29cc11487010946135417d87b281e7199c1b58b410cd21eec84080f30c2204540ac81530dad05661f190991a5e060c59f415384f616343dc877b0f821a7c3dd90e50f4a1ecc1788153080219542de822922421c8c34386ab1a8a072c1624153a1022cfc84f8b2a822b42043e740f38db21be2033c08b0086002c03386010bba2da2033cb4100ce19a2045c04300162d0433487bb2102022c5b285dd0bfa2d9a077c5f70426395c3538fbb0b262102045cb6516ba427c59940678f7642041c58b5e808700e400580670fba010c54b8bdb17b21c445eb85dd0359010e005803900ce1f745a086690086022c62685dd0b1a1eec87287b902a617ec55a408b968219a43dc87331876150c561404380863162033c03900162d0433487b900ce022c3ee815901162a8c2c68b410cd21ee432b84cf18a1019e03385dd02ae03bc08a858d00162d0433487b90f7643940a985fb0ea1019e0ab80ef022a1634033803900162d0433487b90e661f0434f87bb21ca05bc20085bd0c12018411380f302a63dbc54840f38cd21ee43bd87bb0f3e4204697848b128e1c4407983eb081a04bc0e081cb0fd105be3dd873f21ca05bc5278acd095e2a320eec535193105be38889f882af1f7401c411581de019c01c800b16821f7408a85dd0f2619a43dc8157045e1f043568aeb13fa41c42558ac082af1f043568a51196641c42558c66822b19a43dc873302ae04543888f6f152504563c9822f15c903be033803900162d0433486670fba0dac5618835022a0434077816f0bba1ee43998cad1ede2efa0b7c7c10d5a17b46aa841b02de060e200903682df294c65a880518d103be67285dd05be33c46fd8c8a80cf00e40058b410cd21ee4399806702de2f6c5ec8bd1215616343ee8a9705da195c19a84d3044e03bc0c141ad8bf62f720b7c0670072002c5a086690f72199c0b78c570f721ccc5a08c4d0426088402185fb187a150c55a40438f262acc0218c3882df1ccc61d812f0fba1dc456140678072002c5a086690f7642043dc806701161f740b785dd035a07745fa909f17c106b65a086690f7205663c98159154105be005803900ce022c3ee837705da05bc2bb81ad0bf6134460341ad8bf62fea0b7c00b168219a401c806701161f741bb87b90f2605661178bf681172d0433487b90ef642a45fc8c1b080213ec2688c0480cf00e40058b410cd21ee43dd908100ce1f7404585dd02b216340d6816f03bb10040c1c77b0e6604bc27d818309a20b220d6c7bb21ca054c3dc416f959a427c55c41598bba09ec5a087930c2219a40ab8043109a30920abcacf0e2232aa0a9c871218d022e045860700cd022e045800b0f262d04334803900ce1f7402185fd15d5010e3dd90e50f723a7402190c68117002c03385fd1965019e01c838300162d0433487bb21ca199c03385f505b21f741b58ac31d3a07c4036c29f054e118c8be406780720e0c0058b410cd21ee439987bb21ca199c033836b1586431c086806d0116100409787b90ef61eec87284fb0f4a42647a48111827605bc09e408b8c0232d2036c5431961019e3dc87330f821a6c00588950242083c273822107c6019c69d8c87195a43e467540678e4232c201cc00b02ae019c04584e10a7a2c24005806702ae022c270806d14ea2c7442e8b2310b200e2036c00b00ce055c04584e10982199c1b58b410cd21eec29e87c50d9e1f0c35787c10d3e43940e28ea5075e0adc53b8111022645541898d8902b2054c31481f100da06b4130822509fa))) (q (q (ReplayFast.packedGroup 6 0x55e55789ba82a727840c0853b0a6e31ba0a0c1410a7a1c5a0a0c93d0a6e290a035c1410a7a01aa0a0cb930a6e25ea09fc1f1050d04b60f88da0822f021404082a4822b17d404280811c120a8a079c48b03aa1172033c067188101ae29a897e80cf14f439840438b120dc42cf400b8016010c033851d0a4a2d0c592878108222c341f18b651a762d7a033c06b00ce002c29280430c9a03cc33587c50d9e045427c89ac822b1e041f1864d0cd61f143678411161a06fc69d84f913c903ce0218bdb08221e0460d8b0d02ad01ae03380430c9a135c3ee84e5158604346e740678016149428e80430c9a199c5fc8c3b1a2219ac3dd87c521ca1b3c03384f91395019e3ee836b00cd010e035800b0a4a010c08a80f3161a231a08ac06b0016010c079878107c6191c4788c2681e7147447b406b8016010c28e85250fba03cc0358b0d0ed229d40868e0115e503ce00587dd008603cc3b4810d0f020f8c2368a7f1c022bf2079c51d00d72cac29a8b3a80871934005852500d604540a0866b0f7643940218769161a04348638929161a1f7454440438016010c28e852500d60454326866b0f8a1b3c3dd90e501e628d408b899f1345045e3ee8aab0bba431c61e814d11d103ce00580430a3a01ac08a864d0cd61f1436787bb21ca1e2c08690c70bb6045c09680f3038a14f44748c6a825b293429b893e822f1f740e1411580d6002c292851d0086193408a8b0d145619ac3dd873f1c722db208ac64d17a21e2c0868bf10cd61eec87290c715361f7429b899080d7193433587bb210201ac3ee8153001601ac3ee80ef8a3a0452035c64d0cd61eec87290810016149403587810ed20f8c0868d2f218e2ac4208860715c901ae005851d0359010e09f800b0a4a03bc021814100d6045c00186a9171a18045c4406b8c9a010c33587c50d9e13e432680430cd61eec840800b02821474035815312f9010e005852501de01ac02181171199010e326806b00161474021866b0f76420429e812d0f020f8c6978be6825b002c28e864d17ea04b417a8b70808726440218996827f002c29185250a3a03bc035813f022e30a429e89a6827f193449a80431dd5045e10e83f3027d03be00585250a3a01ac32686670cd61eec87280ef022e2c3449441178bc6228c68589a281df193433587bb21ca420407787810ed20f8c0868d2f218e2562077c64d0cd61eec87280ef11e20f8c274810d218e045a035c7dd00d50506326866b0f721ccc17a83870666051c364406b8016149428e864d028219ac3dc87330f764394035815913621b240a68147218e0ccc17a8a8882b31e2c5868159021a431c421415987e61e2c271811f0c7a14541058e5680d7002c292851d0c9a19ac3dd90e50cce05640358183035a1da4208810d218e35b20d6c1ad03872ae429a8ac8835b1934176812d03ba31920acc5230c9a19ac3dd90e52102056426b876909c604341f190c71a5e2b7a0acc5230a3a193433587bb21ca42047d38ca3218e04343594141801614940a085dd0bc617f45ee41418282002c292864d0cce01ac0ac8183025a06b20a0c2ed028106b63ea8c16830737ac747839b250e026a0acc00b0a4614743268a9d16ea2b4c5f9876902ab0434161412d8cd61eec2c488f11a1e1eca021cf2b0f01004e08f811b0a2d002e021815500262da400585cb0c022d92005c04302aa19bc3dd908100162d7c0968ac300062d946f88d9e825b19bc3dd90e521021e043b483e3021a1e6a009c5dd008605540058b5f025a004c561800316ca37c469d412d8086055458a812d12e211d4752412d808605540ac812c82ab010c07c800b21ae05520acc6911bd60b642fa839b1ff5055602181590cce0dac00581550b961afc29a8b4f0bf62d2a0b7cf811ed9056600580430cde1eec84087810bba0f8c2e88d2f0c0e2d720aac66f0f7642043c083e31a5e300a021c043030605640b781550c9a19a43e286cf0f821ab44a28e5113dd05560aa820f0006002c07f816f02b2010c0c1864d0cd21f1436787bb0e7e1e041f181ad0bee1cf48dd41ad8c9a19a43e286cf037e34ec0d641bf89f227aa0d6cceb0c0233920cec3cb094d060e0ac864d0cd21ee483d81830d22421c2bf418380863b7c0b7c00b21ae05520acc04306a2055402180031836032c7d5815795de30520aac64d008619a43dd90e500160764561404382aa010c2fe89be8087010c06581550086002c2e5864d0cd21eec8728769021a431c6ad875082ab1774021414185ea2a1a021c043001641dc3dd90810282054e3c083e31a5e22aa0a0d0d70015036e0ae809a8087036c00581410c9a19a43dd873f21ca010c0ec89fb095e2a420a0c64d0cd21eec872804303b22a7a06dc00b01b6010c333836b1862199c2f680ff0bea00e40f888e7157e14e456f8ddb0f0d010e32680430cd1036e00585e90c9a19a43dd90e521021da43c0810d07c6431c69787fe80871eec8408df11a5d00e616c85f500d9002e01c85e30086036c0058b65007217a4381412d96ae14e459a40db81b6010c07ccc372311036e3ee866706d6010c01c800b168219a43dd8d111e9e17a406d8b5d0bf62d8206dc05f08421e7c8408cfd0b1234bc245804507c6138c26784d908d21ecc81e81d701f20f3424f875f08e60fb2021c0390bc6010a045ca8f0a722a2a021c0430072) (ReplayFast.packedGroup 6 0xf3215ec35508390a0e18c82bd086d0286050821700720c7c037867f0bda08be68a84e4814310f4050828300de08bc1b1803908a242641cd83011a22388c147820d0647100428d9036845f0a0c01c867f045e00e415282828633411473e842d20910a9633f86810ab6138a141c06f06c60b2a037c06f00720c7c1b185d50366002c141406f8072172c05085d506c601bc7b182a5087a0c0633f8318854b002c5bf839b054a1da4192830102760f2a152c419054901be01c80a10baa19fc1b1878100de048c1c0832300e901be037832487031e040058b7f073645ec71142bd8866109473f41b3853613920bbcc8913d233bc5348c19038a0aec230416b82d60e441c68b6e82d72bd41c48b0881430d8c01c838106fe06cc10b831f040a085422980a11a0a24b2050c0a10986139c00284d909b6135c0bb80bd07160af412b816a88a70d8c00583810aad06ce01c867f087606cc117cf19064906ce21d85d5079a115c01c845306c619fc21d85d509860e6c340855b0ab2138c0d9909915f208bc231c25d2015115e01c8363070204c2229c039087619fc237413182623bec29d8e0c887b3424192443b86c600e4194c3810651106600583170cf620f4091811d05061662190c32103350bc617883239c163122044cb19146602245fe4321a28a02cc87743199c16160a17fc0c91cb50a0e49985fd126d00e63ee8038841b2c2c1c890fd16e101c6835820c80db02c42464039807201b4102821500e20c8c184801f19e62302038c64106321392036c03906423494320863505fe01c403684e3091a02e405e8d8d0afe160c2b1843d215d01c619082ff0c8200e41b1806d09c6123405780bb0efe175c225841880db00e419090bb108a330a01cc03900da0bc4075857d016e01c405980af04ae0c8469286410c6a138c14190af0ac5077626381dc87bf41542f790028597002c123406d80da22da152c00b0736058c5bf90250a36425c810422f8592083e82c8e850856413a036c06d018b344411d406d823a00e411d82a10e921df42be8691232500e61b18039015e350c1788b73017a02e42af8e231ae6215c43d8880807303143d3863b041e190431a845700720bfc5f18123118211ac11785d50cea19f403682cb136609e4152422f8bda10ec31a8e1a818b0d8c06285e7065103160628257045d0ca60058f02845f03141028215045e00bc05883290646139c31a83d31aea42bc09d4329840a0854058821706c60e6c18c823b005e04ec09b80c71f9216fc2f6865b07be114a062c36307360ca41908d250c8218ec31a82ff1c3e268406282f1008e03ac07480b3016e138c1e9855f215e118c4d88a191d82146c29090fd17e50316062823a88d7190462184e2818b45ec1508f25018a02cc209841888c7402c10e902683ab07547424039841e174401c445785e2011c07480b507fd114e32d8f24887700bc09d823a82e7031405982e882d70e6c0b5813102e510de7428427209d106617487de8813106404d4379938214dc63c436386c610241bc88b6881b1564206441984a20572206c1a9208510263fd8409040a0d8c01a83791b4e047479d8e1e88130d8c85887fb006a330c85d44059dbe17f44ef43ffa2c20a721e5cc3f1e8d0dc63c0839311bd0b7e88d841905be142a0dfc1bf1dc10d962c1857f01da12941a7c497098d0c9e288802f08d1075682c8431209105ce0b981d5084e10c48264173a08e39f4215904482d705ac6cd842702e61b6c193817f1de50c9e77f84271e010b7e06382a085673d9c4138e3c806b1f7401a42919cda406c2159016841b318461984ad18a500d61b18034811304bc04441e78c821364460832683ab39fc2118e82806b0de401a82f1015e369c272811d03aa00c417f805a83ab0de401a82f101660b84057817900e202d411783a306f200d417882e1078e02bc6d3836509c60fc433b909505fa079c2f641c39c4e021c1ea822e837f10d42158edc80b30b241e5403586f219140df8695006a360c85883290ff618ec17f8ea900b2310c15985f8814f070c4f8405983aa00d684a8379014e01643fd820d0c8a06fc053805906f20a2c89585f91d520a4401a834e814f138c3fd8da6801b029c00641bf86f206fc858863b05be35643498619078d0b7e1bc81bf21620ca43fd82df18863c741b88f0285bf07540dfd09505be06fc10b85ec85bf000c2ab402185be00821f6c46b1bc20cd2106c20d07e208ba1e6cc5b123108be204822e85bf3e4c16f41499fda052479a43cba06e370473c436586f20d947df42b385c6174415943bf9cba3f642158fd6871722ec4528875102e1fbc08c88ac870f398c7f9842b1fed0cb68138f51065a3fba1bbc7ab098d0dc633380030bd90d46229857e866b17041ef90a31dc50ace15983be85f3146c52a42f7892e15fa178c8ff00ea048c194428b8d2a3bba0eec28b03ba36c473b42df8a42146c65442c9859239dc2148e72859310b42bc41bf86ca1a3c0df8674843b400410e42b78a9240e2117c8c1064508962548c948443130c820421d994e152c73a41dd9b2a108c73841d981921a720ebc1bd1c6e03241d141bf8c5e06fa0ead0bb2161070e29b8cd2837f0d9434786750c663c74271874d0b5a19142fc41ad8a2e0b1c69c415982b2181c0ab4183993631cc2998c7c82b314d429e860713a1)) (q (ReplayFast.packedGroup 6 0x21e001808900723a6c08c800502e6060404382310141021e0028123011200e418e8681010e01d433f80ad0b0504c6098892907d20de20c0c0031e06022401c831d0cf6000c74d8119000a05cc2ee86fb05fa067c13b867f06c60c042c180ad06920d147118181028201ac00f892904ca146c7ff418198460e245e54173811200e40028123023a000c74d811905fa0d8c0b985ed03de01b20b9c039063a19fc00185e302e50016044803905fa0d8c87087370cf6081410b82150302197411f834d1a8600120c0c0890072000c74d8119036505ce0b98f0282d7085c2c9859511821cda08cc933101a223c41688e30232244202dc3790a7a11da00fcc6d0a6a3282001c0031d3600da001c003042e00dc1ac8b1b0d02007c7dd85b10bc6177439b82fd0f06164c091811d00b5007e0018217006e0d6439b8057163619ec33f82fd0f060d8c184811d07e6007c2ee8d3902e63e4c0b541738afe41a41a7858280b7230437190a3015e0e2c03a81dc803f007c28b40038006174402d412b8e3a0d32056c61f04c1021e17283ba80b700dc17e80030112199c1b180ad0cc6135c0b1812b09ca04740b988b30302016c3c083d307aa0e4c693850d0cf219dc04d8f8b010d060633d819f0df60d520b9c5e90005058e3318781155a17a47b1837102b32bb404d412b8f0a0d8c2f48eeb1dbe3bec48e864714b60fa44c08907030102b60568089000600dc3c2812b0efe079a095c363011200dc0568785037e181c76f40ad86c6022401b86470cd21eec8408785000617a44558159078a04ac0568bea825714f479689ea815b31a44de8e8d1735021e0de836c8007000c01b82fd015a199c04480b9040a04ac01580870b36102469c412b89ae139418f8205023a198c17e87810386102429540b989ae0bf41b1831d0cf634e427183d90b3608c40b185ed08960982056c03705fa02241b181730256009c05c8d43047e02b2095c173042a0814095803701121e1405884e509c601bc0f3c525125105ce1b180370112199c17e8737063a047433f81ef03ce02e405e856302e507be1188163224617b413086332301079e3338089006e1cdc050806f0bd906fe29189db181a32947468bb6833f04740918033072602820b9c57f1089058e0b982a923fa18c40f7412b8006022401b816306c607c43c2812b115505ae0b58efa82c700dc044878506c60c7433f816282d7191c33487b920f63b7c4c08da30bfa08720b1c6470cd21f044df818902821ab483890bd0809001614d800505a242fc18b412b825619a480a87bb0f8a420436787b119e22f0c5358dcd183504ae31285c281130d6401b405380a60c8201bc0370bba0d8c044803906ce029e0058b7e8113029c1b180370d521f7401c836702c615740b5803906ce058c01b80a70d221594044819f13e2201c4058949025627a20cfc1c51e9605f20b5c36300720d9c0b180371846181c2e88c1e82c70d8c005412b85ea194c71c82650e821d0c366819f0dbe1a843eb82b90c161964199845d21aa04ac293854c814f0d8c0b58037014e18b4131827b00720d9c1b18611037e058c5de8b5b122e304c48d865320de0bd40cf87410d9a1cfc36f87d70eaa0ccc86a83ab02561244724416386c600dc053862d04c606fc0f3827b0c2207fc01b803906ce0d8c29285e902c507fe3e690db09221eec3e2873f0d9e0eac1d480dd058a1c7c0ff87f106ea218c1b741ff95f621f443f8bd283cf2dd45878647234a0ec20dfc03906ce06fc01c836706c6079c28f81630bd200da0f3c56917c905ae0b581d59c1a38520b5c53902d506fe29c853318f1029e3ee80a681ef03dc2664177a01e2ffa053c03906ce0d8c01b85e90ba23c0c32380a70cd61eec3e28efb00d625ac0c181410e7e1b3c46c8ec4814f1adc0538aff185a2344445413199da181c67440a78a4a24aa01bc36300720d9c00582470b960d8c01c83670596175c01b4089931614f45cf406f87de230201bc03906ce17b401c825f0fba00da01fd02b199100de01c825504b60d8c1b3803702c61da43b584e91a220dfc1f186fb1a3e002c13b80a702ee0224697878f01f201ac6bd8140806f00e4037836706c60e6c0b18c3100162dfc01b80310df60a0c39d8417093a15f201bc363073600e41b3825504920c5418d825b00162dfc01b80a71a4a30c409d8163024616cc18483350506132401f8e910262346412c8278826309dc1ef896105f100fe098803f070e0efc1488d1f067a074c115827b07421c04890820f0a7e1c8c0ff840b1ca500fe01f81318a3632e42fe8cb680df00e41b385ed0072097c01c836706c60ca401c825504b60d8c1b387dd00dd00fe1df8291070e074c11587010a7e04c401f8288826306fc708406f9a4a130c1cd816300de1bec68281e70672008409884e50772083c18a83ec80df058c1cd84c306aa04c40ea403980de17a4152803900de177468281b2862f14ac19242a589d200e603785e900de179c01c843b060200e433f806f06320a942ee843b062e19ec1b1805707c60e043328ff08703058c1c0839b0efa0a847114381851e2dfc57f8d9f0c8e149479342a5823a1e0409d8039054a0d8c340806f0bd20e6c33f800b16fe388c705825d0c450d563c0802086331744037c31906c601bc2f582ca8633175c03740a182461452037c06f0142) (q (ReplayFast.packedGroup 6 0x1dbc061429b818612ec6f642918cba3d02144c5e100b50a0e00a8194821741fc085400f801e42fc09c41c794ca071c4a442778cfa1a041e3427186fa0b5417082710216446407e870b1f41066608f819909cd09c616a82e11a520eda12cc37d072e0f02107c6951c4a3d14107424d8cba08f631e86410de908ae1dc8cf8844b00641dc8641224507be2c3831080e301c4671822518c106fe02a8222812f025c0df41b5a26248041a641b38e560b02042c0850739060601683030462448a08cd0e50e7e0262045c003011503066e488bf092e12fc0ff81b7023203020b9c6931f3103060ef83c2813310e479989148117022c29180c102e609ec04585390a662cb404c8b9282e7022c29c8a77151605cc3a54099a1661ee439987bb0e7e191c1c887270369022e0458099018206040d985fd21661ee439987bb0e7e09ec5ab8bb9072206d64c78a3b0e9d06ce7bb8c808303026404580c104f62b842fe8ae114fa42cc3dc87330f761cfc3238a8f07220bd411541738a8e14e455d40c181322af47b481728133055434a818105aa2e0404c80c10afd02660c082d5011605545c081d9013206f41d180b5098e22fa0c0c15503020b840ff8185036e37220c0c18102aa1a545c0857f117e06f425f81188303022c0f78180830b07fc0d990ee830305540458b81013206f41d180b5023102660ec86950f1202641bb408b82aa1a4c171808b0bea3e6406dc49301b5022e2f4859d030a313404581810ba242cc3dd873f0c8e06d47b48727131e29aa0dacac31c72450a0c0d0b30f7643940c081b5238d022e85987bb2102022c7b48a27213e28720dac59d0302283429c8f69140d06160aa82e30d262e040c2815505c62e0468182d303fe06d408c422b876218045368330842f1bec8bc421581760816455815580060552079c2f301e50556033814180d605042368d7e82830f8c177864702aa13a207cc153017622ac07c835d0d2a1eb407c8d8302810776001806681f3000c05d864700ce19ac3dd87b9210222ac07c8d7f05da010a0a0d0b30f760504461806681831a540de85830dde12e406041b1a16a026c0de82ad1cf60ed431d81b10c5e2ba41d1416381be143a095c6e9117d03de24880f6824734346cc411d84e2101a08cc20503fd02ee2e580ab83ba178c091811d0bba04ac05d85f70706045c0b18217000604ac323866b0f7241ec3bd8119023a17dc1c1811702c60fdc09183f1058e02ac10a845504623e1c13185fd1586149471589748233046411e822b049a14d4233424d996a33444818c20842f0fc41fb84d70cc62ab41ed8a41049902ee2ee80bb04b209dc055c6470cd61ee43bd85fd214a085c29a80aa84ef08f429a86c484b314941e640bb824604742ee812b0cc61e04556876907a20fc47b1811b049a00a405780bb1aa20e7c03a82e910f2026c12c85a71a71096619b834104c109361f88159035908f66488607191908ae5d38bc5171a440c5d8421d85ee160a10ac21517b6181c5ec4217991631d48818c68842b14645fd860117ed004e31e801309cd04ae2f1812a83cf0fdc1f881ac825704ac2e581dc837f047c0cd412b83ce06fc091812b06ba0b84712820f83fe0e5c102d119036727140d941ff86fa26e20f7cdc9117e03b41a741e7837e36a420282e3037f172c08e8123037e077665f8607030504762ee811d137d074e93b88be83a31da41e884d71d2a290409241c386ba09820dfc35d116906ce66688b0833f15648219037208239e421586b482af149442d41238246055c0b7418194ee14e453e412382ae048c0058cf504c6193433587bb0e7e0ec45ca412382ae048c005837d0006193455e866b1b9e1eec65f8b95021a1cfc0b990070e8d05ce8028a4482af048c2ee81570bee002c69a82db1b9222fc31b849711f6395a0abc1230016372445f849702ae19e434a837d0bba178c1b29193188e131a0b5c2d502b9058e72b80130d4d055e58f86371b9616c404d907321ee0742098c0e9054d04ae16a85f71a6a372c06d41238bba26fc2e5811d823a15c42fd8156823b14f429a89d10bf6274a08cc5250a3a30f205cc20d1362100414740ada17a41c2050c1d30122378a04fc6630c86143419d809a811304e411d4087872601b2015c0290056166a037c489125e09aa036d0a1049900de1f380f2800b027c3748622800700142ea803706b20bf40028235000601b432f834d06c6350c00282fd06c6197c1ac8235069a3aec09a8aed0266048c498400386c60014036865f006e0bf41ac8235069a3aec09a8aed1d36000c3e48737181e2034416888f19fe24ca029c19b00a60652036c03706c6001433082fd011208d41a68ebb03722bb420a4039847a04ac03a401f815e01d2002c7dd01120014001801f0bd634043c085e30072135c27285eb1d3601bc10285e90171007e00284d7011200e417e801f0bc211bc33b83b91a723c8c3c0401f811200e400283631d360bf40018119003e17b40b18f02803f135c58d816b0cf634da002c0890072007c32e800505fa0474891823f011200e400f831d0cfe0d6a00fc003011200e474d8119000a048c043820500da000c0438005011200e474d9139063e1bf478182470d220bc40a08929003e146c34884590d06160c30d8f04810f05cc2f4800302e617740c08131010e06a42ac835520c1) (ReplayFast.packedGroup 6 0x406406a404181c63c7a01dd06900763e440208fe70a0a01361648fec808301347f280e31d8601041448feb08f213ac04987651202058a01dc4eb009a3f941448feb1cbe01747f3803b033901762828148809b0a247f584851fda01cc02e80070c6a1904057804d019e14341e982c721ed033e003833f21ed01ce7c88fe304fe397c0268fed00e63b0c03c84eb000e09a41448feb016602bc0a681471e0e3cd428282a11fce0b1c03183c90239017672f81511f21001e0038f90802b0a2423d8fea800f001c13f8e5e800f02cc0718ec31f22001c0bd818702fe05c4783400781c63b0c1448feb000e3f9423c80e91fbe09a406a86cb0b9e0eb2003c0071fce017405b8da507a6110409c8416800f038c7618fed00ba0a247f582831fca001c2388274800f0a247f584811f22038c7618fed04d202cc06787770eea461448084491e0e058c003840709d613c400a8f3482c7038c76181631f210a0e7c880e31d8609a41448feb08f2010406787770ec213d213acfb51fd1058e06680b308920b14047405d85123fac7f7805d0ad63fb202ecfef00ba3f9c0b18ec31f2201e403182891fd6120c13480cd016e07cc3b984b108e2467c7f4416380ba3f9c0318fef04d20a247f580e51fbe3e4413a8fe900fe184c0b14275816e467a02ec05d1d8601ce071828280bb3e447f781a500f20a247f5848304d2033402e86d10ee609d4258405d84d20a2402e8e5f00e615f4457426985123fac05b8da508423fb421a842f0852397c7f28fe701d2038c1e98fdf1d863e4420b86130aea09a47f782a9034a1bac159850100be3cd2134c2891fd63fb42148fe7085e3f942108f9104d20b260a38f34858b0a6c78342a985123fac7f6842f1fca10d472f804d08523f9c1e980af058e3e442ba80e90afa0aa40bc81d51fc50ace1448feb090601e406684b504eb11c413a42a9816602d405782c707450a6e0bd817f02e305c47bc428981d60a0e72f8f9104ff05447f64275a16a3fa2138cf911cbe3c7c0a582a11e0d09361638352848b084c310423d9b7243ba10dc121043508e61ae87ac8467333c29a8c8e81a7034c44c408980062b0a017c4210112426420d8253005e04ec159422d8bea3c3a112cac70a722b8a00dc01b1b8908860978f4b1225087e329833121a64352107c2ed071a3fe20f0c4d70cb61e0427283f105be3c920e3c01f11cd06ee10980ba83670e241558f6913da1aac06e81a50c023a620d4c1f9238e1cbc34b87b0803f07c405d4017802e007a0cfcbdf07122e3a0cdc21f041600ca029c4e509d2136c0294169837200520a7c7bf09cd050e045800a827313fc375410b83c2000c111410983f2000c54241039b5609fc0818c351b7d040e13f8e131c2d034e4ae8d1681a33c5c1de814f028638ca044c41d083602dc70140218112175401040898112034c01080890bce093432e86750cfe089427180f90236448c0688047058a065c059810881a3130c06883cc81f33a5409282c70ea5034e010824d09c902260698f93049608d411880f90206047c08d851521320222081c4e909ca426426d8089833e131404440f9847e0852069c0d30bce0086010840c81a708d42f6823101a602c40a9811f0cba042c0ca867f0ce9034e11a8153098608c412583cd09ca047c28a80d1a1320b240cf40bf86ba001405f80d321e20d7400280d1017e034c2e580ab0b5a138a05fc0050bc6001411a80bf01a300141ae80d10552083c144800481a317841ae80210bba01c411040bf847e02aa002c35d01a21a5400287b7020603e406983b9024a03ec1a58395017d03e6068800504661a5407c80bf872e02fa07cc35d0f6e040c34a847d046206fc2f580f900b5040e27284e90c66136c1fa818119ed03461ae800501a2040c06991808207092c068c0d1000a04e41ae80d309ca040c1cb827102a5040e1ae82e105aa0d2c08180fb02d20df408f905a82d317ac781812500aa03e209cc24501a300142f5835d01a209840f88f6b072e034c272810d002a156409c8d730c8e19ac6b18a7a81a718cc11e40d18462001406980d102a504e62ac81a91ae5034e7b5832f06ba35d2068c11f19f1001606880d3000a1a541ca83510b0503461ae80d1000a1a54069839702720ecc0b4413986ba1a543d68661030208d413082231c8e006402a813881a3034c00290dd072e0e541ae80d10d2a09dc2f690c3053504e609c8df909cd041e10a805a81a7001434a90dd06ba05e417182cf0b0615fc08381bb1c9e17b2068c2e30bd9001686e835d074a0084002817b06fa03441cb80d3008e066c08f807505c2095c8a640d386ba0df41418db281a30d741168ebf0bd9001686e802106ba0e941958005008e3b6411c83951f4a03440e385b30cc208d40c08fed01a609ec16a81b32025034e1ae83a5065609cc7ff8df722421c8c06986bc838f00847d280470bda0b8c22282751e0a071c12b80f884730d74010822d0bda0b8c0bc4005a1ba00841ae83a5065639e416885ed0c221a4c171901302f20e547d287ad04ee09d47ff800504723c147f681c7047e03e2168c22d072e0d7473c8fa502963c4c00a823a845b0d7411a8fed0cc206042d983a5065640947278179045a040c16a913b0e0a3e143bc8ffe858b01d46f289ae8507040c14142c1828a0a72154c5f7042633d49008ba8854b))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7a054c33b23fa4604130409f8ed2135c27183b902bd01663b4805900ae00c409980e91a7200ac6c18eed01aa07a43c0844b05aa070a02ccd8300ae00c433180ff09ae19e433b8637022e139427183b91ec6016404d82db072e0e5406182a5081e3f8404f834301520572099c5d700af1da4099805701d2135c018867902ff1f2c46f413381d2015c04e85f50bd9015e1e880570f0203a433184d70dfe143202bc0ff01d200c433184d702661e0402b813102a63fc20afc00300b1054e0a983d519f5054e0b09163013504560f689a881d3178c1e8803109ae03a47888d390b2603fc2fb8213022e2e12074cb0d0c6e1f6c01884d709c60fc47b185cb0136135c074816121ea01d2074c09b0c6e045204ec03109ae1e0407483f107e6027433b863708de17247b1809b022b027c19d86e481d31e04018809d0cee18dc237866309ae37a47b1843f013d02761b0809c816b2af45ca84390e5e1a5c2cf8cd70c0e336204ec0310cc61e041c98d390ed2135c1dc80ff0006016408d815708de061c5d6867d03ca07b40f4824d053e45ac1568135073d01660bf812480631e0418283030c7e18ec33180ff07a202d4040803303ce0f4c1f7803101d208e416a835d0cfa1a4c0bc8e1d1d660a7a018c11507a20c0c18280b5010200cc1f783d3008e18ec0f384c907c60bf4175866309ae02742f382d902a6043401885070a1a37a47c58341067e0164130806903e2057c0cf8e550c4e2af2047c233178e3174047415387a20c0c18280b5010200cc1e980ff09ae06740ca811502a502761e88303060a02d4040803307a6027409a86a4813b04541e88303060a02d4040803307de130c1e980470c76079c1f182fd0cc6135c283850d1bd20d040f9805911de219404e8df2822b0f441818305016a020401983ef07a618ec0f382fd0c7e198c26b887912ee37a41a08deb08a223aa05ac3d1060a0bf426b80b507f61da46a08124816b198c26b83d106060c140f0803307a6143419b8341022a0bf41f781cf07c618ec0f581f300ea02d412b83fe83e7130c02c826100d207c44158d3d109d07ae33184d707a20c0c18281e100660f4c2868337068204d408a83ef0986141c182866305ae23bc03a809d00b20f320f0c2fd060a0f4407f8bad22e9073e18180ff0bee091208ac30301fe0b34109830301fe0b342fa82fd060a18ec33184d7022a051416c83d30546141c2869161026a03242af41c9887e349a0cfcbdf033e2adc62981cd0e5906761828e650f2243ba098c047026201d20c3c033175a04920bfc17f0266198c21f84de82ff000c0e885cb232105d6806901f074e3e7a0b8c65f09b905a622d85d30ecd048e0918ea282af0da401740cb9a1a367a017c5e702e2000c0ba816902ae032c2ea868f08de4374541812f02fe100428d802f1ec245ec78d417582d21a3c237800315a105a60ba816882ff17ac43241758bce05d40b881570d1e175423785eb0bc242640348323195d05d61f18171019643740ba85e702fe360450a417f8d1e1eb20bac2ed02ae161c1f180cb1b160c3a0b8c60102ad05a63478dfe82af055c2ea818282af1a3c33a86330f6e055c18485eb0bc225da0abc0030baa179c6ad8aea81df000c56740cb821a1a3c1174093812619ba022c00315b100de02280370a6a03bc28e8c6901960f8c23640cb89d23eac0868ab91c022e42022c0370a6a055c01b853501de011405d80cb0f1607c408681691ba20c4a0b4c51d1571011601b85350a3a319201bc16901de191c33587bb21021ee40b8804311e233f417581c90cd61eec8408cfd008a0f8c3dc80430b121e7c28e8ac918c623947b4916505e611cc01b41718a3a32720b4c0ef02d2147464c41698c8e19ac3dd90e50176032c0f881690f160434189851d159105a605d88a9040e08645e7851482c710e45ca40bd80062af204ec0bd0b3202720a5c4d71e4905268e38b94827733f45614139921a086a08ec8c30eaa1ea42b940218cba199c2f583610bc2008433b86748223000c1b541098bce219204bc5df0f0204240f040278032009a025c383012d00e6025803882130fcc5c3410581f201a2080c01f238d03f600f90c881f317742e583cc81d30d7c54040e596aa0e3460640d589ae08aa067c77d0549017602e8a16819b07c410a40af83e205d202ad18b1e4100561f9878b00aa0052049c7bb21ca0c4c033408f8c0e2b0a039ca490c0e291a02ec10916c5013e1eb82a2809b45ec088404191e22b0a018c04f01fa0634092401d80620074111403d887e4262013c027005a232a01dcb7f1f39001e0038f90802b049408084e2800f01340038f07029a3fb2003c27f1cbe001c6f280fb0f0205a414c813a800f02bc05980070c6a3e4400a8ec301c6397c01d817b029609c478382fd009e03e201dc007002a3b0c0718e5f01ca3f7c1448feb00763fbc2418f91034a00f42a286bb1fb607ac0208105016602d40a582711e0e0bf40278273012a049201ec0151d8601040728fdf01c600ec7f78f9105123fac00380b3039e0e9c7f1833f04e1005601d8fef1f220a247f5856f090609a40668079002a12c43ba8773120200f4047800103e500f601e8f071f2202cc14d403d85123fac01d8fef1f2215bc2418269019a00f40c3805d1fca01cc80c808e80e70a247f580b708e235347f4405d88f2) (ReplayFast.packedGroup 6 0xd5c6c18e2f02163b1c7be8d47031a43ea011c0030f76008c0168ac30f761cfc017ce05111100b62fd85cb0f25008e39f80031c1e212200ec01b1f8a1cfc001802e80370124011801d0035008e0118031005a000c407402d8062008c00d802d0a762092016c0310036008c016807b00f20714089818b0dda0b9c6858d33102100c6018801b005a01e403e81c5022601b46b780748063000c00d802d0bce214c0e2806c8037006c041801b012a00c44014095803601e402487eb00461f8403e82850e2a1a6470287e68063008c00d87e1005a01e403e85dd0b9a20043c9881903f2161c6fe8718805f20cc702886e8047008c29b853d1189008e00d80950ffa008c351802e804700b4346801b0ff2008c03d807f0a6200c43fa402f8e8a00ba04ac01b0a7614cc3fc408380061f92040c07b00fa22343cc88a0805f006c024807b00fa1f9c3cc87ea803b14f4449401b8036243c00e801b805e006a036c07900fa01b200dce19003500be024807b00fe01f40408383004a38ec017829501063dfc0c68f0d1f2e0534804402f805e359c041c68d010500be346857f00f201fc01785ff0706009471d8293051a3b3413d856502f6025476d81671d79025671082b1073219741ff402f870600bc0cb4083a50e3b92012c025225a020c8988279013603248cf4083804a46c403f807d1a9236f422f85c51b850206346807f00f201f40408025235a348c6de916f0b8a1602040c049000617ac0408833106e203c41d80830bce214a041c07900fa12ac14282bb0f461852040c0831c76020404a85ab0f01025604080878d1a255a040c083010e38ec040887310de025438c86b90dba1ebc04b888d0be61a142e688831e5a1e4a04bc68d0159025603c807d1032220c142808f8bba2232041c0830d1a1da43c08193031e160c23285fe8107021c040808310ee146c439408780f601fc40d88151c0a1d143518531103d020e04085d510e621dc03d80790f260af42008edd03223e22040c07b00f201f47028c5d0e8607e41fe8075050a178444b40758bce1784492406d850a40fc474404982ae00b2017ce070479008e0118024805b243c00ec53511c1006e47a8535119100660018f691579005e77b85671b45003e00b85d10bba0b8c34987130f5a05e41be800f003606fc13082370475003e0b08d75037200641a1833f068e0984007801d09ae01b200cc1b9026e00b400c832f1b5d005e01785e904ae005c02480471fba041a00bc017089a01d405980b70a1101660b18abc80af00ec013800b00b5013e1e98f208077135c27280ff0056013c26b81990102015c01380590222002c1cd8b7f204a39bc0a8803a80b3020c26b84e3005601640908057004e021c8c583f10cbe17b2043c0270ff6013c26b84e300b2048408d80ff033200ac019808703da33d402a40878106197c26b80ff009e066408d87fb0066138c01580570df6082c05d82468107135c07f802b009e066404080590242043402b802702e63764088800b01060e6c5bf90251cde10d430b902281072f7c6298b29041e2ada040c07501c6065a02cc02b004e135c3178f25064e026c87b870d22b6142c0d88dde80af009c26b865b0ed2055c79280570736457202bc7810ed2009c32d90d7005600c46f780550b92025a027c02709ae020c1338769023e046c0c6804f0cb61e04286907307a600c401985b50cfa0452027c7690242063408d811f010600ac01384d700b2015c32f8599009e20240b0883d060e078c0f689a90bee211a027c0ff004e1da40c6805900ae013c005839b01022dfc6e9408181061da408f811b0b32197c090818d004e135c41e830703c61642027c17904ee013a02bc78100ae00ac2f6876900b2046c08f802704ce020c01580ff0bee0fc40cd81310475016601381110ed2063416a805904aa0a7202cc02702221da40c682d501fe0f5c1e1867d04aa249a02bc2d90ed217d40c680ff054e046c02c82a300ae009c1cc80810d1619dc0f8811f0236020c019812102b6002c13188db2076023a040d08b047a026a02bc69305ba22e2018c0ff0056363c4ab402b804e10442f58027005600c404580571ea900c602b803080b3482c153405780561bcc3c0402b81fe00ac02b8dd90bd6009c165403b873600ea02bc027001600c42f580030f020f8c0138233044a367c3cb87690d82043421c90c7160900c62f5878107e6000c01384d719ba242c01885390c922d4c17691c9058500c659891c91ba900ae01387811ec6026c0b5839a804f015c013878107de00ac23484088057009c01880e900ae1e0433184d70bae021a013c0e9013a009c02c802b010205cc2f640818cee08e2015c05704aa015c07484d71dce198c01880392142009c0438d390056145202cc0270006074201cc03902c1009e07484d7006205fc02b805909ae198c3c08879004e095c0a9405989ae104c27184d700ae3b9c07483f880af03a4018866309ae04cc02b8029010200ac2c7864280af015c04f878107de135c3858769023600cc11884d700ae1e040e480570f02198c26b8059087e143202cc057013e1e0426b870b07de016409a80a9049a096c26b805700b2027c09a8031013a03a43b490d70f020fbc099870b023600cc3318fb502b207b408680a91a7216141f182c1045a315404a82b5019e091c05a81831a76)) (q (ReplayFast.packedGroup 6 0x19207bd0b30f7241ec29c8b931de2318a079c069180903360dd8030803f00c400f81bb019a03cc00185fd15b503ce04480cd802a007c1c1827b006201a485987bb0f3e1cfc87290810f72191c0668c07121233446638da10b1234bc0fe83e318ee1e9404c83e708e603cc29740cd81ee00c40348015003e0e0c85987bb0e7e439404c80498bfa301200fc049019a007c07c85fd14b903e60188f690bfa331200fc01f009200c485987bb21ca03348e380f78bfa2eba00fc01f0061033606780498092000c56d404980620c24024801f006242cc3dd90e50199035e85987c50d9e1ee483d87bb0e7e433471582ab1b4647dc0d580dd092209f2066d1c7176101a603480d718f6033416a806901ae2eac0018ad5006200541be8b81070a03da066c06901ae2eac0018ad5006200541be80cd14b103de08c8fc4819b033466240d7806200541be808b06ba035c34a8b07051609640c240d780062af45ca8069006242cc3dd90810f72191c65f81070b2d01a60348031002a06ec2ce800306fa177456d8a5f19a20414066d0b30f761cfc7008f330e8d01a601880030bfa2b0c07e8bae808717a40324031802a00c401d8ca10ca2000c56e8bb305de03346648cd30b12010c3948439021a472427484cf07c616e2021c0cd199200c400a8cd30b1200ec650865100062b745d982ef22ce133c8e484390e5e1a5c021403180062b745d982ef18f214e40668cc9002a05ec53081f9061a1ca483d87330d3201a40188b5080d3194c1c890ad00d246a407b8332806303e4032800315ba03346648a6103f22ecc48880d707c617a43c084e319aa18e4002803081af000c56e80cd01ae332207ccc79019a33241f4800315ba035e53081f91a7a2eca066c5dd19aa17f4669403195ba302415d87c6805f1f1436787bb0e7e439c8fb80d721d1005600180cd00ca00bc10a8015006103be5a485d9169d00be017805a819b00bc02d80ef03ba044c3238525019a39aa077c0ef005e275c00189550b9605044e740ef805e275c29281171386275c4e880ef0656100407c85650c8e19b43dd90e52102000c4aa810b139e161c695828103b608a425b87008217177408540ef800625540778030822f00bc4eb86470006149433687bb21ca2554210876903a204348638968805f00bc2ea89d10bce042e30089d4805f00bc07c810b0baa34cc2f38d97022b2d2c3008b4e805f00bc0c4410b8bce000c56d85d50c022b5a084c0dd00f1041e2c48724820b2ec4019c5dd175500be017815700b608540f890c9006503fe52e8f69198900be001802e81f3080c4e640ef838e25a2018c155006103a62ee8ad481c732642ec8c9e81ab03740d28078817f10bc03240778c0e01da04dcce50bfa339a03bc60119d501a632883910f690196032806910d101d600180be80cb1754032406980ca18040844065913e000c03280f900d201dc56185fd00ea219203bc89f01f201a40a190b30f761cfc87280650282026c1c1807500ee21942fe8bdb01322e2a04dc89f01f201a43238f6921661eec84087b9147e34bc2c483e322ca026a067c0031ab50196082889f00060dcc41585fd10ca1744032898f109d02661c48098818733bc56c8bcd14e207ba05bcb951e7e328a05ac0cd238d02b617689128157052455e40a981de02a46558a5103f202ac5fb80ad19660aec3e38ba2815b179c0548cab14a208cc0018f69159d02a62f080a88157055c0778233015232ac04590b30f76281465288c314a20d743238b07174600dc8ac89c8815308cc0018acf21661eec87280a9238e2e8a054c1f10155027e46c8e9c813b190417586f68137286c0018b8f00d23da454440398c7600e46c9401b803606ca04bc01b0a99025600d8240811f006c88e408380361b0a040c01b094501fe00d920480fb006c8c7407b803612ca03cc01b0ed901de03a88651ed20d7403c812d00ed01e62fe8a3e80ef2c1c10a40758ba2000c03a8ac30c0e2aca03ac07500ee1a440fc821500f228f44c78a1a80f317d47cc82d901b501d6001807480ef000c0f880759f8a4204872813b19fa471c5c5406d945e073452b40538baa2b5a024cadb14be3da4663403392fe14f45c94031939e14f4638402f957614f44aa402d807a0f72012c0030061008e31585ae803b0434029401b8036235429a89048037006c00e848b0f421b7469783e30f7a19bc3c08036803b006c00e802300f601f485987bb0e7e1e644444023803600943d087bd004500962fe801b003a00943c9807b00fa00b42e390b30f761cfc3cc8882805b006c00e83a521661eec39f8080804b01fc03e858d0be1007600d801d004719ac323801a803b007401187bb000600bc47c8535119d008e04780030f761cfc70285dd15b1007600e80230bfa006c045891f003606ec01288110f761cfc03e83b1102900960168003004900b63dd86d500fa01e414381f10e7e381400d808b0176220a012c01b01161eec36a807900fa212409f80bb0035008e00d87bb0f3e008c24580251ed20222012c7bb003a008c39f802d0f7642040118025005f1e7c245873f005d00c60138004805f00bc5614025804a01dc03d807f00f23a9c1ab82fd1b0638bc10481f10f6216843c985850cc2190c0188f831daa063437840318cc2433c1f08032805b167403d807900fa2054702880f1d4e) (q (ReplayFast.packedGroup 6 0x42cc3dd9081001e136426d82d50082021402580b0808307c40a28cfd11ad00a6014802f001e0554026808b0b3a0092017c1550082000c00783830bfa00ba022c14f0c850106020800f02aa01142e8805117d2181c5f54051809a05ca022c00f02aa01042ce88dd17da022c026802480830e9485987b920f61eec8408667001e015c02080450b1234bc67e83e303e2085409c8b950c8e459455e404598d231fc7788b9a80830e9485987c50d9e1ee483d8667001e015c13d804111a631a45cd8da321ce47dc2a8854f0211010685987b920f61eec39f90e52102003c6978cfd07c607c410a8139008237ac2e8863909ce181c0868b9908722b02020cb9d00322b62017d0b30f761cfc8728b9b158602645f540179732471c560400f802e022c017800f0082000c1ae90b30f7643948188ac3016a289a020c003001e42cc3dd88c31585003e00b808b21661eec8408cfd03e2360c017835d001d00be02090b30f7642043dc8003005e2b6432380450b1234bc1f19165145101160208a6f005f01440678017011642cc3dd90e5238e07f4020843906ba1cfc84087b90656191c01785fd008a46f2028c0410bfa289a022c235000e01bc30180f10129010685987bb1186033c85987bb1186011200cd0cd1b4614a400a4017802e006403440179ed2005c0198a2c802f006400b8068805f162c1e79166802f00646d081f703fa42cc3e286cf0f7241ec3dd873f21ca420400b81550c8e00bc51488130c02289402886ab075e02341c7860501be0102028c019002e055485987bb21ca1cfc3dc907b1b4200bc0fb8a2910261804512864703fa420415f805121da0e3c302804080a3006400b815521661eec872873f0f7241ec3e286cf1b4200bc51482bf03ee204c3008a250c8e07f48408687075618140d2804180fe175c0208065061e251c179808e8083204c0fb81fd021a0c2c08780810ed2162c6a98a1e805f02646d1867f1e95005e85987b920f61eec8728019000600bc5ca80170bfa2af44118051015500be5318017145100662e880190082005200ccfc50032230c01740418a6a01ca017c0030ba201b401785e90c8e01941f48040805f18444fb883915162b041c48eb11d8a34ec155805313da07ec0fa81c1039612f4248860700ca00bc03f83e505f60202034c00321662b643e086ad0c0201a4032807900da42cc3e286cf07123dec01989f680f327d45438805151501a6036806900662a2a036c033153101a685987c50d9e0e247bd85d713f9014e6a789ec80a307dc06b404d809a19dc12f87ac809b0df416a8677083e45a41e140498d2a0b545c0803b0afe06f40e940358c760abc6da402180662f82005c049004216b4005804903e2000c2748781021a00dc049400b804206ec00180351ab600840e380650092002c0f88051021a01340b740518a4a39a2026c37d00a21a547ee9145052e35c201ac035000601240f88ad90c8e19ac3dd90e5238e2c0c01a800315b2071c01040498176008201ac5dd004100ce29a80148043008400540318a960052010c0650a4a008404590db006220d408680150f721dec3b485351ee63192018c08b185d008601a808b1855006e2998015803600540108031180d008600d80150091006e0ab801a803f0fc41fb82c6802b000c00a801b00a6005400d85e70c022b6a00ac01b0baa0054010801f039a07e48a3803300622ec2019c01f002a0474010c01f002a09ec00d802105da0e3410781a700d900860348032803f006c00f8069009a00842e48032809b007c00a827b00360bb41c68079009a1a341088221218e01b6086876901521804071404d803632ec65e85d90c023302019c01b00da03ba00fc04d0062005400d868d003e00cc2ea811480db18045a5404d802a07e40188cc105761f1c5ca402180d22d2200ac06d002a00ec010404385da0e34396402180860c2400a806d07062eb400d80210086021c4798c97002a01b41c183a5168e05dc176812f0cb2244c39a86df009a15448728757218e0ea41d5810d01060534274810302da3d9a043c0871ee207342a4817d1f01021e0218309002a01b41c18bad0042006a036c04306120e9400d882114ae01b4043824302fa0084505408780860e940368769021a358451040798baa006a021c043006601e42f5801a80f3006c2f38079071a022203cc079010e02265a785fd1699021e00d868d05da021c1108c9e810f0bb400d86010d1a08842ea8b8280f3021c00d4069806631ec021c5e1003500ce699801a8063179c00d401f84223a8a00dc0310086006c7b480888037007c2ee8043003600cc132803100d230040018e2b15a900ce019801e8087007c3088043020a010c00a8079070600c485987bb0e7e43940348089238e07c405d809918010226021800301d2007a021c003003600c485987bb2102007c04480af00862aea057c01b006242cc3dd90811a5e0f8c2c487b90c8e4592044c01b006242cc3dd9081003e2e4c021d09f008501e65108069145e00c415590b30f8a1b3c8fb80dd103a1ee483d8da3034a007c308801b0c1601e200dc0af003600c407f8088815f177400f401b819a3314018801f0ba242cc3dd9081003631d46658f2d0efe019200dc0f3002a00ec01890b30f76420407b8031003e00542e8864718de2e5465e88f300363cb47628abd015e) (ReplayFast.packedGroup 6 0x22c6088601181900ce00285eb208200cc81a80ab1cee011c12e8ed70496095c808800701423f42019c017005b002c016403186c20012017c5eb000900ae2f0800480532af45ac812319b500960ab8004803f001c4538d6b09de337a00cc019003e39fc04e904e803f02540588e848033412473e80ab2089005e2ea8004801b0034009c5e700090036002868d1f1a464c01a4005801a00142ee8025002900362fe800c800b004c00f8015002e0e24014801905de0014005800d0b1214d4020865109a21b82014c00b00ea005200bc033002d007e0198038803b194401886888033000c03b4013802601a2007c2ed0ca61d8a005c03700b6002c036802b0f02000c10b400b800600dc015800f0032002c009806e801700dc02b800b006e04440368019001e1284002802b014e0e6c7e6902500e2024c2318e6e8033007c0098037000601b400f803f001e0014015800b003200dc01f806d000a002c026804b008a0bb468e800c8033014400e8018803f002c01b811100da000c00784a1000a00ac053839b1f9a01e401d805d1c52019c00ec08100a22af4091801c801f000c01b8069005e00dc036800500161e04009805701ce0124014801f001e04441cd87591da23f3430f8070809300dc036878107c61da4086802b11be0014005817100fe032c039402f800600dc005804f005e1da42be811b117e1d24035402f811200dc03680050016135c017810d09ce0f8c0298539157a021400e402f80da00dc0448005001600bc024853900a701340228123009500be0368037009e211404480050056002c26b83e30136020404c84e9009a019c01780870236047c6ce8fd106fa01cc02989310492197c79883071f8604a40f686e71f8d022601b805a80f301b40158c4e80b700ec02d406b822201aa036c0370bba172c036406b9e9a41040a38fa280a7002c07d826705420494059803b0eb5013e01b805a805717a401580370ed2043458685d700e6000c3008078806f1da42f0865b001617ac0a5804f0f01009e0498e728017002c2f08027006e047c02d4037804e002c1fb878c804f135c27280270236016a013c0270016000c09280690f022ab41f88053006e06b2029c6770cf6183c69f403780d6014a005c003006e022405185d50015028e2f2868b12ad022604485870b121da401b878107c6043401385d51586360453540898ed21e041f1810d0112167c3cb86c100b102268368036809300746c08abc806f009c3b48005021a1e041f180150a6a012c6c08044805f011400b802f007207346b0401f803e0e3401440358afe08742b140258a6a00da009cdc902ae000c01a854101460d7402d804917020e1487b808902b6004c00f91070049004e03f81a30e523bf400940a3806a055c45a805a80ff01fc187403582ae372412d82cf05c2016c0448e2502b606dc01a83a280eb152c29a80408093055c024805a8047008c48940499b9204341be819502b606dc05d80358092340c1ae88b503be126c2aa80750c5e028c8af8034817704341be819500923f741338165020502de1d082ff099501962118064816b10a403240b1884e0192057c42b00c902ae2168064815310c4032409d8866019204dc3e500c902661f58064812b10940324093886a0192047c51b00c9023620080648117144c0324089809207fa043c017008a06a4025408582460062040c3e900c901fe17782ed0025019e02281f9009501462548064807f0dec16e86930bea00fc06d8dd8807f01440334005800a00fa03cc00501850176002805c80ef00147ad4073800a08ca038c00514e1016e002805a80df0014038406d800a091a035c005203901a60028f5480cf00147814053800a238a026c0051671012e0028a4a808b00145634041800a31b201cc00517dd00de0028c94805f00146414029800a2a9a012c0051529007e0028a84803b00145324019800a2d6a00bc005173d004e0028b04801f00144ff400d9926001600690b30f764394002800300ce0404035400b80ee026a002c0050bba0032002c015000a14d446e85fd11ad001600a800d002602ec10c8207016207c4007800b21661eec87280030a6a00640028661003a040400b8607173500760018d5b15b100160028642803302ec0f8800f001642cc3dd90e50006007c04e8ad900322b0a002c1f10016001412a8038802702ec0dd80030b52004a00cc5cb0bf642cc3dd90e50006005a007c5e3001b005400290b30f7241ec3dd873f001e000c29a8be7172e006455f4005800a0034012837d21661eec8728003003a0162012c0151cce00360148065004a0d743db832b000a0e9410a812b2272149476c8fff04ae08fc1288e79000e3c1480980d9001a01ba014c02506ba1edc2f18204804b002c3fd80250bc61a54002820506fa0302012c00b0bc6003c63d4005801e001400581bb0056191c01480491aba19b43dc907b0e6600bc012803716d63cf201bc00f0fe500be0078bb5016e2d4a014c00f037622aa002c1bb004e000c0078037005207c400288852192212a002c35d004e000c6ed800480530d741bd82d50006021400286790c5e18ec14f81810369009651b800f8066003c2ce802f011642cc3dd908121ca055447e804d005200940f885a519fa37d409d83e311ae198404e8044804b0b540268085004900a60148155005e)))) (q (q (ReplayFast.packedGroup 5 0x69439c86df0d3e1d5c2de83a900c60422019c2ed0fa21f4c3eb90e50dbe1b3c018c30f22e21dc2003c25f000d009e02d8006804b014c003401f8062001e01780270066004c03c800b000e009c01980170026008400f8acb227a0094026808b105100963008024803f009c01980132326100c00f823b0496009c01980eb000e005c009803f0052131c0ec84970659007e11d824b004e00cc07580070042005c1298013098e125c00f40298a8200b2003c013000e43dc013803303b2131a003c0070026009c01980670985001e0138033018a03ac009834f004e00cc062801704a600a40ba90f3000600b401a824b000d00d6278808b09da023455e8af100e602b2003cb830b76001a016c0570afd00a60138033002603b426184c700ae0872012c0270066004c01a8acb004a00a400b800b005a04f401c8b67168a00ec5ac4039804e00cc0098acb227a0e3401c403b8116023481b4039802640947ce80d3204e15b465340358052005c009800300ae00ec319803515d62d9c17684e50422437a01ac0270066005c0338253002600e401a8b448073015c01d863309ca043403380290026000c01c808d0a062b4201cc057007618cc27180270066005c03382531f3e40dc0a8816d1ce500a60138033002e004c020802900ce094c0108035811a023c81b40298026005c020802700662b2c01c800b005a008489e808d056d009e005802f004e128401580170026000c02583e300d2426403f8065016a024c2ba8e7304ba092c806800700c200d40ba81d7207206943098029010500d601a802080cb005c0259099094240dc042825704960382025c027002e012c8178065206e107424c81d921c5012e0138017017e02d4814841d03b2021a013c017005e002c0138071017e02d4814841d0192031c025808680e3009c00b802f205e01940404027802e00bc00580270496001c12b825d0056128401e807f00e202d4070407181be0184038832b201a3f3c2bd912101223b4c384903308fe01f40d285592071009e0448085007a009c81b4089811202fc0498e70811340bc0548e78810f02d4814849d1d9d021605a80af1cf10206016903680ff3e9405a8f9e80f301c42614025804a02da03bc025017101d60128d2c800b05a40024073804a0392038c291000901be01281d480db0094106406b804a0a3a034cf8d0009019e228800480bb1734002405b8ce6001202bc68d0009014e338800480a3196c002404f8bca0012026c025181900860128020809700941cf4049804a0e6a023c025182d01160128aa48083009460e403f804a2c4a01dc675000900e60128c10806f00945be4035804a) (ReplayFast.packedGroup 4 0x1cd400980750666001c09390c700920434068402180120004176832b0c0e18042d984cf0016008427284e309a61354086917b07c600f4698810d0b0e193c2d1802f03fa07dc0468007218e1b1c397872900f61a7c34c870f0b7a09ac1d88013006d00263ce80018c020024015800105da180401890b90076010a018c38d05da00cc3a0873f05ce1b7c3aa80308067193c306800100c216dc01f838d0c0200cc1378043071a0bb446c8755223e0052021c013178100fe176830d008609b47fe861d0e52069415c86990a5e13cc0e680970a5a46a40058ba080771cd436f90e50e7e1d5c04f40018c020004004c02b0026011a000c2ed0c02193c1c6803b00be000400480a51b6e09b436f82010eae1b4c49183a88077180401f803b00a20e34176860d0c9e00d485c87710b6e049c020854100721d543d984cf0a1500e61d58039075100fe176860d0c02193c009803e808305f401c8d68807f00ac1c68921006a196201dc013005632ba008c0210c9e0e342c382ed00220ea43aa90e50f661fb418740118042193c300860d071a1e740078061006a1dc4113858705da181c01c83ab02fa1d540d790e50e7e1ecc18780f500262e9c88f8011049d00e60d08108806b1ac436f87d70eae1a241d580d50751003e2c382ed071a193c0078331043e)) (q (ReplayFast.packedGroup 3 0x2c012801509c613a431c8641092a003a00ac00b002201248cb8d110026158406940118022003600584470019000e2238003004a0124013821d1f9200ac02a4011809200b400284e9005e003e7058018800b002c8cb87f70009002603480bd00d201241848009002a152c00e905d1f5e1f44872814d00b100260058558800f02340478e8a8003000c00380010c02004c022400780160004001802f071a18040098ad1157a04bc04780290045000630686010c9e0bb4000858700120094003838d001e018401a8771024e010401c85410eaa1ecc26784f30a160042003c0010b0e0bb419586010c9e00843f187b30e52) (q (ReplayFast.packedGroup 2 0x5c0358077011e1f640034001805e01240098001002200b400680050005000602e8013001600bc00480491706094c000800d0007000c007400d801a13a2000c0011679004e03480130023002c0048017194e18045c140098092002c0048011002a00648bd844e8033002c221804f0e36034a00ac0090092) (ReplayFast.packedGroup 0 0x3e006c005800100de01a40168005005e00348bd8e0b00da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32678 : (runProg 6 (evenMask 217) (s32678,get4 s32678 0) p32678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h23 h28 h30 h46 h55 h63 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4099,Z7654,(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R Z5208 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,(R Z5626 u109 109),Z1773,Z1773⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z6692 u108 108),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5323 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5735 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3208 126),Z6850,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4633 u109 109) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z5972 u80 80),Z2230,Z2230⟩,⟨Z3500,(R Z7075 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u46 Z656 46),(R Z4972 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1545 126),(R (R Z5521 u93 93) u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6320 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3742,Z7347,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4224 u109 109),(R Z7735 u28 28),(R u65 Z25 65)⟩,⟨Z910,(R (R Z5227 u93 93) u109 109),Z910,Z910⟩,⟨Z1818,(R Z5647 u117 117),Z1818,Z1818⟩,⟨Z2924,Z6742,Z2924,Z2924⟩⟩,⟨⟨(R Z298 u102 102),Z4459,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1125,Z5347,Z1125,Z1125⟩,⟨Z2030,(R Z5794 u109 109),Z2030,Z2030⟩,⟨Z3322,Z6894,Z3322,Z3322⟩⟩,⟨⟨(R u106 Z485 106),Z4681,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1336 u122 122),Z5448,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u12 Z2260 12),Z6052,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3546,Z7182,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R Z4991 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),(R Z5553 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6404,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3805,(R (R Z7447 u28 28) u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4278,(R (R Z7759 u28 28) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),Z5256,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1848,(R Z5680 u109 109),Z1848,Z1848⟩,⟨(R u121 Z2963 121),(R Z6764 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4508,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5368 u102 102),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2076,(R Z5820 u109 109),Z2076,Z2076⟩,⟨Z3372,(R Z6955 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z548 12),(R Z4929 u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1381,Z5476,Z1381,Z1381⟩,⟨Z2401,Z6172,Z2401,Z2401⟩,⟨Z3593,Z7241,Z3593,Z3593⟩⟩,⟨⟨(R u12 Z764 12),(R Z5010 u102 102),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1655 u80 80),(R Z5574 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2647 116),(R Z6480 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3862,Z7495,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4335,(R Z7812 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5290 u109 109),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1897,Z5705,Z1897,Z1897⟩,⟨(R u121 Z3059 121),Z6812,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4547 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5400,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u106 Z2171 106),(R Z5847 u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3437,(R Z7027 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z606,Z4953,Z606,Z606⟩,⟨(R u84 Z1429 84),Z5496,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2452 u127 127),Z6244,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3635,(R Z7274 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5599 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6576,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4055,Z7582,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4114,(R Z7674 u108 108),(R u1 Z10 1)⟩,⟨Z895,Z5213,Z895,Z895⟩,⟨Z1788,(R Z5630 u109 109),Z1788,Z1788⟩,⟨(R u55 Z2837 55),Z6717,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨Z247,(R (R Z4407 u93 93) u117 117),Z247,Z247⟩,⟨Z1103,(R Z5328 u93 93),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5741 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6864,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4637 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z5432 u102 102),Z1288,Z1288⟩,⟨(R Z2237 u108 108),Z5988,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3506,Z7101,Z3506,Z3506⟩⟩,⟨⟨(R u46 Z667 46),(R Z4976 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u63 Z1557 63),(R Z5527 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2512 57),(R (R Z6336 u80 80) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,(R Z7379 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4240 u117 117),(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5232 u93 93),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1823,(R Z5656 u102 102),Z1823,Z1823⟩,⟨(R u57 Z2946 57),Z6750,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z313 7),Z4480,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1158 71),(R Z5352 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨Z3331,Z6905,Z3331,Z3331⟩⟩,⟨⟨(R u12 Z496 12),(R Z4694 u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1340 u122 122),Z5452,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2299 46),Z6076,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3563,(R (R Z7198 u80 80) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),Z4996,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5559 u93 93) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6424,Z2596,Z2596⟩,⟨Z3827,(R Z7455 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4291,(R Z7772 u108 108),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5264 u102 102) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1857,(R Z5684 u109 109),Z1857,Z1857⟩,⟨(R u57 Z3020 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4527 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5382 u109 109),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R Z2080 u102 102),(R Z5826 u109 109),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3378,Z6976,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z555 12),Z4935,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1387,(R Z5482 u109 109),Z1387,Z1387⟩,⟨(R u63 Z2407 63),Z6188,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3608,(R Z7250 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z774,Z5024,Z774,Z774⟩,⟨Z1659,(R (R Z5581 u93 93) u117 117),Z1659,Z1659⟩,⟨(R u116 Z2694 116),Z6508,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3868,(R Z7508 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R Z7843 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u23 23),Z5301,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5721 u102 102) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6823,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4594,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,(R Z5408 u117 117),Z1232,Z1232⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5855,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3446,Z7044,Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z4958 u109 109),Z621,Z621⟩,⟨(R u84 Z1438 84),(R Z5503 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2458 46),Z6260,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3649,Z7284,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),Z5045,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z5603 u102 102),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6592,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4069,(R Z7591 u28 28),Z4069,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4195,(R Z7692 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5217,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1799,Z5635,Z1799,Z1799⟩,⟨Z2878,(R Z6727 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z270,Z4422,Z270,Z270⟩,⟨Z1108,(R Z5334 u93 93),Z1108,Z1108⟩,⟨(R u55 (R u7 Z1997 7) 55),(R (R Z5747 u102 102) u117 117),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u126 Z3304 126),(R Z6870 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z446,(R Z4644 u109 109),Z446,Z446⟩,⟨(R (R Z1312 u28 28) u58 58),Z5437,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3522,(R Z7131 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z686,Z4982,Z686,Z686⟩,⟨(R u63 Z1566 63),(R (R Z5533 u93 93) u102 102),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2535 121),Z6360,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,(R (R Z7413 u28 28) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4255,(R Z7745 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R Z5243 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1831,(R Z5660 u102 102),Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R Z6754 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4486,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5357,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z5807 u117 117),Z2052,Z2052⟩,⟨Z3339,Z6925,Z3339,Z3339⟩⟩,⟨⟨Z519,(R Z4714 u117 117),Z519,Z519⟩,⟨(R Z1363 u28 28),(R Z5458 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z6104,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3570,Z7210,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z5000,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,(R (R Z5563 u93 93) u109 109),Z1633,Z1633⟩,⟨(R Z2611 u122 122),Z6440,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3833,(R Z7461 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4301,Z7779,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5280,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,(R Z5689 u117 117),Z1871,Z1871⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6788 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4535 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),Z5387,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),(R (R Z5832 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,(R Z6992 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z564 12),(R Z4941 u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1391,(R Z5486 u109 109),Z1391,Z1391⟩,⟨(R u63 Z2420 63),Z6204,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3613,(R Z7254 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z5031 u109 109),Z811,Z811⟩,⟨(R u1 Z1672 1),Z5589,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6524,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3882,(R Z7526 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4374 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1070 u93 93),Z5310,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1928,(R (R Z5726 u102 102) u109 109),Z1928,Z1928⟩,⟨(R u116 Z3106 116),(R Z6840 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4603,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5418 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R Z5863 u117 117),Z2198,Z2198⟩,⟨Z3470,Z7056,Z3470,Z3470⟩⟩,⟨⟨(R Z646 u93 93),(R Z4962 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5512 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2467 46),Z6276,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3663,(R Z7300 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z864,(R Z5052 u117 117),Z864,Z864⟩,⟨(R u106 Z1746 106),(R Z5617 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6632,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4080 u102 102),Z7599,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4211 u102 102),(R Z7719 u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z5222 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1814,Z5641,Z1814,Z1814⟩,⟨(R u116 Z2917 116),Z6735,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z294,Z4450,Z294,Z294⟩,⟨Z1115,(R Z5341 u102 102),Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z5790 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z6878 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z472,Z4666,Z472,Z472⟩,⟨Z1322,Z5441,Z1322,Z1322⟩,⟨Z2250,Z6036,Z2250,Z2250⟩,⟨Z3530,Z7152,Z3530,Z3530⟩⟩,⟨⟨(R Z703 u110 110),Z4986,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1600 u93 93),(R (R Z5537 u93 93) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2548 121),Z6376,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,(R Z7438 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4269 u102 102),(R Z7751 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),Z5251,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1841 u52 52),Z5675,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u121 Z2959 121),Z6758,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4498 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,(R Z5364 u102 102),Z1196,Z1196⟩,⟨Z2061,Z5814,Z2061,Z2061⟩,⟨Z3353,(R Z6938 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z541 u76 76),Z4922,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1372,(R Z5462 u102 102),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6128,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3577,(R Z7223 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z748 71),(R Z5006 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R (R Z5568 u93 93) u117 117),Z1643,Z1643⟩,⟨(R u55 Z2631 55),Z6464,(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3858,(R Z7474 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4321,(R Z7787 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z5286 u109 109),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,(R Z5698 u117 117),Z1885,Z1885⟩,⟨(R u57 Z3034 57),Z6795,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4542 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),(R (R Z5393 u109 109) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5839 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3412,(R (R Z6997 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4946,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u84 Z1422 84),Z5491,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6220 u108 108),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3617,Z7262,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z823 1),Z5036,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5593,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2703 116),(R Z6552 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3923,(R Z7557 u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4390 u93 93) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5318,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1937,(R (R Z5730 u102 102) u109 109),Z1937,Z1937⟩,⟨(R u126 Z3197 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4627 u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1251 57),(R (R Z5423 u93 93) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2212,Z5956,Z2212,Z2212⟩,⟨Z3489,Z7065,Z3489,Z3489⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4967 u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u126 Z1539 126),(R Z5516 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2488,(R Z6304 u80 80),Z2488,Z2488⟩,⟨Z3696,(R Z7322 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z882,Z5199,Z882,Z882⟩,⟨(R Z1761 u102 102),(R Z5621 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6656,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨(R Z4091 u109 109),Z7637,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4111,(R Z7656 u108 108),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z5209,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1776,(R Z5627 u109 109),Z1776,Z1776⟩,⟨(R u55 Z2831 55),Z6713,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5324,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5736 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6851,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4634 u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5428 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z5976,Z2232,Z2232⟩,⟨Z3501,(R Z7076 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z4973 u93 93),Z657,Z657⟩,⟨(R u126 Z1546 126),(R Z5523 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6324 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3743,(R Z7356 u28 28),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4225,(R Z7736 u28 28),(R u65 Z26 65)⟩,⟨Z915,(R Z5228 u93 93),Z915,Z915⟩,⟨Z1819,(R Z5648 u117 117),Z1819,Z1819⟩,⟨(R Z2928 u119 119),(R Z6744 u108 108),(R Z2928 u119 119),(R Z2928 u119 119)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4470 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,(R Z5348 u117 117),Z1126,Z1126⟩,⟨Z2031,Z5796,Z2031,Z2031⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z486 106),Z4682,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1337 u122 122),Z5449,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u12 Z2261 12),Z6056,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3547,(R Z7184 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),Z4993,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5554 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6408,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3806,(R (R Z7448 u28 28) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4280,(R (R Z7763 u28 28) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R (R Z5260 u102 102) u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1850 116),(R Z5681 u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6769 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4518 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z5369 u102 102) u117 117),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2077 u102 102),(R Z5821 u109 109),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3373,(R Z6961 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z550 12),Z4932,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1384,(R Z5477 u117 117),Z1384,Z1384⟩,⟨Z2402,(R Z6176 u80 80),Z2402,Z2402⟩,⟨Z3594,Z7242,Z3594,Z3594⟩⟩,⟨⟨(R u12 Z769 12),(R Z5021 u109 109),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1656 u80 80),(R (R Z5577 u93 93) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2649 116),Z6484,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3863,Z7496,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4341,(R Z7823 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5295,Z1023,Z1023⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R Z5717 u102 102) u109 109),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3060 121),(R Z6814 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4548 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5401,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5850,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3441,(R Z7038 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z609,Z4954,Z609,Z609⟩,⟨(R u84 Z1431 84),Z5497,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6248,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),Z5042,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5600 u102 102) u109 109),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6580,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z4056,(R Z7588 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4115,(R Z7688 u28 28),(R u1 Z13 1)⟩,⟨Z897,(R Z5214 u109 109),Z897,Z897⟩,⟨Z1790,Z5632,Z1790,Z1790⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6719,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨Z267,(R (R Z4408 u93 93) u117 117),Z267,Z267⟩,⟨Z1105,(R (R Z5329 u93 93) u102 102),Z1105,Z1105⟩,⟨(R u55 (R u7 Z1993 7) 55),(R (R Z5743 u102 102) u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u126 Z3301 126),(R Z6865 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4638 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,Z5434,Z1296,Z1296⟩,⟨(R Z2238 u108 108),(R Z5992 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3517,(R Z7103 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z673 u30 30),(R Z4977 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1559,(R (R Z5528 u93 93) u117 117),Z1559,Z1559⟩,⟨(R u57 Z2515 57),(R Z6340 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3762,(R Z7384 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4246,(R Z7742 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z5235,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1825,(R Z5657 u102 102),Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z6751,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4482 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5354,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,Z5802,Z2042,Z2042⟩,⟨Z3333,Z6906,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z499 12),Z4698,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1341,(R Z5455 u102 102),Z1341,Z1341⟩,⟨(R u46 Z2304 46),Z6080,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3564,(R Z7199 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),Z4997,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5560 u93 93) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),Z6428,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3829,(R Z7456 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4292,Z7776,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5266 u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1860 116),(R Z5685 u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3021 57),(R Z6785 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4528 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1209 84),Z5383,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2081,(R (R Z5828 u109 109) u117 117),Z2081,Z2081⟩,⟨Z3380,(R Z6978 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z557 12),Z4937,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1388,(R Z5483 u109 109),Z1388,Z1388⟩,⟨(R u63 Z2413 63),Z6192,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3609,(R Z7251 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u12 Z775 12),(R Z5025 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u1 Z1663 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6512,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3875,(R Z7518 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4359,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u23 23),(R Z5303 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5722 u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6833,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4595,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5409,Z1235,Z1235⟩,⟨Z2189,(R Z5857 u117 117),Z2189,Z2189⟩,⟨Z3447,Z7046,Z3447,Z3447⟩⟩,⟨⟨Z623,Z4959,Z623,Z623⟩,⟨(R Z1443 u76 76),(R Z5504 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2459,Z6264,Z2459,Z2459⟩,⟨Z3651,(R Z7287 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),(R Z5047 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1728,(R (R Z5604 u102 102) u117 117),Z1728,Z1728⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6604,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4071,(R Z7592 u28 28),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4197 u93 93),(R (R Z7693 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R Z5218 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,Z5636,Z1805,Z1805⟩,⟨(R u55 Z2888 55),Z6731,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨Z271,(R Z4427 u102 102),Z271,Z271⟩,⟨Z1109,(R Z5335 u93 93),Z1109,Z1109⟩,⟨(R u71 Z2007 71),(R (R Z5748 u102 102) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3305 126),Z6871,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4654,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5438,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2247,Z6012,Z2247,Z2247⟩,⟨Z3524,(R (R Z7133 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z695,(R Z4983 u109 109),Z695,Z695⟩,⟨(R Z1574 u23 23),(R (R (R Z5534 u93 93) u102 102) u109 109),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2541 121),(R Z6364 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,(R Z7417 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4263,(R Z7748 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),Z5245,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,(R Z5661 u102 102),Z1833,Z1833⟩,⟨(R u121 Z2956 121),Z6755,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4488,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5358,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,Z5808,Z2053,Z2053⟩,⟨Z3341,Z6926,Z3341,Z3341⟩⟩,⟨⟨Z535,(R Z4716 u117 117),Z535,Z535⟩,⟨(R Z1364 u28 28),(R Z5459 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6112 u80 80),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3572,(R Z7211 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R Z5003 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,(R (R Z5564 u93 93) u109 109),Z1634,Z1634⟩,⟨Z2613,Z6452,Z2613,Z2613⟩,⟨Z3835,(R (R Z7464 u80 80) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4303,Z7782,(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z5281 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1873,Z5691,Z1873,Z1873⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6789 u80 80) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4537 u102 102) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R Z5390 u109 109),Z1217,Z1217⟩,⟨(R u57 Z2097 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3386,(R Z6994 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4943,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1392,Z5488,Z1392,Z1392⟩,⟨Z2423,Z6208,Z2423,Z2423⟩,⟨Z3614,Z7258,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5032 u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5590 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2700 116),(R Z6536 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3883,(R (R Z7527 u28 28) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4375 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1072 u117 117),(R Z5313 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u46 Z1929 46),(R (R Z5727 u102 102) u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u116 Z3115 116),(R Z6841 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4621 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1245 57),(R Z5419 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2202,(R Z5864 u117 117),Z2202,Z2202⟩,⟨Z3471,Z7060,Z3471,Z3471⟩⟩,⟨⟨(R Z647 u109 109),Z4963,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5513 u93 93) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),Z6284,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3689,(R Z7301 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z869,Z5193,Z869,Z869⟩,⟨(R u106 Z1752 106),Z5618,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2809 126),Z6636,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4086,(R Z7614 u108 108),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4219,(R Z7723 u108 108),(R u65 Z22 65)⟩,⟨Z907,(R Z5223 u93 93),Z907,Z907⟩,⟨Z1815,(R Z5643 u117 117),Z1815,Z1815⟩,⟨Z2920,(R Z6738 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R Z295 u102 102),(R Z4453 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1118,Z5343,Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z5791 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z6886 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z473 106),Z4667,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1326,(R Z5443 u102 102),Z1326,Z1326⟩,⟨(R u12 Z2251 12),Z6040,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3531,(R Z7154 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4987 u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6380,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3789,(R (R Z7440 u80 80) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4271 u102 102),(R Z7754 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),Z5252,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1842 u52 52),(R Z5676 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2960 121),Z6759,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4500 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R (R Z5365 u102 102) u109 109),Z1197,Z1197⟩,⟨Z2064,(R Z5817 u109 109),Z2064,Z2064⟩,⟨Z3355,(R Z6939 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z543 u76 76),Z4925,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1373,(R Z5473 u109 109),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6136,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3579,Z7227,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R Z5007 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,(R Z5569 u93 93),Z1650,Z1650⟩,⟨(R u55 Z2632 55),Z6468,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3859,(R (R Z7475 u80 80) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z88,Z4322,Z7788,Z88⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5287 u109 109),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1888,Z5699,Z1888,Z1888⟩,⟨(R u121 Z3047 121),Z6800,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4543 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R Z5394 u109 109),Z1222,Z1222⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5840,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3425,Z7003,Z3425,Z3425⟩⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨Z1424,Z5492,Z1424,Z1424⟩,⟨(R Z2449 u109 109),Z6224,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3619,Z7265,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z825 1),Z5037,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),(R Z5594 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2704 116),(R (R Z6556 u28 28) u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3939,(R Z7568 u28 28),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4392 u93 93) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5319 u109 109),Z1076,Z1076⟩,⟨(R u46 Z1939 46),(R Z5732 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3199 126),(R Z6845 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4630 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5424 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,Z5960,Z2213,Z2213⟩,⟨Z3491,(R Z7070 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z652,(R (R Z4968 u93 93) u102 102),Z652,Z652⟩,⟨(R u126 Z1541 126),(R (R Z5517 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6308 u80 80),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3716,Z7326,Z3716,Z3716⟩⟩,⟨⟨Z883,Z5202,Z883,Z883⟩,⟨Z1765,Z5622,Z1765,Z1765⟩,⟨(R u55 Z2826 55),(R Z6660 u108 108),(R u55 Z2826 55),(R u55 Z2826 55)⟩,⟨(R Z4092 u109 109),(R Z7639 u108 108),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4112,Z7667,(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5210,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1779,(R (R Z5628 u109 109) u117 117),Z1779,Z1779⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6715,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4400 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5325,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5738 u102 102),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u63 (R u55 Z3229 55) 63),(R Z6852 u108 108),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4635 u109 109) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5429 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z5980,Z2233,Z2233⟩,⟨Z3503,(R (R Z7078 u80 80) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u46 Z659 46),(R Z4974 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1553,(R Z5525 u93 93),Z1553,Z1553⟩,⟨Z2507,(R Z6328 u80 80),Z2507,Z2507⟩,⟨Z3752,(R (R Z7358 u28 28) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4227,(R (R Z7737 u28 28) u108 108),(R u65 Z27 65)⟩,⟨Z917,(R Z5230 u93 93),Z917,Z917⟩,⟨Z1820,(R Z5654 u102 102),Z1820,Z1820⟩,⟨(R u57 Z2939 57),Z6748,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4472 u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1127,Z5349,Z1127,Z1127⟩,⟨Z2033,Z5797,Z2033,Z2033⟩,⟨Z3326,(R Z6897 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z487 u76 76),Z4683,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1338 u122 122),(R Z5450 u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u12 Z2262 12),Z6060,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3548,(R (R Z7192 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),(R Z4994 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R (R Z5555 u93 93) u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6412 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3821,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4284 u109 109),Z7769,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5261 u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1851,(R Z5682 u109 109),Z1851,Z1851⟩,⟨Z3018,Z6773,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4523 u102 102) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5370 u102 102),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R Z2078 u102 102),(R (R Z5824 u109 109) u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3375,Z6965,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z551 12),(R Z4933 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1385,Z5478,Z1385,Z1385⟩,⟨Z2403,Z6180,Z2403,Z2403⟩,⟨Z3595,(R Z7244 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u12 Z770 12),Z5022,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1657 u80 80),(R Z5578 u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2665 u119 119),(R Z6496 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3864,Z7506,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4346,Z7824,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z5296,Z1032,Z1032⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5719 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R Z3069 u127 127),Z6818,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4589 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z5403,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5853 u117 117),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3443,Z7040,Z3443,Z3443⟩⟩,⟨⟨Z615,(R Z4955 u102 102),Z615,Z615⟩,⟨Z1433,(R Z5499 u117 117),Z1433,Z1433⟩,⟨Z2454,Z6252,Z2454,Z2454⟩,⟨Z3644,(R Z7279 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R Z5043 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,(R Z5601 u102 102),Z1715,Z1715⟩,⟨(R u116 Z2709 116),Z6584,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z4059,(R Z7589 u28 28),Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R Z7690 u28 28),(R u1 Z15 1)⟩,⟨Z899,Z5215,Z899,Z899⟩,⟨Z1791,Z5633,Z1791,Z1791⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6720,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨Z268,(R Z4411 u93 93),Z268,Z268⟩,⟨Z1106,(R Z5331 u93 93),Z1106,Z1106⟩,⟨(R u7 Z1995 7),(R Z5744 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3302 126),Z6866,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z440,(R Z4640 u109 109),Z440,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5435 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2239 u108 108),Z5996,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3519,Z7112,Z3519,Z3519⟩⟩,⟨⟨Z683,Z4979,Z683,Z683⟩,⟨(R u63 Z1560 63),(R Z5529 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2518 57),Z6352,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,(R Z7405 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R Z7743 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5236 u102 102),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1827,(R Z5658 u102 102),Z1827,Z1827⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6752,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4484 u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u71 Z1163 71),(R Z5355 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,(R Z5803 u117 117),Z2044,Z2044⟩,⟨Z3335,Z6920,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z500 12),Z4702,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1358,(R (R Z5456 u102 102) u109 109),Z1358,Z1358⟩,⟨Z2308,Z6084,Z2308,Z2308⟩,⟨Z3566,Z7203,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R Z4998 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5561 u93 93) u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2602 116),Z6432,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3830,(R (R Z7457 u80 80) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4293,Z7777,(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R Z5277 u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1863 116),Z5687,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3022 57),(R Z6786 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R Z4530 u102 102),Z334,Z334⟩,⟨Z1212,Z5384,Z1212,Z1212⟩,⟨(R Z2082 u102 102),(R Z5829 u109 109),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3382,Z6986,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z559 12),(R Z4938 u93 93),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1389,(R (R Z5484 u109 109) u117 117),Z1389,Z1389⟩,⟨(R u63 Z2415 63),(R Z6196 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3610,(R Z7252 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z777 12),(R Z5029 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1666 1),(R Z5584 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2697 116),Z6516,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3880,(R Z7522 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,Z4360,Z141,Z141⟩,⟨(R Z1047 u23 23),Z5304,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1925,(R Z5723 u102 102),Z1925,Z1925⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6835 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4599,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5412 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R Z5858 u117 117),Z2194,Z2194⟩,⟨Z3454,(R Z7049 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z625,Z4960,Z625,Z625⟩,⟨Z1461,(R Z5509 u93 93),Z1461,Z1461⟩,⟨Z2461,Z6268,Z2461,Z2461⟩,⟨Z3653,(R Z7295 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z856 65),Z5048,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u42 42),(R Z5605 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2713 116),(R Z6616 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z4074,(R (R Z7593 u28 28) u108 108),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4199 u93 93),Z7699,(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5219,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1808,(R Z5639 u117 117),Z1808,Z1808⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6732,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z287,Z4434,Z287,Z287⟩,⟨Z1112,(R Z5338 u93 93),Z1112,Z1112⟩,⟨(R u71 Z2010 71),(R Z5750 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3306 126),(R Z6874 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z454 12),Z4662,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1317,(R Z5439 u117 117),Z1317,Z1317⟩,⟨Z2248,(R Z6016 u108 108),Z2248,Z2248⟩,⟨Z3527,Z7139,Z3527,Z3527⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4984,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1584,(R (R Z5535 u93 93) u102 102),Z1584,Z1584⟩,⟨(R u121 Z2542 121),Z6368,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R (R Z7419 u80 80) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4266,(R Z7749 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5249,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,(R Z5672 u109 109),Z1836,Z1836⟩,⟨(R u121 Z2957 121),Z6756,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4490,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1177 u119 119),Z5360,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2054,(R Z5811 u117 117),Z2054,Z2054⟩,⟨Z3351,(R Z6928 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z538,Z4722,Z538,Z538⟩,⟨(R Z1365 u28 28),(R (R Z5460 u102 102) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6120,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3574,(R Z7217 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5004 u102 102) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R Z5566 u93 93),Z1637,Z1637⟩,⟨(R u55 Z2625 55),(R Z6456 u28 28),(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3837,(R Z7468 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4306,(R Z7783 u108 108),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5283,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1876,Z5695,Z1876,Z1876⟩,⟨(R u57 Z3032 57),(R Z6790 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4539 u102 102) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R Z5391 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),(R Z5835 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3388,(R Z6995 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4944 u109 109),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1393,Z5489,Z1393,Z1393⟩,⟨Z2432,Z6212,Z2432,Z2432⟩,⟨Z3615,Z7259,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),(R Z5033 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5591,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6544 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3885,Z7533,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4376 u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5315,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1931,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1931,Z1931⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6842 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4623 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R Z5420 u93 93) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5866,Z2207,Z2207⟩,⟨Z3472,Z7061,Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4964,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5514 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2472,(R Z6296 u80 80),Z2472,Z2472⟩,⟨Z3690,(R (R Z7303 u80 80) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z871,(R Z5194 u93 93),Z871,Z871⟩,⟨(R u106 Z1753 106),Z5619,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2813 126),(R Z6640 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4087,(R Z7619 u108 108),Z4087,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4221 u109 109),(R Z7733 u28 28),(R u65 Z23 65)⟩,⟨Z908,(R (R Z5224 u93 93) u102 102),Z908,Z908⟩,⟨Z1816,Z5644,Z1816,Z1816⟩,⟨(R u116 Z2921 116),Z6739,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4455 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1123,Z5345,Z1123,Z1123⟩,⟨(R u71 Z2021 71),(R (R Z5792 u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,Z6889,Z3320,Z3320⟩⟩,⟨⟨(R u106 Z476 106),Z4674,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1328,Z5445,Z1328,Z1328⟩,⟨(R u12 Z2252 12),(R Z6044 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3534,(R Z7159 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z705,Z4988,Z705,Z705⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5539 u93 93) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2560,Z6384,Z2560,Z2560⟩,⟨Z3801,(R (R Z7444 u28 28) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4272 u102 102),(R (R Z7755 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5253,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1845,Z5677,Z1845,Z1845⟩,⟨(R u121 Z2961 121),(R Z6760 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4502,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R Z5366 u102 102),Z1198,Z1198⟩,⟨Z2073,(R Z5818 u109 109),Z2073,Z2073⟩,⟨Z3357,(R Z6940 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z544 u76 76),(R Z4926 u102 102),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1375,Z5474,Z1375,Z1375⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6144,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5008 u102 102) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u80 80),(R Z5570 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2637 u52 52),Z6472,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3860,(R (R Z7479 u80 80) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4323,(R Z7791 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5288 u109 109) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1893,(R Z5702 u117 117),Z1893,Z1893⟩,⟨(R u121 Z3048 121),(R Z6802 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4544 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z5395 u109 109),Z1223,Z1223⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3427,(R Z7018 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z602,Z4950,Z602,Z602⟩,⟨(R u84 Z1425 84),Z5494,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6236 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3620,(R Z7268 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z827 1),(R Z5038 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z5595,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6560 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3963,Z7572,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4393 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z5320,Z1077,Z1077⟩,⟨Z1977,(R Z5733 u102 102),Z1977,Z1977⟩,⟨(R u126 Z3201 126),Z6848,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4631 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5425 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,Z5964,Z2214,Z2214⟩,⟨Z3495,(R (R Z7072 u28 28) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z653,(R Z4970 u93 93),Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5518 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z6312 u28 28) u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3722,(R Z7333 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z884,Z5203,Z884,Z884⟩,⟨Z1768,Z5623,Z1768,Z1768⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6664,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,⟨Z4095,(R Z7646 u28 28),Z4095,Z4095⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4113,Z7673,(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z5211 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1787,(R Z5629 u109 109),Z1787,Z1787⟩,⟨(R u63 (R u55 Z2836 55) 63),(R Z6716 u80 80),(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4402 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5327 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5739 u102 102) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z6859 u108 108),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4636 u109 109) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u93 93),Z5431,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2236 u108 108),Z5984,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3505,(R Z7097 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z663,(R (R Z4975 u93 93) u117 117),Z663,Z663⟩,⟨Z1554,(R Z5526 u93 93),Z1554,Z1554⟩,⟨(R u57 Z2509 57),(R Z6332 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,Z7364,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4236,(R Z7738 u28 28),(R u65 Z28 65)⟩,⟨Z932,(R (R Z5231 u93 93) u117 117),Z932,Z932⟩,⟨Z1822,(R (R Z5655 u102 102) u109 109),Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z6749 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4478,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,Z5350,Z1128,Z1128⟩,⟨Z2036,Z5799,Z2036,Z2036⟩,⟨Z3328,Z6903,Z3328,Z3328⟩⟩,⟨⟨Z493,(R Z4693 u117 117),Z493,Z493⟩,⟨(R Z1339 u122 122),Z5451,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2297 46),Z6068,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3550,(R Z7196 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),Z4995,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5556 u93 93),Z1614,Z1614⟩,⟨(R u116 Z2589 116),Z6416,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3823,(R (R Z7450 u28 28) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4290,Z7771,(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R Z5263 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 Z1856 116),(R (R Z5683 u109 109) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6775 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4524 u102 102) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u23 23),(R Z5371 u102 102),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R Z2079 u102 102),(R Z5825 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3376,(R Z6972 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z553 12),Z4934,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1386,(R Z5481 u109 109),Z1386,Z1386⟩,⟨(R u63 Z2404 63),Z6184,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3596,(R Z7248 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z771 12),Z5023,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1658 u80 80),(R Z5579 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2693 116),Z6500,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3866,Z7507,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4347,(R Z7827 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z5300,Z1041,Z1041⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5720 u102 102),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z3071,(R Z6819 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),(R Z4590 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1228,Z5405,Z1228,Z1228⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5854,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3445,(R Z7043 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z620,Z4957,Z620,Z620⟩,⟨(R u84 Z1435 84),Z5500,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2455 46),(R Z6256 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3645,(R Z7283 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),Z5044,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R Z5602 u102 102),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6588 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z4067 u93 93),(R Z7590 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4191,(R Z7691 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z5216,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1796,(R Z5634 u117 117),Z1796,Z1796⟩,⟨(R u55 (R Z2848 u23 23) 55),Z6725,(R u55 (R Z2848 u23 23) 55),(R u55 (R Z2848 u23 23) 55)⟩⟩,⟨⟨Z269,(R Z4416 u93 93),Z269,Z269⟩,⟨Z1107,(R Z5333 u93 93),Z1107,Z1107⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5745 u102 102),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u126 Z3303 126),Z6869,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4643 u109 109),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5436,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2240 u108 108),Z6004,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3521,(R Z7128 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z684,(R Z4980 u102 102),Z684,Z684⟩,⟨(R u63 Z1563 63),(R Z5530 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2524 57),Z6356,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3775,(R (R Z7407 u80 80) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4253,(R (R Z7744 u28 28) u108 108),(R u65 Z32 65)⟩,⟨(R Z943 u23 23),(R Z5239 u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1829,(R (R Z5659 u102 102) u117 117),Z1829,Z1829⟩,⟨(R u121 Z2954 121),Z6753,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4485,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5356,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z5804,Z2047,Z2047⟩,⟨Z3337,Z6924,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z503 12),(R Z4709 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1361,(R Z5457 u102 102),Z1361,Z1361⟩,⟨Z2310,Z6092,Z2310,Z2310⟩,⟨Z3568,Z7204,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),Z4999,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2605,(R Z6436 u108 108),Z2605,Z2605⟩,⟨Z3832,(R Z7458 u80 80),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4294,(R Z7778 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z5279,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1866 u108 108),Z5688,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6787 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4531 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z5385,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,(R Z5830 u109 109),Z2083,Z2083⟩,⟨Z3384,(R Z6988 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z561 12),Z4939,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1390,(R Z5485 u109 109),Z1390,Z1390⟩,⟨(R u63 Z2418 63),Z6200,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3611,(R (R Z7253 u28 28) u108 108),Z3611,Z3611⟩⟩,⟨⟨Z782,(R Z5030 u109 109),Z782,Z782⟩,⟨(R u1 Z1668 1),(R Z5587 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2698 116),(R Z6520 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3881,(R Z7524 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4371 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1049 u23 23),(R Z5307 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u46 Z1926 46),(R (R Z5725 u102 102) u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6839 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4602,Z387,Z387⟩,⟨(R u57 Z1242 57),Z5415,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5860,Z2196,Z2196⟩,⟨Z3469,Z7050,Z3469,Z3469⟩⟩,⟨⟨Z626,Z4961,Z626,Z626⟩,⟨Z1464,(R (R Z5510 u93 93) u102 102),Z1464,Z1464⟩,⟨Z2463,Z6272,Z2463,Z2463⟩,⟨Z3656,(R Z7299 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z859,(R Z5051 u117 117),Z859,Z859⟩,⟨(R u106 Z1740 106),(R Z5606 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u55 Z2735 55),Z6620,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z4076,(R Z7594 u28 28),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4208,(R Z7714 u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),Z5220,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1813,Z5640,Z1813,Z1813⟩,⟨(R u116 Z2916 116),(R Z6733 u80 80),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z290,Z4447,Z290,Z290⟩,⟨Z1114,Z5340,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z5789 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3317,Z6875,Z3317,Z3317⟩⟩,⟨⟨(R Z465 u42 42),Z4665,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1320,Z5440,Z1320,Z1320⟩,⟨(R u12 Z2249 12),Z6020,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3528,(R Z7141 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4985,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1585,(R (R Z5536 u93 93) u102 102),Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z6372,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z7428 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4267,(R (R Z7750 u28 28) u108 108),(R u1 Z37 1)⟩,⟨Z969,(R Z5250 u109 109),Z969,Z969⟩,⟨(R Z1839 u52 52),Z5673,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2958 121),Z6757,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4494,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5361,Z1182,Z1182⟩,⟨Z2055,(R Z5812 u117 117),Z2055,Z2055⟩,⟨Z3352,(R Z6934 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),Z4724,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1370,(R Z5461 u102 102),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6124,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3575,Z7221,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),(R Z5005 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R Z5567 u93 93),Z1641,Z1641⟩,⟨(R u55 Z2626 55),Z6460,(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3854,(R (R Z7470 u80 80) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4320,Z7784,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5285 u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨(R u57 Z3033 57),Z6794,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4540 u102 102) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),(R Z5392 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5838,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3390,(R Z6996 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4945,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1421,(R Z5490 u117 117),Z1421,Z1421⟩,⟨Z2434,Z6216,Z2434,Z2434⟩,⟨Z3616,(R Z7261 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z819 1),(R Z5034 u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),Z5592,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6548 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3886,(R Z7548 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z194,(R Z4387 u93 93),Z194,Z194⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5316 u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u46 Z1933 46),(R (R Z5729 u102 102) u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3195 126),(R Z6843 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4624 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R Z5422 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2210,(R Z5869 u117 117),Z2210,Z2210⟩,⟨Z3473,(R Z7064 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4966 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5515 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2479 u64 64),(R Z6300 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3691,Z7314,Z3691,Z3691⟩⟩,⟨⟨Z873,(R Z5197 u102 102),Z873,Z873⟩,⟨(R u106 Z1758 106),Z5620,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2816 126),Z6644,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4090 u109 109),(R Z7623 u108 108),(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4223 u109 109),(R Z7734 u28 28),(R u65 Z24 65)⟩,⟨Z909,(R Z5226 u93 93),Z909,Z909⟩,⟨Z1817,Z5645,Z1817,Z1817⟩,⟨(R u116 Z2923 116),Z6741,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z297 u102 102),Z4458,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1124,Z5346,Z1124,Z1124⟩,⟨(R Z2024 u119 119),(R Z5793 u109 109),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3321,(R Z6891 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u106 Z484 106),(R Z4679 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1331,Z5447,Z1331,Z1331⟩,⟨Z2259,Z6048,Z2259,Z2259⟩,⟨Z3545,Z7160,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),Z4989,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5540 u93 93) u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6392,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R (R Z7446 u28 28) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4277,(R Z7756 u28 28),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5254 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1847 116),Z5678,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2962 121),Z6761,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4506,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,(R Z5367 u102 102),Z1202,Z1202⟩,⟨Z2074,(R (R Z5819 u109 109) u117 117),Z2074,Z2074⟩,⟨Z3359,Z6953,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z547 12),Z4928,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1379,Z5475,Z1379,Z1379⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6148,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3591,(R Z7234 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z759 12),(R Z5009 u102 102),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1654,(R (R Z5573 u93 93) u117 117),Z1654,Z1654⟩,⟨(R u116 Z2642 116),Z6476,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3861,(R (R Z7483 u80 80) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4334,(R Z7799 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5289 u109 109),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1895,(R Z5703 u117 117),Z1895,Z1895⟩,⟨(R u121 Z3058 121),(R Z6808 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4546 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,Z5397,Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z5844,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3428,(R Z7023 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z603,(R Z4952 u93 93),Z603,Z603⟩,⟨Z1427,(R Z5495 u117 117),Z1427,Z1427⟩,⟨(R (R Z2451 u109 109) u127 127),Z6240,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3632,Z7273,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z830 1),Z5039,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1701 65),Z5596,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2706 116),Z6572,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z4054,(R Z7578 u28 28),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4395 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5321,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z5734 u102 102) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3203 126),Z6849,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4632 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5426 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z5968,Z2226,Z2226⟩,⟨Z3498,(R Z7074 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z654,(R (R Z4971 u93 93) u109 109),Z654,Z654⟩,⟨(R u126 Z1544 126),(R Z5519 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6316 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3739,Z7337,Z3739,Z3739⟩⟩,⟨⟨(R Z885 u20 20),Z5206,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1771,(R Z5625 u109 109),Z1771,Z1771⟩,⟨(R u55 Z2828 55),Z6680,(R u55 Z2828 55),(R u55 Z2828 55)⟩,⟨Z4098,(R (R Z7648 u28 28) u108 108),Z4098,Z4098⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32678 ok32678)
