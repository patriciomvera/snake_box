import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s37485 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 8560289168072744091736) (lf 90117)) (node (lf 15235113123) (lf 8855446047466539712540) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535097922191368) (lf 8486511185782886891584) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7584194667) (lf 7231790284410349322248) (lf 7584194667) (lf 7584194667))) (node (node (lf 918828892453707908) (lf 105561169854471) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131661) (lf 963864885371519020) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 1080990361923141722) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 7969660049559096819724) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 918834389742878744) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1008905279020679220) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 1130488178797658132) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 7969930269934786052116) (lf 3227927) (lf 3227927))) (node (node (lf 10478020867438799962132) (lf 774704903854850076) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115624206496) (lf 126456051875942) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859683) (lf 1130517866820010022) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 8560262117887677497380) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 8486313016404165951532) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 963882478497087564) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 7305631303900850290696) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 123153356161031) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 94566053920812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 137998105485324) (lf 119311307415701) (lf 119311307415701)) (node (lf 892989) (lf 7305631306099873546252) (lf 892989) (lf 892989))) (node (node (lf 1253401) (lf 83570937249816) (lf 1253401) (lf 1253401)) (node (lf 8120606745) (lf 112162400469050) (lf 8120606745) (lf 8120606745)) (node (lf 123159866687640) (lf 1130494776001740822) (lf 123159866687640) (lf 123159866687640)) (node (lf 3195173) (lf 8781505945485701529622) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 810733702887145500) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1008918473160097850) (lf 14161600707) (lf 14161600707)) (node (lf 129757540286628) (lf 1130514568956166192) (lf 129757540286628) (lf 129757540286628)) (node (lf 3178833) (lf 8560262121186212380714) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 810742494416699399) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 954857684640153644) (lf 11879637157) (lf 11879637157)) (node (lf 8117504253868195217548) (lf 8855401042256591503444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510795824) (lf 8781505937789120135176) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 7084252369413516525592) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 1008905279020417076) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511405016791359471638) (lf 1130488177992351752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 7969885229540465754124) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 8265096191712208519192) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584825526706189451290) (lf 1080969475899916352) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 1130512368456482842) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 8191120065332397817882) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293661) (lf 1008892084880883740) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 123153356161082) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 1130514570432561222) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 8191327250706466537534) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 116560447045643) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 7822338316140471222316) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 117655797973078) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 8560262102494514708488) (lf 974931) (lf 974931))) (node (node (lf 86321931657349) (lf 774702705905336344) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959857203) (lf 918833287144243252) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 1130488178260787212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 7969687075554907602964) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 8486511163792654336024) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341791) (lf 116560447340628) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315920) (lf 1130534359092019232) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473723) (lf 8781541979780278698016) (lf 3473723) (lf 3473723))) (node (node (lf 123158188531868) (lf 918820093944234012) (lf 123158188531868) (lf 123158188531868)) (node (lf 5436399625) (lf 8265096213702441074752) (lf 5436399625) (lf 5436399625)) (node (lf 8121032807) (lf 1130534362850115672) (lf 8121032807) (lf 8121032807)) (node (lf 3457387) (lf 8781623065464292442182) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 1315079681447600162) (lf 1035913684256079900) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 58829979623499) (lf 1035933474525855808) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194605) (lf 5682272789415183171592) (lf 7584194605) (lf 7584194605))) (node (node (lf 385041) (lf 1080976068271767563) (lf 385041) (lf 385041)) (node (lf 59926403964965) (lf 1035922479141044268) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 131949449314394) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 6051207673089068548108) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777027746147745798) (lf 1008906382290452504) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12148048020) (lf 98964100300852) (lf 12148048020) (lf 12148048020)) (node (lf 66526426865689) (lf 1130496974890811412) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 8560262109091584475156) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 8855211860285916020764) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953452704) (lf 12214796394) (lf 12953452704) (lf 12953452704)) (node (lf 1859779) (lf 1130534359494672422) (lf 1859779) (lf 1859779)) (node (lf 3490121) (lf 7305793449980110340134) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 100067101327404) (lf 12148121765) (lf 12148121765)) (node (lf 12249124497688531386380) (lf 112158239834188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503521126143666995246) (lf 7231862342004387381256) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1812111379) (lf 1080990361923141643) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 918834391621926964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 972894631594852500) (lf 137999850315814) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1941725) (lf 6272631652368769122316) (lf 1941725) (lf 1941725))) (node (node (lf 18143619768329) (lf 8265006119719660945432) (lf 18143619768329) (lf 18143619768329)) (node (lf 171531867521048) (lf 123157516910650) (lf 171531867521048) (lf 171531867521048)) (node (lf 50033349713947) (lf 1130512368188047382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 8560172038198548529174) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 954863187030343708) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1080980466318344250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 1130531061630828592) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 8781587024572645507120) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 918828887084204043) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 1035922479140782124) (lf 15637815463) (lf 15637815463)) (node (lf 8707854109071898083468) (lf 1008922871877861460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074417) (lf 7969876220142187741192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29139004497941) (lf 702645111867277336) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 98964100038708) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881991) (lf 1130496974085505032) (lf 122610110881991) (lf 122610110881991)) (node (lf 3285391) (lf 8191264172823892541452) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507017) (lf 954846691940007960) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 112162400583756) (lf 4094124061) (lf 4094124061)) (node (lf 6510338135) (lf 1130525562596212762) (lf 6510338135) (lf 6510338135)) (node (lf 3309873) (lf 8191264180520473935898) (lf 3309873) (lf 3309873))) (node (node (lf 87045020344130017658339344) (lf 85769960505372) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736550504384708614) (lf 131948912394298) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941351) (lf 1071965570817966150) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375457) (lf 7969885260326791331908) (lf 3375457) (lf 3375457)))) (node (node (node (lf 42334217805837) (lf 131953610063883) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831861283) (lf 918828889097732140) (lf 58827831861283) (lf 58827831861283)) (node (lf 7584096337) (lf 1008923972329013334) (lf 7584096337) (lf 7584096337)) (node (lf 2056439) (lf 5534689831825006821388) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235077) (lf 810731499703140376) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 954862083089530932) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1130496974353940492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 7969714097152671875092) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 8855473066865280729112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564854) (lf 117659958853718) (lf 1564854) (lf 1564854)) (node (lf 123710025212065) (lf 1130507971080994852) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244351) (lf 7969759141945038684196) (lf 3244351) (lf 3244351))) (node (node (lf 2885984291) (lf 954848890023739420) (lf 2885984291) (lf 2885984291)) (node (lf 5973352517) (lf 954868682172563520) (lf 5973352517) (lf 5973352517)) (node (lf 16175145191) (lf 5460866824533992112136) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 8560226109981379395658) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 819754099771080748) (lf 11611185315) (lf 11611185315)) (node (lf 12175328519691929477130) (lf 105561170198592) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16175177901) (lf 7305586267904576503816) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 1035945568885194759) (lf 1140957193) (lf 1140957193)) (node (lf 90673421238059478307651596) (lf 8486511174787770613804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308436063486623812) (lf 1080987063388291168) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 7969669056758351577100) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 100065759658008) (lf 118207768879251) (lf 118207768879251)) (node (lf 855784546461073558) (lf 1008905280631341108) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901657) (lf 1130514567077117972) (lf 8120901657) (lf 8120901657)) (node (lf 3440925) (lf 8191048005539336503318) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 7084360458003596869660) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1008911876090232890) (lf 5033746499) (lf 5033746499)) (node (lf 15638225093) (lf 1130514568553513002) (lf 15638225093) (lf 15638225093)) (node (lf 3260747) (lf 7969786166841337839658) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409392645) (lf 100065758871563) (lf 1409392645) (lf 1409392645)) (node (lf 1324083581831888902) (lf 963870387358842924) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 114912724082829) (lf 8855473095452583051340) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 7231871349203642138632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 131948912394251) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 1008906384169500724) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 138001997799494) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986733119) (lf 7674611223571009454092) (lf 7986733119) (lf 7986733119))) (node (node (lf 18143619751945) (lf 864774699392434200) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064422427) (lf 12214796346) (lf 33539064422427) (lf 33539064422427)) (node (lf 1558295504352788506) (lf 1130525562327777302) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 7969930271034297679894) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1035927980323160092) (lf 6375858207) (lf 6375858207)) (node (lf 5704818693) (lf 117654858416186) (lf 5704818693) (lf 5704818693)) (node (lf 61029808136231) (lf 1130517868430622782) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 7674728344649111994430) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 100067638149131) (lf 319495) (lf 319495)) (node (lf 15637717129) (lf 7527136367765052981292) (lf 15637717129) (lf 15637717129)) (node (lf 1958097) (lf 8855473099850629562452) (lf 1958097) (lf 1958097)) (node (lf 1085498367919587536) (lf 8191246156226359771144) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83417800140907063963435012) (lf 819749700382326808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 864790090541957172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311441649815) (lf 1130514566271811592) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 8781587004781436207116) (lf 3482023) (lf 3482023))) (node (node (lf 119307817394313) (lf 963853890255241240) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094074925) (lf 1080976072969683020) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1130494776672829472) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 8560262112390119358490) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972785569808) (lf 8265006121918684200988) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15503909063) (lf 7896125303430559924288) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394278) (lf 1130534361910591562) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 8191327254005001420868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293049477) (lf 7114014727) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 8265096202707324796972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206733) (lf 1080981565830152278) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 810731501850624024) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 8855392017465150701620) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 1130512367516958732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 8781505944386189901844) (lf 3260687) (lf 3260687))) (node (node (lf 1278107) (lf 1080947481506611224) (lf 1278107) (lf 1278107)) (node (lf 4362592305) (lf 126456051843162) (lf 4362592305) (lf 4362592305)) (node (lf 123709890961569) (lf 1130525563267301412) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375425) (lf 8781505953182282924068) (lf 3375425) (lf 3375425))) (node (node (lf 11208532131) (lf 963856089278496796) (lf 11208532131) (lf 11208532131)) (node (lf 5973254153) (lf 963875880487796800) (lf 5973254153) (lf 5973254153)) (node (lf 61030076801099) (lf 7231754255613330292744) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441009) (lf 8781623067663315697738) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 7822230229749414133804) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 954875279242330188) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8781325793804024987656) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 7114276871) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 1035922479409578028) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 126451891126374) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805122822326) (lf 7674539165976971395084) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117657945956498) (lf 1008889885857628184) (lf 117657945956498) (lf 117657945956498)) (node (lf 1107989974220062870) (lf 1080962874132480052) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622493337) (lf 1130534358286712852) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211553) (lf 8781370837496880168982) (lf 3211553) (lf 3211553))) (node (node (lf 990879889489084556) (lf 8264952078723155656732) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713411) (lf 105561169854522) (lf 13624713411) (lf 13624713411)) (node (lf 15637979301) (lf 1130531061228175402) (lf 15637979301) (lf 15637979301)) (node (lf 3391821) (lf 8781505956480817807402) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 83569997447179) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 1080963977670688812) (lf 12282290339) (lf 12282290339)) (node (lf 114912724033677) (lf 1080976068808933452) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 7231979435594699227144) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 131949449314315) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 100067638706228) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 138004682154094) (lf 65427317907527) (lf 65427317907527)) (node (lf 210014640521278) (lf 7969786150348663422988) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214797321) (lf 8855355973274968883224) (lf 2214797321) (lf 2214797321)) (node (lf 32439015923739) (lf 105565330817088) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1130494776270176282) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7305631313796454940698) (lf 3244331) (lf 3244331))) (node (node (lf 18143888220177) (lf 864776894657544220) (lf 18143888220177) (lf 18143888220177)) (node (lf 14295867589) (lf 7114276922) (lf 14295867589) (lf 14295867589)) (node (lf 108203214755541699262988326) (lf 1130534361105285182) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 8781541996272953114686) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10268778629) (lf 98963160465419) (lf 10268778629) (lf 10268778629)) (node (lf 127554490237064) (lf 8486367059599694495788) (lf 127554490237064) (lf 127554490237064)) (node (lf 1827015) (lf 1080980466855444564) (lf 1827015) (lf 1827015)) (node (lf 1085497268139327664) (lf 8191291192222633558024) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607917) (lf 8855301945472603127860) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 1130531058946473992) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 5903633724897170210836) (lf 3211529) (lf 3211529))) (node (node (lf 972865490711134344) (lf 1035911484024766488) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564735) (lf 1008922876978135124) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130512368859136032) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 7969849211738563002400) (lf 3277113) (lf 3277113))) (node (node (lf 123708011454617) (lf 864776898415689756) (lf 123708011454617) (lf 123708011454617)) (node (lf 7047012421) (lf 918839884214009920) (lf 7047012421) (lf 7047012421)) (node (lf 9076870067985174806694) (lf 1130531063778312272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539303) (lf 8560226107782356140102) (lf 3539303) (lf 3539303)))) (node (node (node (lf 94568470126724) (lf 1008911876090232843) (lf 94568470126724) (lf 94568470126724)) (node (lf 1400994) (lf 954857687056285740) (lf 1400994) (lf 1400994)) (node (lf 131956429430988) (lf 123152416637018) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309074) (lf 8855247886883911794712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074917) (lf 8486466143189543338036) (lf 4094074917) (lf 4094074917)) (node (lf 8120901719) (lf 1130522263121756172) (lf 8120901719) (lf 8120901719)) (node (lf 3195157) (lf 7969885233938512265236) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 7084324429206577840156) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575905) (lf 1035951071812173920) (lf 4362575905) (lf 4362575905)) (node (lf 1013431976714764448) (lf 1130507971215212582) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 8191291207615796346916) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 1035913683048022044) (lf 11476983971) (lf 11476983971)) (node (lf 7047094281) (lf 1035933474257322048) (lf 7047094281) (lf 7047094281)) (node (lf 13355938164705535475754) (lf 7969624018563054534664) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359091) (lf 8781623070961850581072) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 8781695132953935151192) (lf 155653)) (node (lf 8338730055520019054755) (lf 1008892086491807772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098593280008) (lf 1008911876761583680) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7315742797) (lf 7674512142180183867400) (lf 7315742797) (lf 7315742797))) (node (node (lf 139275) (lf 105561169854475) (lf 139275) (lf 139275)) (node (lf 59926672416811) (lf 8855401020266358947884) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 126451891093594) (lf 6107619411) (lf 6107619411)) (node (lf 958517) (lf 8191020978444014092300) (lf 958517) (lf 958517))) (node (node (lf 47830836387863) (lf 954863186761908248) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148162724) (lf 1035926877187555380) (lf 12148162724) (lf 12148162724)) (node (lf 53332287332377) (lf 1130491477332590612) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 8191291198819703324692) (lf 3277079) (lf 3277079))) (node (node (lf 10478020867438799962124) (lf 8264916049926136627228) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953567408) (lf 1080990366620844134) (lf 12953567408) (lf 12953567408)) (node (lf 7181492323) (lf 1130522264866586662) (lf 7181492323) (lf 7181492323)) (node (lf 3375433) (lf 8781623046772594769956) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 1482917) (lf 810742498040643628) (lf 1482917) (lf 1482917)) (node (lf 59928551710733) (lf 1008918473160212556) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960551) (lf 7674566185375712411656) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436219409) (lf 123153356161035) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 1080958476622889004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 137999045009434) (lf 121510330671253) (lf 121510330671253)) (node (lf 208914994790460) (lf 7674566187574735667212) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 18143619768341) (lf 7527136356769936703512) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120705049) (lf 116560447045690) (lf 8120705049) (lf 8120705049)) (node (lf 123159866671256) (lf 1130496975025029142) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227941) (lf 7305793441184017317910) (lf 3227941) (lf 3227941))) (node (node (lf 4228128799) (lf 100066027585564) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 112158239719482) (lf 15235342531) (lf 15235342531)) (node (lf 129757942939812) (lf 1130517867491098672) (lf 129757942939812) (lf 129757942939812)) (node (lf 3342673) (lf 8781623050071129653290) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 810742494416699403) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 963864884029112364) (lf 11208532105) (lf 11208532105)) (node (lf 8707800064226900869260) (lf 963886876543598676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488242360368) (lf 7305793433487435923464) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 7895909108658213191704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 1035926877187293236) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215052822) (lf 1130491476527284232) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3219847) (lf 8191246158425383026700) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507029) (lf 8486457120597125791768) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575931) (lf 105565331062848) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034775) (lf 1130514567479771162) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 8191210137324945391642) (lf 3178801) (lf 3178801))) (node (node (lf 53328528744465) (lf 1035913683047759900) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 126450951569466) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1130517868967493702) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211615) (lf 8560262132181328658494) (lf 3211615) (lf 3211615)))) (node (node (node (lf 614411) (lf 12214550539) (lf 614411) (lf 614411)) (node (lf 58827026571307) (lf 918828888023990316) (lf 58827026571307) (lf 58827026571307)) (node (lf 6510223437) (lf 8486511197877514797142) (lf 6510223437) (lf 6510223437)) (node (lf 811091) (lf 8781623031379431981064) (lf 811091) (lf 811091))) (node (node (lf 99516339658901) (lf 8855211858086892765208) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840787) (lf 8855355988668131672116) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571222) (lf 1130491476795719692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 8781343814799604269076) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 1008889886529028120) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 117659958722646) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457315872) (lf 1130494776941264932) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506491) (lf 7969930276531855818784) (lf 3506491) (lf 3506491))) (node (node (lf 123158188531864) (lf 954848888949997596) (lf 123158188531864) (lf 123158188531864)) (node (lf 7047159879) (lf 8486457142587358347328) (lf 7047159879) (lf 7047159879)) (node (lf 8121098345) (lf 1130531064717836382) (lf 8121098345) (lf 8121098345)) (node (lf 3506539) (lf 8560289158177139441734) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548871) (lf 3473785) (lf 548871) (lf 548871)) (node (lf 1315075282931302404) (lf 1080949679992946716) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979607107) (lf 8855473088855513284672) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315497005) (lf 5903633718300100444168) (lf 7315497005) (lf 7315497005))) (node (node (lf 385035) (lf 1035944469373550603) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 94565114265644) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1035951066711900256) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 7231799293808627335180) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044749778950) (lf 1035927980054724632) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015642841255) (lf 8486511179185817124916) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 1130500273425743892) (lf 8120967257) (lf 8120967257)) (node (lf 3277083) (lf 8781623037976501747732) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 774704905868115996) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 131953610129520) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1130500274902138922) (lf 1859747) (lf 1859747)) (node (lf 3162443) (lf 7674728331454972461094) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 864791195556511788) (lf 11611185285) (lf 11611185285)) (node (lf 12249124496039062568972) (lf 1008918473831350348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194343) (lf 7305649318299359805448) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 126451891093511) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 954863188640956468) (lf 3288719403) (lf 3288719403)) (node (lf 990909030104334484) (lf 138000118751274) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16779149532) (lf 7674584201973245181964) (lf 16779149532) (lf 16779149532))) (node (node (lf 2214797335) (lf 8486367048604578218008) (lf 2214797335) (lf 2214797335)) (node (lf 1405189058732654616) (lf 126456051843130) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1558297154224275530) (lf 1130514567211335702) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 7674737329858134196246) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 963870386285101084) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 116556286296122) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1130534360165761072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 8191327243009885143088) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 1035922479140667403) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 94565114003500) (lf 15637733513) (lf 15637733513)) (node (lf 1712331) (lf 8855446078252865290324) (lf 1712331) (lf 1712331)) (node (lf 132507191877809) (lf 8560172030501967134728) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190542357) (lf 8855139800492854706200) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678124) (lf 7527136372163099492404) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135804653084887) (lf 1130500272620437512) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293443) (lf 7969930265536739541004) (lf 3293443) (lf 3293443))) (node (node (lf 88520954912905) (lf 963853889181499416) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362575925) (lf 1008918478931624012) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1130531060154433562) (lf 6510338079) (lf 6510338079)) (node (lf 3375413) (lf 8191291202118238208026) (lf 3375413) (lf 3375413))) (node (node (lf 87046200935750735069642768) (lf 7527136358968959959068) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430036163) (lf 8053932090) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 1130534361642156102) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 8560181070686570725444) (lf 3408225) (lf 3408225)))) (node (node (node (lf 80999653353768227677749252) (lf 12214796299) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8855355984270085161004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223377) (lf 1035945569153761366) (lf 6510223377) (lf 6510223377)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 7527082313574408159256) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388643) (lf 8265096207105371308084) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1130500272888872972) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 8781388850795878055956) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 1035911485232824344) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 1080981570527821910) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 1130512369127571492) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 7969786163542802956324) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 8855392004271011168284) (lf 2886000675) (lf 2886000675)) (node (lf 7047094341) (lf 963875879414054976) (lf 7047094341) (lf 7047094341)) (node (lf 1974505) (lf 5534653800828964536328) (lf 1974505) (lf 1974505)) (node (lf 3309935) (lf 8781587038866296668234) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 810742494819418156) (lf 12148056227) (lf 12148056227)) (node (lf 12175328519691862294538) (lf 1080969471739166784) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941709) (lf 7674521149379438624776) (lf 1941709) (lf 1941709))) (node (node (lf 2214731789) (lf 1035945568885194763) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238057828838834188) (lf 1008900881645305900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486623764) (lf 123153356243040) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 8559964867118130970636) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 864774695634288664) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161190) (lf 1035926877456089140) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 1130517865612050452) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490077) (lf 8781343815899115896854) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 7527082315773431414812) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570650179) (lf 1035933474257109050) (lf 5570650179) (lf 5570650179)) (node (lf 15638225061) (lf 1130517867088445482) (lf 15638225061) (lf 15638225061)) (node (lf 3293515) (lf 8781442906086034505770) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 1008889885857349639) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 100067101589548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 1035940072535146572) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946225) (lf 7305658325498614562824) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 8053932039) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 1035927981933772852) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 138002266234954) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449862207) (lf 7969759128750899150860) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214797333) (lf 7896125281440327368728) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115755) (lf 918839889314283584) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1130534358420930582) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 8560226081394077073430) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 100066027978780) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 117655797940282) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 1130525565012131902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408215) (lf 8781532989073698357310) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 918833285130780683) (lf 581639) (lf 581639)) (node (lf 15637815433) (lf 7896071249239915102252) (lf 15637815433) (lf 15637815433)) (node (lf 1663175) (lf 1035944470581657684) (lf 1663175) (lf 1663175)) (node (lf 1085498367919587504) (lf 8560181037701221892104) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83418980732527781374738436) (lf 774702702684110872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333661712) (lf 8265006135112823734324) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135804250415255) (lf 1130517864806744072) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 8191327223218675843084) (lf 3514795) (lf 3514795))) (node (node (lf 720660063086346376) (lf 8855401009271242670104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074909) (lf 112162400829516) (lf 4094074909) (lf 4094074909)) (node (lf 12913153249393756520478) (lf 1130496975696117792) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3178809) (lf 7305703374689027883040) (lf 3178809) (lf 3178809))) (node (node (lf 106113677893785) (lf 8486367050803601473564) (lf 106113677893785) (lf 106113677893785)) (node (lf 126458200121538) (lf 918839883140268096) (lf 126458200121538) (lf 126458200121538)) (node (lf 8781695141208057757862) (lf 1130522267685158992) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359079) (lf 8560262135479863541828) (lf 3359079) (lf 3359079)))) (node (node (node (lf 112710479093893) (lf 7114014731) (lf 112710479093893) (lf 112710479093893)) (node (lf 11544125602) (lf 8486457131592242069548) (lf 11544125602) (lf 11544125602)) (node (lf 16174948557) (lf 117655798104150) (lf 16174948557) (lf 16174948557)) (node (lf 2056403) (lf 6272559594774731063308) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283269) (lf 8264952076524132401176) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074931) (lf 954862085102796852) (lf 4094074931) (lf 4094074931)) (node (lf 48934106603545) (lf 1130514566540247052) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 7453367392674450538516) (lf 3293455) (lf 3293455))) (node (node (lf 10470252690) (lf 6641602571436743295004) (lf 10470252690) (lf 10470252690)) (node (lf 4362592289) (lf 12214681690) (lf 4362592289) (lf 4362592289)) (node (lf 123709890896033) (lf 1130534359360454692) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 7969885242734605287460) (lf 3408193) (lf 3408193))) (node (node (lf 11476967587) (lf 8855401011470265925660) (lf 11476967587) (lf 11476967587)) (node (lf 7046995977) (lf 8855401031261475225664) (lf 7046995977) (lf 7046995977)) (node (lf 61030076604459) (lf 7305541231908302716936) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 8560289160376162697290) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 7896017206044386557996) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 963882476483821644) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 5903651732698609958920) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 1035951066443415559) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 8855473077860397006892) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 1080990362460094566) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147481) (lf 7969687071156861091852) (lf 8121147481) (lf 8121147481))) (node (node (lf 963870386017198226) (lf 1035911484024504344) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 98964100431924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 1130488178931875862) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244321) (lf 8781415873493153955862) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 8486313007608072929308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 954875276826345530) (lf 14161584323) (lf 14161584323)) (node (lf 129757943185604) (lf 1130534359763107882) (lf 129757943185604) (lf 129757943185604)) (node (lf 3440973) (lf 8191291210914331230250) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000343173) (lf 100066027339787) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 100067101835308) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301325) (lf 963886874530332756) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 7305766411889671651336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 6346382606463792283672) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 864790088797077556) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1130480481410842632) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014103650366) (lf 7674701295563557027852) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972959257) (lf 918817894920978456) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455804051498) (lf 1008911881861857344) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832803997) (lf 1130496975293464602) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 7674566195271317061658) (lf 3260715) (lf 3260715))) (node (node (lf 35736342732825) (lf 918820090991296540) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 131948912263226) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118569510) (lf 1130512371275055172) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391835) (lf 7969903271426765963326) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10201669764) (lf 1080962874132037643) (lf 10201669764) (lf 10201669764)) (node (lf 127555161342088) (lf 864785693569187884) (lf 127555161342088) (lf 127555161342088)) (node (lf 1958087) (lf 1035945568885227606) (lf 1958087) (lf 1958087)) (node (lf 974965) (lf 8560226073697495678984) (lf 974965) (lf 974965))) (node (node (lf 99516339626131) (lf 7895981166252251250712) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 864790092555223092) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068439) (lf 1130534357481406472) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 7674521155976508391444) (lf 3227913) (lf 3227913))) (node (node (lf 972865490711117960) (lf 83569997987864) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362592315) (lf 1035944474742407252) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 1130514567882424352) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309881) (lf 8191210140623480274976) (lf 3309881) (lf 3309881))) (node (node (lf 105563922071704) (lf 918820091930968092) (lf 105563922071704) (lf 105563922071704)) (node (lf 4765294601) (lf 8855355995265201438784) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 1071971068376105040) (lf 1908841) (lf 1908841)) (node (lf 3359083) (lf 8781587036667273412678) (lf 3359083) (lf 3359083)))) (node (node (node (lf 112160656171140) (lf 1035933474257109003) (lf 112160656171140) (lf 112160656171140)) (node (lf 1417261) (lf 963864884297777196) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1080987063388209242) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 810731503863889944) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074901) (lf 963869283418030132) (lf 4094074901) (lf 4094074901)) (node (lf 5973401625) (lf 1130525561656688652) (lf 5973401625) (lf 5973401625)) (node (lf 3227925) (lf 8560181044298291658772) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 7527046286976412385308) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 123157516992608) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714698912) (lf 1130511269750145062) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227975) (lf 8560226089090658467876) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 85769960767516) (lf 12013854883) (lf 12013854883)) (node (lf 7047159817) (lf 105560230543424) (lf 7047159817) (lf 7047159817)) (node (lf 13355938164705535279146) (lf 8559919828922833928200) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391859) (lf 8560289163674697580624) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1035913683316555804) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 7969660047360073564168) (lf 7315742765) (lf 7315742765))) (node (node (lf 139271) (lf 1035940071326973963) (lf 139271) (lf 139271)) (node (lf 33538124898341) (lf 963864886311043116) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430150867) (lf 131948912394330) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 963870386016665624) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148162708) (lf 98963160776756) (lf 12148162708) (lf 12148162708)) (node (lf 8120901717) (lf 1130493676355878932) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 8560226080294565445652) (lf 3293463) (lf 3293463))) (node (node (lf 10478020865789331144716) (lf 8486276978811053899804) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953567392) (lf 126456051990630) (lf 12953567392) (lf 12953567392)) (node (lf 6913024067) (lf 1130525563401519142) (lf 6913024067) (lf 6913024067)) (node (lf 3408201) (lf 8781695104366632828964) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 1351813) (lf 8855247897879028072492) (lf 1351813) (lf 1351813)) (node (lf 44535388872717) (lf 112157300310092) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 7969714090555602108424) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 126450951569415) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907596) (lf 100067638198324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573217476) (lf 137999447662624) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056429) (lf 7969714092754625363980) (lf 2056429) (lf 2056429))) (node (node (lf 13745439023113) (lf 7822284261949826400280) (lf 13745439023113) (lf 13745439023113)) (node (lf 171528109326360) (lf 117659958689850) (lf 171528109326360) (lf 171528109326360)) (node (lf 52232909905995) (lf 1130500273559961622) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260709) (lf 7453367393773962166294) (lf 3260709) (lf 3260709))) (node (node (lf 6375612447) (lf 864791194482769948) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1008922871206674490) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130522265537675312) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 8560289142783976652842) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 100067101212683) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 94564040261676) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898132620) (lf 116556286345300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312604388730732592) (lf 7453367386077380771848) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 8264843990133075312664) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 98963160514612) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 1130493675550572552) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 8781541968785162420236) (lf 3227907) (lf 3227907))) (node (node (lf 88520954929289) (lf 954846691000483864) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094124085) (lf 954875283403079756) (lf 4094124085) (lf 4094124085)) (node (lf 6510338139) (lf 1130517866014703642) (lf 6510338139) (lf 6510338139)) (node (lf 3211569) (lf 8781505947684724785178) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293657) (lf 85769020981276) (lf 53330676293657) (lf 53330676293657)) (node (lf 6912794691) (lf 1080990361923141690) (lf 6912794691) (lf 6912794691)) (node (lf 131407143526567) (lf 1130525565549002822) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 8781623061066245931070) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155085) (lf 126456051843083) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 8265060173910305767468) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965261) (lf 1008923971389489238) (lf 7583965261) (lf 7583965261)) (node (lf 679987) (lf 8560289124092278980616) (lf 679987) (lf 679987))) (node (node (lf 117108525703317) (lf 774702706844860440) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 918833288083767348) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 1130493675819008012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 7305631310497920057364) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 8855446045267516456984) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886466742) (lf 1008923976489762902) (lf 12886466742) (lf 12886466742)) (node (lf 1585320401457250336) (lf 1130496975964553252) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522875) (lf 8560262115688654241824) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 5973270537) (lf 954868681233039424) (lf 5973270537) (lf 5973270537)) (node (lf 16175145191) (lf 1130534363252768862) (lf 16175145191) (lf 16175145191)) (node (lf 3162479) (lf 7969930299621600002122) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1315079680977813508) (lf 85769960898588) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12175256454401242972170) (lf 1035933475465379904) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1974509) (lf 6124994647185017716744) (lf 1974509) (lf 1974509))) (node (node (lf 385055) (lf 116555346771979) (lf 385055) (lf 385055)) (node (lf 33538393350157) (lf 1080958476085837868) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 8855473106447699329120) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 7453160222693544607756) (lf 974951) (lf 974951))) (node (node (lf 10256777031044682629126) (lf 100065759543320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 1008905279691817012) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 1130507970007253012) (lf 6510288921) (lf 6510288921)) (node (lf 3293467) (lf 8781695095570539806740) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 819754098697338908) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 963875879145439290) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130507971483648042) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7674737338654227218470) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 918834391085056044) (lf 12148056197) (lf 12148056197)) (node (lf 12249124497688531337228) (lf 8855446073854818779212) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16108085478) (lf 7674584199774221926408) (lf 16108085478) (lf 16108085478))) (node (node (lf 3422773267) (lf 126451891093515) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 963870387895713844) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573102740) (lf 138000521404464) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986864223) (lf 7969732107153134878732) (lf 7986864223) (lf 7986864223))) (node (node (lf 1677910025) (lf 864774698452910104) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399019) (lf 12214681658) (lf 34638710399019) (lf 34638710399019)) (node (lf 1558297154224275482) (lf 1130517865746268182) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 7969885235038023893014) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 100066027847708) (lf 4228112407) (lf 4228112407)) (node (lf 5704818755) (lf 117653784674362) (lf 5704818755) (lf 5704818755)) (node (lf 65428391780423) (lf 1130512370872401982) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490133) (lf 8781623053369664536624) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 94565113888779) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 1080958476085575724) (lf 11879620745) (lf 11879620745)) (node (lf 1712327) (lf 1008922872817385556) (lf 1712327) (lf 1712327)) (node (lf 132507057856689) (lf 7674737322161552801800) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46732801155093) (lf 702645112806801432) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 7822284277342989189172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 1130507969201946632) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 8191291194421656813580) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394325) (lf 8265105198911463276568) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362575917) (lf 1035940076695896140) (lf 4362575917) (lf 4362575917)) (node (lf 6376087639) (lf 1130534358689366042) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 8781587012478017601562) (lf 3391797) (lf 3391797))) (node (node (lf 87046201075363972919820312) (lf 7822284264148849655836) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 15503777987) (lf 131949449314362) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 1130517869235929162) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 7969930296323065118788) (lf 3440993) (lf 3440993)))) (node (node (node (lf 81000833945388945089052676) (lf 6040272907) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 918828890037256236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965201) (lf 8855473100950141190230) (lf 7583965201) (lf 7583965201)) (node (lf 2023635) (lf 5903624713299868942348) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 7822230218754297856024) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 8486457135990288580660) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 1130507969470382092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 8781397857995132813332) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957988797898440714) (lf 1080947480969691160) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592317) (lf 117659958968406) (lf 4362592317) (lf 4362592317)) (node (lf 123710025113761) (lf 1130514568150859812) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309887) (lf 7674701308757696561188) (lf 3309887) (lf 3309887))) (node (node (lf 3422904355) (lf 954848890963263516) (lf 3422904355) (lf 3422904355)) (node (lf 5436383241) (lf 8265105220901695832128) (lf 5436383241) (lf 5436383241)) (node (lf 61030211084363) (lf 5682227753418909384712) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375473) (lf 8191327257303536304202) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 1351843) (lf 7084360466799689891884) (lf 1351843) (lf 1351843)) (node (lf 13758980291) (lf 954875278302806092) (lf 13758980291) (lf 13758980291)) (node (lf 1941677) (lf 7969669054559328321544) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 117654858416139) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307602444) (lf 8855446056262632734764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308434414017740820) (lf 1080987063925211232) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781943) (lf 6051225687487578062860) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 918817891968040984) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 8855473082258443518004) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441764505) (lf 1130522263658627092) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522845) (lf 7969714098252183502870) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 7822230220953321111580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644392003) (lf 105560230330426) (lf 6644392003) (lf 6644392003)) (node (lf 15235326117) (lf 1130522265135022122) (lf 15235326117) (lf 15235326117)) (node (lf 3342667) (lf 7674701312056231444522) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 1008889885857349643) (lf 4630618117) (lf 4630618117)) (node (lf 1324114368627269638) (lf 1035927981396901932) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 112713566560397) (lf 1080976068272013388) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 7674593206973476683784) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 8053932043) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 100067638591540) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 138002668888144) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652382) (lf 8191120057635816423436) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1677893641) (lf 8265060162915189489688) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115739) (lf 954868686333313088) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 1130491477735243802) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 8560262110191096102934) (lf 3162411) (lf 3162411))) (node (node (lf 53328528793629) (lf 1080963976596946972) (lf 53328528793629) (lf 53328528793629)) (node (lf 13758931139) (lf 123151745499194) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1130531062570352702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 7674737351848366751806) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 1035926877187244043) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 864785692495446060) (lf 96768164659336) (lf 96768164659336)) (node (lf 1827019) (lf 1080980466318524500) (lf 1827019) (lf 1827019)) (node (lf 1085498367919390896) (lf 7674755336560062316552) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 86321931657363) (lf 7084324427007554584600) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460909) (lf 8486367063997741006900) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631447) (lf 1130522262853320712) (lf 122609976631447) (lf 122609976631447)) (node (lf 3383707) (lf 8560262104693537964044) (lf 3383707) (lf 3383707))) (node (node (lf 972865490711134356) (lf 963853891194765336) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094009373) (lf 963886880704348244) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 1130500274231050272) (lf 15101321431) (lf 15101321431)) (node (lf 3211577) (lf 7969786161343779700768) (lf 3211577) (lf 3211577))) (node (node (lf 123705863938201) (lf 864776897476165660) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436399685) (lf 8265060184905422045248) (lf 5436399685) (lf 5436399685)) (node (lf 9076843046387410583718) (lf 1130525566220091472) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424615) (lf 7969930297422576746566) (lf 3424615) (lf 3424615)))) (node (node (node (lf 112711552835717) (lf 131948912001035) (lf 112711552835717) (lf 112711552835717)) (node (lf 1409195) (lf 954857686116761644) (lf 1409195) (lf 1409195)) (node (lf 16175079633) (lf 1080981566367072342) (lf 16175079633) (lf 16175079633)) (node (lf 2056371) (lf 6493920523659648335884) (lf 2056371) (lf 2056371))) (node (node (lf 6641530511650192507012) (lf 8486313005409049673752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187621) (lf 963869282344288308) (lf 3557187621) (lf 3557187621)) (node (lf 6510288983) (lf 936825696159399948) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223))) (node (node (lf 1269906) (lf 819749700650762268) (lf 1269906) (lf 1269906)) (node (lf 35738356162593) (lf 131953610063962) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 1130496976098770982) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522881) (lf 8781541981979301953572) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 963856090218020892) (lf 12013838499) (lf 12013838499)) (node (lf 7047159889) (lf 963875881427320896) (lf 7047159889) (lf 7047159889)) (node (lf 58830516477995) (lf 7453115184498247565320) (lf 58830516477995) (lf 58830516477995)) (node (lf 3482023) (lf 8191327260602071187536) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 810742496966901804) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162635) (lf 8265105227498765598796) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211051) (lf 7674539163777948139528) (lf 7584211051) (lf 7584211051))) (node (node (lf 5435957257) (lf 1035951066443415563) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 1035922480349102124) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 131949449314410) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121032793) (lf 6051252709085342334988) (lf 8121032793) (lf 8121032793))) (node (node (lf 117659959230615) (lf 83569997725720) (lf 117659959230615) (lf 117659959230615)) (node (lf 4362510361) (lf 1080962874669400116) (lf 4362510361) (lf 4362510361)) (node (lf 1008925627905638552) (lf 1130491477466808342) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293473) (lf 7674701301061115166742) (lf 3293473) (lf 3293473))) (node (node (lf 990879889489035404) (lf 810733701947621404) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235326147) (lf 963882476215304250) (lf 15235326147) (lf 15235326147)) (node (lf 129757943185572) (lf 1130507971886301232) (lf 129757943185572) (lf 129757943185572)) (node (lf 3457357) (lf 8781587021274110623786) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 1035913683047514123) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 864785690750566444) (lf 15503646887) (lf 15503646887)) (node (lf 121509793800333) (lf 8265105231896812109908) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 7674701293364533772296) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 6641530511643681980440) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 918833285130829876) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 1130484879457419272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 7969849200743446724620) (lf 3162371) (lf 3162371))) (node (node (lf 5972893705) (lf 7896161310237346398232) (lf 5972893705) (lf 5972893705)) (node (lf 11584834534455804051482) (lf 1035933479626129472) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 1130500273828397082) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 7969714100451206758426) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777241) (lf 954848888547131420) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931077) (lf 8053801018) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643271) (lf 1130525565414785092) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 7969930293024530235454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 105565330604039) (lf 106507) (lf 106507)) (node (lf 127555161325704) (lf 8855301941074556616748) (lf 127555161325704) (lf 127555161325704)) (node (lf 1958111) (lf 117654858448982) (lf 1958111) (lf 1958111)) (node (lf 958563) (lf 8781587002582412951560) (lf 958563) (lf 958563))) (node (node (lf 117108525670547) (lf 774702704831594520) (lf 117108525670547) (lf 117108525670547)) (node (lf 131954281685164) (lf 8265060178308352278580) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804116066455) (lf 1130484879725854732) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 7305604288900155785236) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1080947480969560088) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 116560447225940) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 1130517866417356832) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 8781505950983259668512) (lf 3359035) (lf 3359035))) (node (node (lf 123156108116120) (lf 8265060165114212745244) (lf 123156108116120) (lf 123156108116120)) (node (lf 5973352519) (lf 918839885153534016) (lf 5973352519) (lf 5973352519)) (node (lf 66528037642343) (lf 1130534362313244752) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391851) (lf 8191327255104513048646) (lf 3391851) (lf 3391851)))) (node (node (node (lf 112161729912964) (lf 105560230330375) (lf 112161729912964) (lf 112161729912964)) (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 123153356161114) (lf 5839167571) (lf 5839167571)) (node (lf 1126035161941164210) (lf 7453151215494289850380) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7822230220957683957892) (lf 100065759150104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 8855401024664405458996) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882073) (lf 1130534357749841932) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806208975238779502624) (lf 1080987068085960800) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1013431976446263456) (lf 1130512369261789222) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260743) (lf 8781587017975575740452) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 8486511165991677591580) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098593296452) (lf 1080969471202115648) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 13355929156955920744490) (lf 5534689829625983565832) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3473779) (lf 8781650092559614853200) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 8855473069064303984668) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50032947060803) (lf 1008911877701107776) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194637) (lf 8559955857719852957704) (lf 7584194637) (lf 7584194637))) (node (node (lf 253969) (lf 112157300195339) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 1008900880974168108) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 8053932122) (lf 14295916739) (lf 14295916739)) (node (lf 991351) (lf 8781316788803793485836) (lf 991351) (lf 991351))) (node (node (lf 84023517438318590189256710) (lf 100065759412248) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517749035156) (lf 1080962874132348980) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973385241) (lf 1130494775867523092) (lf 5973385241) (lf 5973385241)) (node (lf 3195163) (lf 8191327227616722354196) (lf 3195163) (lf 3195163))) (node (node (lf 10478020867438799912972) (lf 774704904928591900) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115624206496) (lf 131953610063978) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892579) (lf 1130531060959739942) (lf 1892579) (lf 1892579)) (node (lf 3457353) (lf 7969759143044550311974) (lf 3457353) (lf 3457353)))) (node (node (node (lf 106663500726404) (lf 3441023) (lf 106663500726404) (lf 106663500726404)) (node (lf 99517413499013) (lf 810742498980167724) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531386436) (lf 1080976068271882316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 8560009900915381501960) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 126450951569419) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 864791196093382708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679573217428) (lf 137999716098084) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056413) (lf 6125057699778824273932) (lf 2056413) (lf 2056413))) (node (node (lf 1677910037) (lf 7896071238244798824472) (lf 1677910037) (lf 1677910037)) (node (lf 171531867521076) (lf 12214550586) (lf 171531867521076) (lf 171531867521076)) (node (lf 52232909840411) (lf 1130507970141470742) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 7674728322658879438870) (lf 3309861) (lf 3309861))) (node (node (lf 2080595991) (lf 918834390011314204) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1035944469373550650) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 1130525564072607792) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 7969849220534656024624) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 864785690750451719) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 1008900880973905964) (lf 11879637129) (lf 11879637129)) (node (lf 8707854107422429315212) (lf 8486511196778003169364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074449) (lf 7674728314962298044424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801122323) (lf 8486204919017992585240) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672337) (lf 1080962874132086836) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 1130494775062216712) (lf 119311441748119) (lf 119311441748119)) (node (lf 3252619) (lf 7674755338759085572108) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394327) (lf 8855392002071987912728) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094124077) (lf 963882482657837132) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034719) (lf 1130522264061280282) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244337) (lf 7969876230037792391194) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293649) (lf 1080949679992553500) (lf 53330676293649) (lf 53330676293649)) (node (lf 6912925767) (lf 126451891093562) (lf 6912925767) (lf 6912925767)) (node (lf 127008828350631) (lf 1130531063107223622) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 24740957921293) (lf 12214681611) (lf 24740957921293) (lf 24740957921293)) (node (lf 58827831894059) (lf 8486421102795223040044) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 8855446079352376918102) (lf 62128917192781) (lf 62128917192781)) (node (lf 13651122103079349665842) (lf 8781650052977196253192) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 99516071190661) (lf 819754098428903448) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170915) (lf 7896161325630509187124) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 1130494775330652172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 1008889887468552216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1573055) (lf 1035945574254035030) (lf 1573055) (lf 1573055)) (node (lf 1585320401054597152) (lf 1130500274499485732) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277117) (lf 8781623044573571514400) (lf 3277117) (lf 3277117))) (node (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 7047012361) (lf 8855392024062220468288) (lf 7047012361) (lf 7047012361)) (node (lf 1908967) (lf 1130534363923857512) (lf 1908967) (lf 1908967)) (node (lf 3244399) (lf 8191291228506517274698) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 1315079681447600132) (lf 1080949680529866780) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12175328511995280900106) (lf 1080969471202246720) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175177933) (lf 7231799291609604079624) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961448981879765155846) (lf 1008923970718318603) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 90673421238059478307651620) (lf 94566053789740) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 1035951067651424352) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 7674521151578461880332) (lf 974935) (lf 974935))) (node (node (lf 100615582834835) (lf 1080963976328511512) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 8855446060660679245876) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 1130512368053829652) (lf 66526963769369) (lf 66526963769369)) (node (lf 3375389) (lf 7010456384819777716246) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 810733698726395932) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 105559156588602) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1130512369530224682) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 8560262118987189125158) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 100065758871559) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 954863188104085548) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1008918474770874444) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7969732104954111623176) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 131948912394247) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 100067638460468) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 138001460928574) (lf 1761367) (lf 1761367)) (node (lf 7986864191) (lf 7231889365801174908940) (lf 7986864191) (lf 7986864191))) (node (node (lf 5972893719) (lf 8855301930079440338968) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 131953610063930) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558297154224209946) (lf 1130522263792844822) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 7674755344256643710998) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 1008906382558887964) (lf 6375596055) (lf 6375596055)) (node (lf 5704884293) (lf 1008923970718318650) (lf 5704884293) (lf 5704884293)) (node (lf 65428391780391) (lf 1130514569895690302) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539285) (lf 7305793463174249873470) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 1080958476085461003) (lf 188423) (lf 188423)) (node (lf 15637815461) (lf 94566053527596) (lf 15637815461) (lf 15637815461)) (node (lf 1827025) (lf 1035944469642133588) (lf 1827025) (lf 1827025)) (node (lf 132506789224625) (lf 7969885227341442498568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801187861) (lf 6641602569237720039448) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 7896071253637961613364) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804250415303) (lf 1130512367248523272) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 8560226075896518934540) (lf 3449251) (lf 3449251))) (node (node (lf 119307280490633) (lf 8486466127796380549144) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575901) (lf 112162400714828) (lf 4362575901) (lf 4362575901)) (node (lf 6376087583) (lf 1130493677161185312) (lf 6376087583) (lf 6376087583)) (node (lf 3424565) (lf 8191327230915257237530) (lf 3424565) (lf 3424565))) (node (node (lf 87046201075363972919787536) (lf 864776896402423836) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023044291) (lf 7822338327135587500096) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 1130525565817438282) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490145) (lf 8560226106682844512324) (lf 3490145) (lf 3490145)))) (node (node (node (lf 81000834017446539126980612) (lf 126450682773515) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 7896161321232462676012) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078755344) (lf 1035945570093285462) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 7896017195049270280216) (lf 117108525670533) (lf 117108525670533)) (node (lf 819754100241744018) (lf 954862084163272756) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5973401685) (lf 891789699885613068) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 8191120062033862934548) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 83570937643032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356260897) (lf 123157516910682) (lf 35738356260897) (lf 35738356260897)) (node (lf 123709890961617) (lf 1130517866685792292) (lf 123709890961617) (lf 123709890961617)) (node (lf 3350935) (lf 7969849213937586257956) (lf 3350935) (lf 3350935))) (node (node (lf 6644129827) (lf 8265105201110486532124) (lf 6644129827) (lf 6644129827)) (node (lf 7047159877) (lf 8486466149786613104704) (lf 7047159877) (lf 7047159877)) (node (lf 59930564976683) (lf 5903588682303826657288) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408241) (lf 8560262138778398425162) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 7527082324569524437036) (lf 11611185315) (lf 11611185315)) (node (lf 13691871426) (lf 8855392030659290234956) (lf 13691871426) (lf 13691871426)) (node (lf 15906480301) (lf 8559964864919107715080) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 126450683035659) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 1008900882584829996) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486509076) (lf 1080990361923174502) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577650871) (lf 7305604284502109274124) (lf 16577650871) (lf 16577650871))) (node (node (lf 100065759912082) (lf 83568923983896) (lf 100065759912082) (lf 100065759912082)) (node (lf 1107986125593821334) (lf 1035926878395613236) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509721) (lf 1130525562193559572) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178785) (lf 8560009908611962896406) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489084564) (lf 810733700873879580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13356277955) (lf 1080969471201902650) (lf 13356277955) (lf 13356277955)) (node (lf 15906709701) (lf 1130525563669954602) (lf 15906709701) (lf 15906709701)) (node (lf 3375437) (lf 7969849217236121141290) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 1035911484024225803) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 100067101720620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301381) (lf 112158239965260) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913457) (lf 7674611221371986198536) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 131949449314311) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 1080963978207559732) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 138003608412254) (lf 52232641470535) (lf 52232641470535)) (node (lf 210014640652350) (lf 8560054939110678544396) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5972893717) (lf 918817893981454360) (lf 5972893717) (lf 5972893717)) (node (lf 34638576050203) (lf 963875885588070464) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 1130493676758532122) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 8781623039076013375510) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293663) (lf 100066028093468) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295802051) (lf 126450683035706) (lf 14295802051) (lf 14295802051)) (node (lf 108202919607636519910162470) (lf 1071961172771455038) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3490135) (lf 7969885257028256448574) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9739988966106397196292) (lf 98963160465415) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161342116) (lf 8265006130714777223212) (lf 127555161342116) (lf 127555161342116)) (node (lf 1958091) (lf 116556286476372) (lf 1958091) (lf 1958091)) (node (lf 1085498367650955440) (lf 7969930263337716285448) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 99516071190675) (lf 7527046284777389129752) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 864790091615698996) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 1130525561388253192) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 8781623033578455236620) (lf 3178761) (lf 3178761))) (node (node (lf 972861642219094152) (lf 1008889885857890328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 95507501207548606221221916) (lf 116560447094868) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15034212566) (lf 1130507970812559392) (lf 15034212566) (lf 15034212566)) (node (lf 3227961) (lf 7674701306558673305632) (lf 3227961) (lf 3227961))) (node (node (lf 123708011454621) (lf 8855301932278463594524) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973270597) (lf 8486421113790339317824) (lf 5973270597) (lf 5973270597)) (node (lf 9076870068535266164902) (lf 1044949470611832912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457383) (lf 8191291226307494019142) (lf 3457383) (lf 3457383)))) (node (node (node (lf 112711552966797) (lf 1008911876090232839) (lf 112711552966797) (lf 112711552966797)) (node (lf 11544125602) (lf 8855392013067104190508) (lf 11544125602) (lf 11544125602)) (node (lf 132506252353741) (lf 1035951066443415642) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 7822122132367603810436) (lf 810731502924365848) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187605) (lf 8265105214304626065460) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 1130517865075179532) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 7969876226739257507860) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 774704901707366428) (lf 1286173) (lf 1286173)) (node (lf 4362575921) (lf 12214796378) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764496) (lf 1130500274633703462) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 7969930278730879074340) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 1008892084881145884) (lf 15235063971) (lf 15235063971)) (node (lf 5973352457) (lf 1008911876090445888) (lf 5973352457) (lf 5973352457)) (node (lf 13355938164705535475786) (lf 7674476113383164837896) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506545) (lf 8560262142076933308496) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 1417381) (lf 8264952087519248678956) (lf 1417381) (lf 1417381)) (node (lf 44535388921869) (lf 8855401037858544992332) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 7231844327605877866504) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 123152416636939) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 1080958476085968940) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237781) (lf 137997837049864) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543863466164312) (lf 6125039685380314759180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117659959222418) (lf 1080947480969297944) (lf 117659959222418) (lf 117659959222418)) (node (lf 8120705077) (lf 105565330604090) (lf 8120705077) (lf 8120705077)) (node (lf 119311374647448) (lf 1130493676490096662) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178789) (lf 8191210135125922136086) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 8855247889082935050268) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 112156226453562) (lf 13624729795) (lf 13624729795)) (node (lf 127558517031076) (lf 1130512369932877872) (lf 127558517031076) (lf 127558517031076)) (node (lf 3490125) (lf 8191327239711350259754) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 85769020735499) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375714) (lf 918828887084318764) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898132676) (lf 963886875604074580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 7969849198544423469064) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 819740904289173528) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 98962086772788) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1130485978969063432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 8781505939988143390732) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929301) (lf 954846689926742040) (lf 88520954929301) (lf 88520954929301)) (node (lf 11584834534455803985946) (lf 105565330948160) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1008927826794610844) (lf 1130507970409906202) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391789) (lf 8781370839695903424538) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777233) (lf 85767947239452) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295801989) (lf 1080987063388209210) (lf 14295801989) (lf 14295801989)) (node (lf 128108608643239) (lf 1130534361507938372) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473755) (lf 8781587032269226901566) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 105565330604043) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 864785694508711980) (lf 1400875) (lf 1400875)) (node (lf 1071978771065159878) (lf 1080981565830021206) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 974947) (lf 8191327221019652587528) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 8264916047727113371672) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 8486421107193269551156) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1130485979237498892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 7674539170375017906196) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 83570937511960) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 1080980471016194132) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 1130525562998865952) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 7969885240535582031904) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453062808) (lf 8486421093999130017820) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7047094343) (lf 7896161332227578953792) (lf 7047094343) (lf 7047094343)) (node (lf 7584161895) (lf 1130525566756962392) (lf 7584161895) (lf 7584161895)) (node (lf 3441003) (lf 8560262136579375169606) (lf 3441003) (lf 3441003)))) (node (node (node (lf 112161730035853) (lf 105560230330379) (lf 112161730035853) (lf 112161730035853)) (node (lf 33538393350187) (lf 8486466138791496826924) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107603027) (lf 126450951569498) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 7674512144379207122956) (lf 991349) (lf 991349))) (node (node (lf 7822230220957885309060) (lf 864791194214334488) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025196665124454420) (lf 963869284357554228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288981) (lf 1130485979774369812) (lf 6510288981) (lf 6510288981)) (node (lf 3211543) (lf 8191264177221939052564) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 7895981168451274506268) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 123157517107296) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013430876934635680) (lf 1130514568285077542) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293511) (lf 8191327236412815376420) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 1008892085552283676) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473105837752328) (lf 105561170067520) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 1941613) (lf 5903624711100845686792) (lf 1941613) (lf 1941613)) (node (lf 3506547) (lf 8781695128555888640080) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p37485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d60d9895d00160a748504de190221c1a4aec36700160b54367c6a5054a021615481f304f1002e13a8d9b21aa43046d586cf050233f413e8d73008601e40c88d19031635340428177001502160218121026a016c66d400b8d9e09d46cd90d5218236ac1408cfd04fa35cc0218079032234641558061015202140058d33009e069c4adc1050e021e4636384318dde023a005c0850d9e09d46cd90d5218236ac1408cfd04fa35cc021807900fa002c0b68dd10a4e37942278ddd086213346f083dd09b2372a218c55703ae0d9a005cdab050233f40058dd102db114c21a84311b9636fc1ea8ddc801736ac1408cfd03223464054841905560184352895d0caa002c85a8de521ae1e44364870b02da09944ad8c8503a60b145fd50d780c210341c889f188b2372a005c1690e0e1c2c36186c90dda1e44047800b0819257620c844f087237946df81ab21ad021686a90c11b561b3c13a8d9b13e237440518ddd089e3794042852712ba34ca860c37f06cd25763528dab04fa0b1c04d8d7319b609440a2865312b927c61b390d506fe36ac22590c0810b1504043808521aa1b3c13a8d9b00c219cc33481012126041437f86c30e0e059c0b482650a4e37442298dcb09d212ec4f8895103aa151463250d7871e05a4206870b0fd21e4286ac2751b360da486a830f1b120acc0f580511ac242cc03090d7217f023c85f86f2a1bf0d9c1b590dd8392436e04790d9a15e1c5a86bd0d51ac21a9c049809919fa336c01c90b100f2065c0a0805aa1ab0da46b090b30cea19a4699804f02560c5c1b3836b0712424c08286fd0d7e1c5c86a81c90132091c66d50d582ee05c48518d4ca1a71afc36b8056a1a302c408b50cf820a433611890cb8e061fa439750c98136431e08280570dfa203c36b50c58072430e0a2805aa183028c6ee5093814a02ac84950bf846242f63668730a17720943eec8170fb942e6398808f0d9a1bca859c19f034242ca85bc1eb046142d60d781ab216734cc6a690b1817205d2857c80f0dd542b605190ab859242a63a190a78d7e1bac04746cf8d9e0da2852c24f0711428e0bb817902f6346467e909f808201e253dcdcb08a63742537c4a101f51fce31f86d18da21fca367ca7b21462a845378359213e1b3c66d46d58a8215ea367c5db0bd6179c5518a9d0c02160c34686b71042209c36a86cf0fda1f5431e83e10b65427e84f82531b5605446b0838906f6297a851c5db14de13ac1ac9098a1430e241b3509f8d4a19c401e803f0b41426634386b7203b407434f4a7b8d4a19c42ce909f1bce1a942f085e32132194453d8a9aa1331a9484c8cdb049a29ec3298a9aa133379c1f39098a13f19c4352859d14f62a746f386a50bbe2a8c3288653089a09346e583e719b529ee338866914f529be6f08a6f1bce0fd41f1909b9bba42662268dca94f708f42e84a6f94de2a845378a7b0bd62a8a53dca6f151e176c1ac86730cd2180453d863d0fda1b543ed88210d761adc2a0854d0cbe2a142fb84e30a4e0454849c1751a9929ee6f083dd08d2372c84a8a9694df424c84c8de10a22426c08781751a9a1a9c33984f90a0a29ec5218a6f02c6129c072897ea13713e446d50998ce619a408981152136372c26f909908aa374284ccde12132144447084090a0a0f5c46b88d9077236fa84ec2230605426e0ba8d4d1bc2114c26c8dd11bca149c84cc51111b9424e8488de10ce619a41878d330d3a379c849909909ca372c2ab84b51bca29f42a28a7aa1331a9433885c3212e0e5c12285a0a12f19cc33483d308b2138a849cde10d3a379c1258cdb21264256353844d08b215da849cde107ca372a848c6750cd20c5a847c6a5211b0b6c845c65308a2196282dc50b08d2178c82d50898a721292843c1fb03fa19f2369c6d3101942160de8562a107044c18b50818d12178434f418182c6060283fc6870d7141f62ff86aaa0f720143a6c8170e9941e60d98388a0ef1a441e384bca0e30b9418245658d4615948388814a0eb07d401350738ac21e9c838c8170f9541be242851520db14ec07284a68e231c443d4c8090f511ee63dc88230e1d41ae3e087d10ec541a63d2906790461ee2832c1d70afd418e25e87a50f63208c3d8474f90121d3a830c6712051417e29c8613077210fa82ec6b50c7a208441187eca0b71a7c82cc56120af201c40487cca0ab1aa425250538d0213bc23e8490a0a3006c01183c0a09f14cc0ee504d827e02c407a504ba096395c1ef8e4ea097411c72d83e31c994126394880f0e85411e1fa83dd1ca541160a5805a8efb1df40fbc7e90e0507d60fa81f70cf9410e0a281daa0831174328503f8cd619dc271503d828a07720a8c15100b540ee2279034a07305342915037816203da273c53508911386273866d09c140d6668852719ad40ce11185a2a0631134270502f8916123433d902d860640ae1168219004d40a629e86aaa04f1024301852b0d461ee4812c8231025408e35187410fea206a810c5350d55407e2048530a03b200c80dc8231041406680c8c4b09e2319a80cc4f70a02310280bc4870912009a80ad0150c0a088c58c5015843e088c51250138c120b14322501183f208fa807c543201b120c295500b8c0e109a804c4f90a162fb25b2c4f90a162d92803cbf509ea301a147c2c50c120a3a34fc67f0d3d40162328469185d) (ReplayFast.packedGroup 6 0x7ac88e82bb00a219d4338866906d20c5c11890b10e5a34f436386ef011e06ac6d3845908aa17646cf8da10b6217cc5e1816518fd447e33a866904ea0a6c1b3836904f2007418b83892186095288ec05f00c234f46c5911b82ea44660108278a22f014411890b703ca09e46c55109a1ce3552881c6ef21231b1c39690b68e8b0da4004800b0e8a368c6bb86cf04ea362c0f582bb00a208c439586c30f1a19d43349091062d44066d084531b3d42468588d3d0d9e09d46c58ceb00ba113c6d38937889611346d08d9f0be60e4429384128e93113c6d347459aee1b3c13a8d8b03d60aec02882310e5a1b1c3778ceb00ba025c0479091216234f40d58da700ba1cac361878d08aa11646d08d9f0be6107c20ac391081d002600586a70d4a1054367910100120d9c1b4830f047a0e243a28ceb1a4a440c0d781710312369c0e98d0b089e049c6d184551b4211142f9841f126d1d161c4836b010e0adc030874905020b243a187450d7e1b0c39a86e32212113c87f81710312112c0bb806b000a00c413685f31a214426352865521fa18e431b8d2d1bb2069c1228d451ade05c40bb9108a1fb2a6c3118a9e8e930e243528cdf034e06bc6708cfb02e2062422781d319ba195467b81270c7225a4311896c8013002c88082b700c21054367827521420d9c1b4836b061e43f40048cdf0e9209f46728243221a32ea3a4ccdf009e0adc03086730cd21d2467b844f19f6112c2268cf319e213a42f984bb150100261b58008a1fb33ac69282b700c2445c665824321fa359c0ba81710312029487b8d0aa22f013c0158091025a42ba87ec24321fa411601d9044801301841408095001144562298dc4a203105436782750016362c6749101012a0174158836706d20dac1878d23001244341458cc904863592880c4150d9e09d46748d8b00161a9c352836706d20c3c8508d23220206bc0b881891b2e074c684844f024e19546c984550c7211146c8841f1271444e3808104a223029405581751a75443e055895aa21b013c04d812d011e1bac37786bf0d8e1b5c380910b80ae000c082474981461d22167c2cf011d442604a8033220f01ac16486e310221d12882c8010e0143ee60786231815257604f837b21551f9638088010ddd105620a90b300160d9c1b4836b07120c3c873895d04f61f923a4c08f0c720b3e37982cf0d9b1b343a447e58d4a43ec043808d2202440c16487430d7e1f9487f844f08b2115432a9105034e34b469586390be62f240b28c84a20b35146a18d410c7217cc31482450b4e352a87fd0ff1a9206bc68d50ff834e06ac69850fb8d4a43ec69e8d8b21fe114c22684591b4219546d18da70be6149c6428635048a36a287fcd9f0486091466583e71b5143ee879800921f6113412190c8a1f7026c3528243048a08f46608ccf2192194c66c844b207618dc2d38c8080130ac416490ab0e86002402780530d7e348c694873508a609b42f98d2aa1e7017c0308d3aa193028c04d8cd292bb07c402186a50cea19cc338807d21f2030c0138245076a166a20ad0b300161a9433a82a312ba0d9c1b4836b061e0c0c1c490e721f2432420a90fb05fa19d433980c31a1633fc68082b1034e43ca87dca23047a188c51050f380be013c05590ab0146026c87b86730ce232f468980390896113403e802708720ea220acd3721fe1052864c6a505460e2487c836b220a43f4864865508e601f487d8d1f1a6e02ac87950fb84fa34ec69190fb1a11441687f910104fa440e69e81a71a49440669d81a71a4543fe68f81a71a6d432635282a3071243e433a830306d643f48648d37082b017c20a50fd9a7a359c6928d0b21f702ac87b50f98322427a87bc04f05fa049c192810521e21d4a864c27d1a76348c02780ab21ee01e40148041007234248648cc8a1ef06440e98d0905fa049c47b861d11f1105635282a30cea19cc6b38d1f1a6e359402780ab21e601f403c84190322030c6828027024e0e2c20a81051ada1bfc2f986c321eb1e3420750f3809e00a402080391a0a3314864c127219143c640786fca15f015c04790af0dad43b625d810ca1271fa4385495d84720da2005c6a50016257485a9093054642ce0fc8278a127002c87690b521823584859895d1ae60c3c699804f0256424c08286fd0d7e1b5c1238cdb005e026402b50b592ba35cc6c481e700a2002c13d90b5010e02348598d61218236ac1b390ef86d6435a824d049059142d600590b521d236aa876c2d506c943a616a8366a16b25746b98d8903ce002c35286750ce619a415f82ad054609e400e802102ea353402f90e1013e028c04d8d611bba336c227815106d20c5c22690b521cb137c08c50e1855a014485f50cf8e5a08c285ac051024205146999093034e433a4aed0e50242257485a8d6121ce35341b490e119b60134005829d1b560a6c6cd82ab21d21afc37e8729216e36241878d33212643ae0d38104a1d32574005829d1b56438466d809b0536366c155827b0e860b241b58366a1cb0d9c4ae90b51ac2439c6a6836900160a746d590e119b6026c026829b1b360aac030827b06d6439435f8729215642dc0d38d89061e34ca873c18b02e1439604d804d0dae1d0c164836b03b6064468c90e3805a04d402b50e186d2257402190b51ac2090c33a866921860c5a86bc2c9209208c286ac80f0e51)) (q (ReplayFast.packedGroup 6 0x36022d7c00b0012114c49b808305621a942d782cd0e861afc39a8c85089619522d7c4531afa09f46b182510896331c1f08d808a97002c00490b102be0a0c16586c721e6020c2a5800b0b6207ac0288083056237042d790c50c46002a2d7c00b0b6216a46e3808305621a9413e8d6b04a2112c32a8dc3219218e43118051190a2f240b285ada206023a165cd391a8616c42298d4085071b1c858815f0012002c35386a50be60a0c69c85b11a8211646a4861f089a1954642854d0a8a31c464884d10aed0a0e00586c70be642c4879815f01060ac400483590b5e40ec6c28459126e35f42d383911b0e0b2c14186330b5a0b343a186bf0f161cd420945ad8146113c6c042cba16243cc2f9903b1b0a11646be85ad0b4e24dc6c38ca90be60ac43528dbd225609fc198873514961afc151821b0c3e1d0c562834b05954096898903c8e6b1bac39a826d04de07a40b28d63011e094404d8cc68b5f002c36390b121e6057c04183590b5e16c485090f5050609fc8958cb108b232da3fcc6670d4640943fc512ba23e1ae2892c67f20fe447e3519025104136f63528dbca23b370c22c8dd4a1eb07ac02885f30562431613686c38e6e1b0c39590b6a143057c00586c70be640ee35285271b7b187c8728c849033206435146c7a16243cc0af800b01060ac40048d751a7601442d88d8f08a611646de8d911b2e06ac293808f0dda1bbc36186c70f1a1cb411885b11b1e114c6c880170c46104a163c04300f1057e858800b01060ac4004815f08a60b1c14d8d751a7636440318dbd00a2116488f47498e92023a6dec09f013602546a98cc9218a33a2544d131226d1d2637786c70e5a08d214dc27505361b3c01c805b028a4282163c15f08b242c4005808305620024163854b0be6226469c87491b092266030805103d61b24136872b10221cda3a4c00b0012020c0af82c70a9617cc12f806105621a9433886690356149c44c8c7f15161744151821b190e09445828749063e42aa3a4c44d2191152e030845908a642c46a18d7f1b9e06ac0f590e1013e026c04a8d5b19a2431467942c780c2116422990b1056209ec13e82810e9218e416282c70a96350c6bf8dcf0356229602887e7a1721b222a5c5f30fce152c0288a891131152e2f987e700c244742a586c70e5a1b242268d808a9f075c1c4454b8dde023c0d5854b034a153c69b8c791a6a2fec02181d700f11f9e0308cfb1ae236146ea804300a201f4364841908721cac6de86c3071e43d23a4c45921620ac43a485f30c521f9c363872d114a3614457c0510d91229635288af0ca617a4452903b18fd22be4578c8520771b24544c5271a711d26030845908a642c41588d431afe373c02886c903561cb436386ef011e028c134c44d1b99057e858800b0106002435286710cd217640af874904d240ec54490e58bd6194a81dc27d04f6018449b82b10c7244d4163826518fe40ec22590e5011e05942a79123889e3522872c061126e1bb437786c30d8e1e3439686c91afa35fc6b18391081e010c891503b80c224dc6c08d450d9244b43964a89a24a325a134c6a502be097c89c815f00c2002433486710bb242c4041800b0d4a2a245248a99228609a42f98655089635fc6a1816502c643844c2809b226240ea3a4c15f00c2002449b86690ce21764858800b01060ac436790e522560a0404a8748a25701846738ce119c61b2404f819f21714396041912b216219cc33480a30136025467b8cbb089e0514898805b207a006c2ba90e4a2571b3c0af80090cd219c42ec90b10106002c352912b0caa450c1408cf119c233dc31c83e1226644c465d5143953243f630e90fca257018449b90b10562113c88e82810e9144760308ce719c233ec88e86c88e930ac45448a49153218743a4415f801224dc00580830562057c14d8d751b1e332404d83e12256364a8a0c6eb101e1b8289fc439227b011403e513b8d4a44e610f82a2853709d414d86ce82bf057c13c8367003a016c0a2838882bf002449b86690ce21764858800b01060ac435290f31aea34ec898815f2266194c12882a31aca079c11987290d7e1d0c89b8ce9012a0a2c1665137807201e20afc2b10d4a18dc6cc8251054635940f382330e5a1b1c377913502be1874502415f82be058c04782c7151144d630e8bc2a26732045e28163140d44c6353912f00b605140a08196a25f1a9c01c803b033544b63638165086144ae8588d3b21e6113c88fc2351b2e447639681ab0f210a6e13a829b04a9445e400877a8e9342c41b3836b05a21d0c35f86eb0e52023c11a87489b2b366434e8d94a1871cc43e3877e926f01440298d7c8e93059469c474583ca09e2364c1eb0465020e004800b1aee1d1488e80830d92447c6c5912b00721d246d180a1218635523a4d0b11a7a445c39586c3126e1d2288bc2bb222d44ae6bb911f1b1642c469e80830576332c04e8da3089e369c49b86c30e56445a49bc78d126d448e20c807c8d9344740438745001600246bb82bb00a2349488f8d8b03d6448c66580991aaa439c69e823101561cbc3648703225304b40825123801235dc0058745223e362c0f58d25223a021c15d80510072448c87382311a7a1cbc05586c90e060414893c12100b544961328bc4a24719d4334831707120d92890c39109760f2288ec0091aee002c3a2911f1b16) (q (ReplayFast.packedGroup 6 0x2cb4189824106062b1418f8bca826f098409b84150d7f42c433a8669062a2cb220ac261026e34fc69e838305c70dc45ca42898d8609c209bc27b04ea0a2469d8d3d04fa0a0469b8ce100860d9c03c838903a604dc48e428984f609d4858915522ba05c41b38d251a160e2409381d31239098613d86750cd21afc13a826121620da48ae831706ce08f48b0808322b2362c3168287211e09146b34137a1f2340409a8137198205446a3426184f609d469d82e30eba208c409834704c20a2420a474b8d1e152435c441599461a8a130c27b0d7e09d469d826119460b8c3ae88230e960d1c69b882d06d20d9c1878d3900a242dc39887c70dbe1e4c20a837f049a34d4660813901321d6c02b82e1005a0bfa20ac27b04ea43cc69d80831a7a0a04670804300fa106422b845b1a8610546a0482d8cea19a41b48367062e08f41228241211e18b404146bf8d7e34fc0ba86bf1a7e42c4693804f04f643d46c6826122ca35e485b87310f8e1c1417187650eee20b405280b31a1a049c0828109035e1a3c35c516584f643d46c690b10cea19a418a91611b3a0e0c1408b3f19da0dec8738d56a2c319c4352912784821be287ac2770def00840ba46bf8dee0d6413d86750cd20d6c87a90b1062a2cfc1c2817502e209d405981d31a461afc68442e3868e0b8c1ac86f706820b8487a90b10cea19a418a8ab522aa0c1287ac27b04ea34ea37bc35904c21bdc1b0835b0dfa19d4334912722c20934120824f19820c4c69c8d4b009a2cfc85b8b89070a1cc4190869d0f8e24346a38705028e053487a8d1aa2c31bf433a866907062cfc189823d048a30246a585e11821449e893838304462b5a893c6750cd20904189822315691bf613d86750ce219a43528d3704fa0a1c69e8ce106061bf459f8ab5070a0bf487c8d008dfb0c4c37cc2490b391bde1ac835b216219d43348315167e0e140ba8171171202cc0e98305121a0c8455a42e3868e0cf419f82e305c2098412f86f90dee458466091270dfa338414382811a6e093469e512784f645948608d3d050233848939136a2cb1a9c33a9165032e0c1489b91531339459633a866906d20d9c1c48247049a0c5c181814111ed449e33a90f906ce0c140e988f68dfb00e489346f784f634fc66690b11a4e458c676913722ca062c6868d57024642c469391370316355c0d091651a1a013c08286fd0e06203c3f486f70e5e45a485b80371af2090c6b45163850e0a046b4824d1b391be68b18d3f2162349c8b58d5702ea439c0598ced1a1a024409286f8a2d742c4693809902521be68b3804d00ae1b5c36c880f10221ca437c90b71af245a46768287050235a41208d9ca2d3459468680d102ee05c28b3c02b005a33b46869165816606340b9516384be45841b3875b809a0dac8b1837f1a6a026409c83250eb61d643e387e90dbe1cbc02b90b7005e34e41208d36a2c709ec69e828104fa338469b80430cea0e2487c80791a020c140e9813511ed4586353867522aa42c40b8915d06ce0c148b08065033a43040e98d0b1a4a049c47b5161a162455433a866922b20b6c1b48305062e08f458c862d1626457e30f800aa2b34564675515da16219d433482bf01060da41b38317047a0e2431690e7211e0914319515b8252049468190e719b945668738388a2af204c35148219046208483f51119a7617cc6a15035a06a3302864c46708123732167c0ab215100a61b4827521da0afc04186750cd20c5c1b3836b0712116c85890f3059e24dc01480950146191c22b845108ba43246c08cf71a8a37546e68dc3216e00e403e83910a4e1cc420c87c70f261032323c4511b250b3e15582ad1ae900a649b90b121e619c433482c90e8e2004391872d0c8e051488890b71a720b3c2ea82511ac607a402d90450052341c17e8206859f0b3c22e9156a22324dc6ba8d8f046a08c42d581e71b3209446b2464785921d1c400872d126e0afc12d9111046a42dc2d28cc91b1e18b432383e11b2544466be9111198d455e0d58d84a2230f842288d80a1db0afc041836706d60da411e830f0c5a18bc847864708b61174122824b2192455c169874710021b1438090ed05564562876c04f1b2e363c88881af21d94566027845d08b6115c03082cf21fe06bc0ba8dc519ae35c46e780a503d200bc1c88018a2af34b469483e1197d45560598174a2a7454c8aa8cdd02f233828aac17f02f634028a9cd031a6a05f46714d059a0a048c68f42cf8c5a18bc16751519ab6068469546c78d8e346c0cf8d1ca29f354c0cf81a11a7642c469150f5820a02ac0538d008c6743d43198ce8a29b36442298d8ea1c309e40f290e0a29707ac2d88236a293014485b82350b62363a8a3c8010e5945166918d091992450e0928104a25b026c04a8cbaa1eb0a2c1408d64a18b1c6c36dc8010db50b2e02882caa153013c04787e502194286051808ea07718741684dc790461d726dec5a90b62371a654c57503c51e2e04f809b19851cd60f5805121891b1e0d081a71a691afe093890c8c6709f4672454b970e187c5c040838106002414d42cb805a015a14dc6750cd20a0e18b83688107002414d808282bf35fc2d88dc08107057c858800b001243cc36382830596152c6bf8623010516be40886e2859b42a416640838012020c319800b08a635f42d38d870c3e16ba319c0a30896) (ReplayFast.packedGroup 6 0x36042d88dc2a417187430f913502c628126dcc00b1b7145268fc845323ca06ac02f804d1b3635d415d92050f231e4439682bb229148262258da2a40f372c1ed8dbe82db47e48f2920502da42cc8cd52058136024404e91d50896368c14c8cf682db47941ac911523f206ac02f804d011e1bac40786e10d6605b2900c02b00dd47fe67b83e119e105b602f8d9b04ea09e413d802503e6105c6b9841902da00bc0378cfca3e3026404d91f11ab547e68f285271ba247e46c882b70356017c02691ff011e026404d8d5b1b42430490052038492173a8ffd1e50a4e37448fc8d91056e06ac02686ef10021c0439691fb1b5e0da48fe8d7f23fe00228fcc52723f2026c0488da1053233ca900c6b31b5d47fe18790c1239e46ac6ad51fd809a42da8fdc6b31ba147e68f285271ba206ac02f804d216609e46bf81e5057642fa8f2c45123ca375422d83e11b8947de04d809119d547d613f87f8a3e70f846d851f1a18236828f7ccf3054a469e14091a6a3db09f401451eb855644328f3c05f23d6479c6cb51eb80be09d487082d51b4d47a62288dd4a3cf0acc2d651e58a4e479422b845b1b814796228852708ae478e1f08dcca3bf42cc8ef51e19bca12ec69951df9b1a47768cd8d96a3b7112c6ee51d99ba2475e3598dcea35336cc6d88527235147566cb8d930a4e112c6c851d39ac236e4851833704f605bc009826aa3a31bd404751bf866e17cc2938529236209bc138840f196e1abc1aa91bea39f34c42938d2aa39b37942938a7a8d8b200436251c7a18e471a8e5cdad1b66114c2938daea39345342938d96a38f363415b8db8a38b1acc6cb51c39aa605e468451c1824a041a8dfc1ef03da46f630587f8a37704dc8888d4ca37333cc67e8527236f17cc20950c7856a431a8dac3990b3546ce1aa87f8a3630ad419b8015002e05bc2058270a35f1acc6d351ad897642a2889c129015620048895105825244128d5c12922e546a62258daea34f0dd419b8a3ca34b442c1578d8ca347023c375880f0e860dec1685115a22a0aec15e8d78a22b362415c8db8897344546e744b7897212dc3fc51a184f20794119519f8d6636328cec5f3177142e685c8232a3371acc6cd5199825a1c123fdc8170ff6199a8cbc12d22e51ba603586e90e6146560f5833704f609aa8c8c04d2321464e19b83628db71b6c3a35191805e015a8c7cd9b052e35ca447c6a70cd219cc03080631aa636448a68453089612ec274857b1b26157444750d3809a434a885c2b5055636725d7c55d09762eba863c2bd1b351c1602687050f8e1cc41188013000a431a382c04d0dbe1c14885518d86b62c9a8c5cd53052e353a86cc08f21b2073a869d0d30dd51cf63e3873ca31319243165185a30a353214bc1f3052d461e2668118a30b0cdc6cd51838352017c8c147818ede1e0214cc29904e9460e1b181670eda1f1c3865181a282023a8bfc81122fb1bb4047517b9b160cdc6ce4297852e09da8bcd0c5039145de338866904c145d636d86e4a2e702ac0825171866e09aa8b7c4830a8614b28b6c06104d545ae0ba80b3033945a6352916584f20a9a8add0b122aa054a3afc8170ebd44160268099034207240828cffa20a1c6a39dc7e90e7504c60b886a702ea02cc0ce80652162456c67f81311a39457e1b38314a2b312bc2ab8d48a27719d43348312a24f1cf4374c7c70dd143b62a2905aa19f0a74163508fa18234f24f4c1d90afd232646488f715de032c4ce48c99192032406689e89193251406788c88d971f1c3654d4b8d46201440b88149a8f006c01c819d02e534061ac83848da71b4c3d6491da0ae158a416c8250f77205c3dd48079012201a409c6f3011d1e9e69f90b11a4d1d76227857e8eb7346c8aa8cfe8e8b1edc3e8882a882b205c3d342e381c60c1209bc1370512105417190b10e8a349c3ad8d570342013c6ce8175004209e46c682ab00c225723add0b102ea439c01082790cea19a435282a5062a28da3a2d0b10eb61d1433a866906291d6e33a8669062a1afe1b586bf16591d161c186fc8e6b18e45e442e3882a0a2409b873505c634e239acd3f216644ec525835b0706296a37ec6bf17290b8e1448415045e0e0c1448d3d082a34fc17184151a7e19d433483130d7d1b0e02890b704621d1469d441586ce0a2409b84151a7a1b0c69c82ad00a2020c1b5845708a2350c6a2806301461cd41648d3b0e8e09e440081e5219d1b0e85990ec882b19d433486a521620da48aa817502e20d9c0108317071209e487381d321da0a944708d25024e342a144c1370cea19a4144841521620da41b3831705aa0b6c11e8a9f0c5a457c54c4415826e0a241b481370512105416a82db04ea2a7c69d86c3049208f46a58a990bba2a82361cd39056622642d2861f0c5a42d220ac13706ce0a2614486750ce219a435284151a7e1bf416a86c30d7d1bf633a86710cd21a9451b86c3a24e0c4a35fc35b167d105685886750cd20c5420a82d5146d105633a8669062a2cfc33a8669062a28dc10f867506062ad418f8b888513292c16a8b9506ce1052130c5d108b6175209bc6750cd2098409b86bf051242c41b48367062e0b6c11e8bc9178618b48af428984f609d409b826110e621c469d91611a720acc0f582888d7f04dc13086bf04f6105413a8d3b0cea19a459686fd04820c4a20ac6750cd2)))) (q (q (ReplayFast.packedGroup 6 0x36ec6788299008a363c8ca807ca45b35d414c8ce6a45733b414c8d8ca4530084913c1470231470e33a866904170c4c08e416d8cea19a40b68313023d05b60d4805f00420294058827902de05a419b91c282c305b410581610132026c04e921f237e4304912c44f1ab9488e04787e5020d48861f38db4a43f113c6d8521d82ba067c3638d57061e0da290dc3e71bb11e4622790c11b610586105816d08b2117490d8dad0106082c0b68459243636b41b4845d1b72017c02690c11ab2067c09c816121660c3c6c7921d1a5105860b684592436082c6d690c11ab2067c22e8db908aa017c0268d7d057605843c8521b841605b422e844f07c236c4041820b02da113c1f08db106d211746dc805f009a43046ae819f0272486c859830f1b2634b490ec2b7221d486e1f0816d089e082c6d890c11aba067c22e8db908aa017c0268d81057616c40b090b903d6364a89acd070c3e2f22683d1351789082e0b6820b013a341c8f152138be62cb28f1c44f08b2370a683c16d08aa341a653cdcd1bba17cc65351bf889e368a899c44f1b0733dc14c8d929af7366c14c8cfc9a0f082c04e8091013605b4227845d19ca37346d18cf70532364c19b85f3194e026c04e8da307ce44ca0f6c7070e6e1e340f64ca7878619c433491bf1b01082e0b68455041509be1ba8b948417082c15a81a902da017c026808f0dda204438387370f1a09bc65381ed08b23702653c26f194205b2167c1a900be0b3a650c45908ba372a137c20b056a017c0d4804d011e1bb440887070e6e1e3468381ed02da113c8f141ed866e0ad40d4805f0a5246c42f9840f04e209bc20c860b002607a40f781ed04f61abc0b3817706aa01a43fc8ca1194e35ae02180809a0f05b41f08ce5889e11746ee420b82da115410549f1a2ea01ba105c16d041642cc90a8407a166484a105c9f102da485c203816d0352017c105471f88b235f2105c2bd009a023c13a827904f607940f984590dd6203c38f8d6b005e082a203c2bd00be06a4026808f0dde200439683c3080e35fc0af8234880f017c026808f0722101c537c6ed10221b04375880f0e3e1b5c02f804d04ea09e413d801d004207940f98d63005e006402b82070152048417883e507b6341c6c18a6f1af5101e02685b104f2079485c416180be0134047816d052e0a6413a827904f607940b084591b821bb440886c10dd6203c370805f009a35ac678802f080d058602f804d011e1bb440886c10dd6203c3708ce5005e48646bf8ce70722058290cc04d0e51339637688110d821bac40786e100be01346b68ce5072200ac0b0c16100d5485e909921588b2363a909c3e1089e364a4f8c16d08ba27c41f0844f1bb9484637788010e5a366c8598d8906b24454026918f03ce08c2907c2af057235da906c04d1afa46846c752059bca0adc02f804d011e1bbc4008701240a3614004836921820c3c904cd5f235634c2902c2b700be01348fcc1eb0e5316c485c416d82da1ca48f2c4531b8a0f842258dd48e5347940b68de500be19c43348dcf0e52026404d8091013a357c6d38cfb1baa43046d982991b2e17cc19b91f9089a371412485cf1bc6169c5e151f98136369c0488cfb0532365c04e8dd5011237946c281eb04e21ce4400872d23f2187c2d48bc92403193c6f151f98112013436451db9b0a379433886691b8a46fe2ec87a18b622f0a394d1e502da37946e7805f02ba01343d08db30e52365c15b91bf1b0a00241b490c1061e357c09c90ff221e473a8dfd1e502da37943948d97056e020c02f804d2182357c0cf85ac8e53017c02690b304ea361413c836704f60aec0f2836b04621cc439487c7101e1bcc3a1808f0592067c6d390c11abd1e868f2816d1bca017c02681a9057a023c37688110e0e1cdc3c687a12166365c2f98337237e09c400981668f4347940b68de500be06a402682bd011e1bb440887371b0a1e846cb85f3066e07ac13847a182da36148f28de500be06a402682bd011e1e846d391a90c723754026827903ca113485c85b11b8946a615e808f0dde200439682cd176309ec13b81e504611e8637688110d821bac40786e102da017c026829904ea09e467d827b03ca00ac203d20100d6101c0b0c161003105b68f291f917621e840b68099013a46a48a4800882db47948fc8bb10f4205b400491cb07c246a20b6d1e500be06ac0b691f917621e846dc82b7009a023c37788010e021bac40787170896476c6d8836922920c3c8ffc13922e634b2899c2491bb12ec68fc8bb12266026404d809d235248248a4c44b21823572899c16d23ca2ec46dc82b723f2114c0d5805f009a023c3778801229247fc39683e1089644ca8ffc0831b5945268f2805f035605b45d88db9056e013404786ef10021cb4375880f0e2e47e4229844b2292476e229854507c236b41b390c106d635648e4c139039d45266e19133856e01348a58d80976347948fc87a18d66114c6e583e123b505b68fc845323ca06ac02f86690ce605b46dc87a1216647246c6836906ce0024902830f06d6430469184e91aa602ac25d91052152058c3128bb08f4345248f2816d1b7247e490282750f42445415882bb06ce0b546bb47a184f2009420b8419089609d413d866908a619c42ec81ab00be0134352808f0dd6203c37087a1240247fc14c80770caa1514905913308de) (q (ReplayFast.packedGroup 6 0x18745dd438b990a188c640423384660e2c20381a9243a43043c88a86880f0e2c11990b3080e46cc8608369061e017c02686ad18ba0adc04786ef10021c048db844d234146de02691ff1ab946ce203838b046642cc0b091aba3c6189462e8cb521371acc6df4cb59b6211346d64c5d8c4a426a356cd93089a363a312c45108b6370a203c40704660da418790c1071642cc0b0805f009a32d400591ab0c4a1ab422784551b26373415b8c5c8c4b0f0c33486730a8213a431251ab880e08cc1b4830f071642cc0b0805f009a34b4691844b056e34ac62ec08f175a4654376462580be02ac25d8c5d0c4a42a265ac3c300be1a9c334867308ba114465c857b09d2364c6968393015612ec62e82672151101e1c582332166017c0268cb51972471c04786ed10221e341c58cb9046642cc0b0805f080e1074227845519ca2eb46e64cb988ba47a265ac38b046642cc0b0805f009a32d48e3808f0dda20443c68cb91b1a46766d88db908962eb46d74cb980be013404786ed10221cdc383838b02c2484419b8bb902de05ac35986b1002602bc0568cb91bba112c13591fb06aa18142fa87f8a2270cd419790db8be217b43fc4cb580be115c2288dcd1b6232d486d8d929b7f37146cb8de508a60cdc8ce8dce883b058402f8de51b2e47945d68dce871708cc859805f009a0e2c1ac90c106ce0da490e836b061e0f846df800b083a485415b808f0dde2004380911308b2468669491ab1ab1444e0269208883b017c0269113056e023c37586ef101e200438b8701232e1072889c04d2392354c69191130e3536fe026845d08b637146948d59025a15748b98cff99fe073a5d6c391236d1ab69028d96883b468468e441198f2152462e4393976a15245d6438b87c20e2c0d48a8708b236b21c5c3e1046642cc8d991c702c2017c026808f0dda20443c68dbf195e36346d68db908a611646d78db30be60e2c5dc841107260e5419c83310d5a10743fc4dbf846642cc8d991c700be013404783e108c205843528dbf0d66485419b8bb90be618743118bbb176e19442e18dc508aa370290ad2151b2d101e85984071b2d48463599210a36708cc859816100be013422e845708b62a1c1f08dad1962363c6e28dc121b70cdc15a8bb9011e17bc2fa86b10dda2044383873702d605bc00980af015a46cc1354a87835206ac6d942338466430486d8a87033e48949144a87a1b608cc543800b00be48ec9208d81089a35f291ec04d247d48ee86d8233150e002c1b3923b1b02112c6bf8391247a0adc91c8d74a4772a1c119923b0015436e11990c107c2436c0cf922908b2356286dc3e108c208cc543800b06ce0dac860816100be013435392431afa354422c81390af636142ae8c79039e189486d524380be490602682bb011e1bac377880f10021b5c396918b247f04e402b80050461462e860804d046242dc0f3918aa47b08cc8608d5102722a1c005816100be013404790df0dda05ec4088ce70f1a0a648db8d74a477017c02682bb0b621d22543c23306ce430402f804d08ba114422d9229150e36046e18dbb0e920acc6c9923985aa09d2543c2332182117422886a70af6116c1b3816107c237146ac855d176a31e416a8275150e09946c752298356067c6af5221856642da8e4cd53234315748e4464fa43e36ca119c233234236c46bc81610ce219a422684511b5a17646dc85b118fe1874640864f244146868d0823302c219c4334844f08b2117422a8ce523c636046e685d90b6231fc5db85f306b6187490b8bf919020b6413a51a1846648a488a91a12462113491bcdd50d6637728d0c6710cd20f0c2ec92350352017c026808f0dde20043968161246e16c45db83370d6646846cb52378352017c026808f0dda204439b870702c2379465c8ddd2422112c8fd833703d62ee40b5816f04d648be2f785f50d6202bc05691b2a45306a4119816100be013433a866908ae114422d8dcd1baa36046e183910572023c37686ef10222004383877b1b7644841e48d2d07ca12bc6e9816d0417051c1054dbb8b4a16ac31686491bb108ce6dd823308b2475e1f08daca37b1de48cac8110f1936ee119845908ba44546dd83e11af936ee02f81a9009a023c37688110f1a1cdc375880f0dc2115422c816107c232846e08dbb082210342f98007232908ce1f0816100be01341198db3195e36b40d5845308b636bc88a8db9011e1bac376880f10221b8438387370f1a0e2c0038015002e0e4c1ca816f02d20d248eb8d8d067217cc13684110d5a46f28ebc29904ea33b413d841f00dd0e2e8db840d1b1a107c14c8cec84670f840b0805f009a06a49179115011e1bb4408878d2462114c6df8233071646dc8eb438b8d66373c6cb840d0532107c67d423387c201340b0922f00be06a488a808f1b7e48c437688110e0e48d41fb86ef10021cb41c58015002e05bc19b9229095e0f4c2d28232a4530b3c3598d311b2e377c13c84d1245205b26dfc6ed10221cdc38381a900be29ec90891b11b7d48d66c286b31b1136fe37688110f1a1c1c0d4816100be29ec908840d066e106420d841f02d636fc67e81772467011403d52319b8a1acc6e5522f8352017c22b845b1b8235f415c808f0dd61bb440788110dc21c1c39b878d1b76103400391b1232b363c14c827519e209ec0374dbb8572017c20c841b083e) (ReplayFast.packedGroup 6 0x3442899c04d1a66450c68c5103809a01543128063011e1f948a250d7813a02b409b804d1a82353422991111a860a5c14c827500c634dc670827b011e00bc20f914100dd426e0d68d331a5640ee2f98d229bb335848738cfc9ba7366c2d88d749b7702b46a68d838d6635226b7c4bb2381358e33a8669062a08fa673c2b91ae9191e22886471b62116c8eb464788a2191c3c8c0ad0132024404e8d5d19ee439c6a24647815a11740b0845b0c8e0ad40308451009a023c37586ef101e200436b87010f220f846a28cb9216205d469680a501662eb625d91c11a251e46056804d1a8242c40ba8d290166343c3c7c02d024a015a323c4510c8e42cc6c9845b07c21b2238fc0ad1a7e446c6c646478f1e02b422b845d08b6191c364862502c20ae438f478f812202746c1471f80c602b4026808f0dde20043bd83e11a8a32e46dd90b1224234b2364c0ad1a82446c6c74647815a34e488d8d748c4b02b46a1911b1b2105860d681b11a6242c46a440ad815a026c04e862502c2368c228808282c31894056809d01220264043808902c2017c02690c122920da46ae8d5b19c60a646a9844d08a235640058bad0f1e2004380872d2316354418791971a391896056809d013618943c891610d920584056809b0122027431286470e3e36e42258daf0be61134658cd791b7219c433485d91b5a29be2d88c7e8e3f0584364841d866e1072364c0ad013602743128791015a024404e8625226648ac8ef80ad012248b404e91330c4a35ec0b080ad0136024404e86250c8e19c4334844d0bb248c42d88c7f0c3a1acc1f392010715191e6d18db11bba360c19b86b3177237542f984551b99189622880ad013a024404d809902c219d46d18db11aba360c19b841d048209246b783031bb22afc5de82fd06421a746898917029a374a20ec6750cd20c4c593440786ea2e3a163d13b070608ce8c68b38815b08cc1638083058e1b240568369080e0aac20e845100be36041878d2d0c4a32e405581a7235910763648407055602b402f804d216e1cc43e386f3011e06ac65c4407858e1b24056845106ce0dac0268d93216609d413c8d8104f6079415690d6858f02b40b082c7216646ac38f8647015a339c02f804d0d9208cc16390b3234a023c37688110f1a05848ce871f0c8e02b4673805f009a1b2411982c72166469404786ed10221e3439b870702c20cdc0b7816b002a004c054817704d609ec140827d080e017c227844b083a46e435980791a32011c6b9440797721a9432a84071bb91c7e32380ad19ce017c02686c904660b1c85991a5011e1bac407874302c2366c6c691a507060dc481d8bfa8c8f02b4673805f009a1b2411982c72166469404786ed10221cdc38386470e3e11446d8471f815a058402f833702de05ac00980a902ee09ac13d828104fa11446898cf71ade011c03c4647a166191a163ca6f058e0584056825f23550b1e53780ad196a29bc1638cb11b121c7c8d84cb1815a339c1639115196229bc16381611b36485c84d4a6f815a339c02f804d058e445404786ef10021cb437688110e6e1c1c36483c314de358c19b8d79229636e26b1c6690ce217640b0805f177205bc0b58bb7002602a40bb862304d63464903827b0502012403c8cfc859b09dc13d82cc94df058411980ad058e358c673805f009a445404791031aea112c53783911afd440e0b08233015a0b1c6b18ce700be013488a808f0dda20443c6844f220632c66588278a207366c8cf841c9ac719a433883c30bb21a946c086551bba16c48db8c80858f02b41638ce78352487c54342c7a20608cc88586c902c2017c026808f0dda20443838737234235e419b816f02d6004c0bb826b04f60a0413e8ce7058e358a8d0c6ef10021cb48fe510388a202b46c08d931b620ae413c81a9196307948d746c9846632c43648082996308cc36480ad0f23368c22791a08d9308cc05684511b4502be19b8b26815b08cc0568083015e118411986a5015a19541f081610d9242cc8e38791035232c23c8cdb91b5a363431c84530f2132c602f804d011e1bb4408878d0e6e1c1c859846104661a94056865507c205840ae910308b232c2881cdcb1b1e18e419b8bba8d9302bc23082330d4a02b432a83e102c21b2422c8a8702c20f84056846104661a9432a80af0d92114c88a805f009a440c6dc8daf0c72321416685f304f6478e13a8d8ca20705841f080ad08c208cc35286550d921164881827903ca46bc91a51b18d6636128d7c05f009a42fa881c05f009a023c37688110f1a1cdc383846104661a94056865507c205840ae8cb19b7e1acc53d8d9b230a46c45dd846508191b2633886691b9617648d940af846602b41f08d9d1b3e36ac1198459235d02b61f0823300be05740568369239202bc859830f08ba116c87f8d2923d6363a057c2332392017c026845d08b635f46e282ad0356438404791031b1d02b61f0823302c2017c02691e30d9242cc8d2845d08ae116c5438cb11b8237146d68d8f011e0cdc3768bb9102217bc2fa86b10e0e1cdc0b78013015e02b48fa826a8d930f848f1805f009a117422d8a871afa36b415c808f0dde200439686c90b4a18b431782cd04f609d485b8d8e8d9335f402686c92419478e11991c988b6367a8dbc61d18fd46ce31c838aa34336748d78daa8f2336bc2f98c84880f))) (q (ReplayFast.packedGroup 6 0x26404e82692292344a085c10b011504c609284570105042e2298125015a19d4334836908960c5c8588646811704940568137011642cc1b3836906d60c3c085879123e209a40b881751a2605dc05290c108a244442f9800a821704940458369061e0d9c859810b059a04c4004838921ce1b3c2288267005345740144267a3920f846d14131859a05d4052817102ee04948aa836706d602b409b80550d4e4304098915b2222067415b826704c6002c48b88d308a2117403b82d90af6245448f90c912310b3609280ad026e1ab469d82ab04ce34f486084511a8a34d468d86a70cd219cc22e845b1a9213a42bd8baf1a81042e045804d021605d405282cd011e01840318624859b013437586ef101e200436b8701225204941b4830f015a0134871875a859705d4052817102ee04948aa8369061e0d9c1b590b3009a4304098911100c2437c0478d03005a434a085c12501160da418790b3015a1ab48798d1b025a042c8868d3c821704941b3836b015a013486084511a6a351404786eb0dde203c40087170e02073c08585590aba4562045c1250cea19a40458269050742c414142698136026409280ad211e34d2045c1250cea19a41348369011642c418b408b824a022c0568d431a720ab415982bb1a7a34ec6a690c1052e0a6413a84511a6a34dc670827b1a8a04e40179191083e27c2134c269053742c414d812484d309a40568d3d1a7202b46a18063009a023c87086ef212234ea134c125015a013433a866921820da418b90b11a8634e469a8063011e1bac377880f10021b5c396923c824b02b40268269059a34fc3d390b102ea344c01080a5016604946d784531b5a115c22584550e3e09e48e38db300c206bc5d6808e824b02b416687a71a7e05d40598d0d024a09a46899167026e018c1658d792166363486b85f31b721b640d786e388ba36ca36cc04d215d0b2e03180ad059a1e9c69f817501663434092817102ee09a4689916705961b6440886e30f1e06bc0d08db31aae487c8738ced083e01b23c7c269059a367405687a71a7e05d40598d0d024a344c16586d7101e1bac1568063009a023a166c269015a0b3462e90b321ae115c68784050f1e29ec22a84b88f1f0134688878f02ea344c05280b3089611545d6808f00c201746918d9719d2439c4474bad809a1bbc400870107c234b45d68dd49a2342c43c74c5d859a02b462e8d0f88aa058262ec269241e0b342298405015a31748808d411afa026c85881750166343a62ec2cd08ae0f842258455246d1e3e22a8dba859b02b409b8c5d059a42cc35690b12136317416690b30d5a05d405982691a2642c4863804d0f1e34ac6888d91005a049403090ae8f1f317416690b30d5a05d405982691a2642c4863804d00c6023c0568137216640ec02686eb101e1b5c6b785f30f1e34226b7c6eb101e1b5c026878f1a310b366b78c5d04d202b488a82cd216237640d6816108b234a26eccc5d222a09a46b79109059b02b46a686ad1a7a350c6a08d3900c60b3422c8160859b026c0568137009a023c37788010e5a1d24118861b03ca0b326b7cc5d04d202b409b8dd921661ab48588d132136431c67286ad02ea02cc05290b1015a04dc026913300c6023c37788010e0240ec6b785f323c2470468c4d6f809a34246b78d96a07740ec6995133809a36446958d111b9e018409284bb2445442e6d08d8b0be636aa6ecc0ad1bb20584672c3e119c937661348c5d222a3764884c1750166029401090b11a2609e48994dd9878619a433885d9015a1a946a68d431a7216c46ec8161089e19541b08d069bb316c403180ad1a7a026c02687489a1f34a46ec8d0ea20714943fc4dd9824a1c126b1c56b09c9344e04c809b221247da62ec269015a0134228845d08b61e440b08c5d216205d401080b304f2435c6898dc11a52343c031802d024a42ba689cc5d02ea008485884511a26358c2e08dd8a1af442c8d28d8a9bb30f8490d4d1384d231740ba802104f202cc05290b1015a11740b084510f220134907910300c2023c375880f0dae0f843c88d811a5a344c09282ca98bb02b4364c45108b6191e6a283e11a8109a605681370c8e09a46dc86c90be636bc2298dad089647ca364c2690e3d1ab605691ba84d302b409b86c91bb242cc86b8c5d0d5a17cc8a082691b81435e32390b321ae42c40ba80211ac619c433483c32405444669191051aa5435e05681371a8a353422591109bb302b43648ce502c2191c09b91151bb2317486b90b102ea008405280b304f21ab42f9913b2283114c2258dc2a27744cc3c8844d1b81435e6a2844d1a8133960568137089e339422a8d451b9a05d42f9802104f2364a6ecc6470d92376422592369bb302b40b08647222a04dc86b90b102ea008405280b304f244cc04c809123ba37642f98d5b21ce33ca86bc0ad026e353469c8d432222018c14c827919c2079404892188d93191c05686710cd20f843648161227642cc86390d7216205d40108d632282114c9015141a16602b4230813708be170c8ee91410be612e635984b8a2830fe46f3513b815a0f8436481610c8e445489d46c9815a04dc650845908aa1b242f98dc0a277027402690d7216205d401080a5016609e4899840508a645346948d0f00c204944ad5133815a04dc026910300c2023c37788010e0244cc2f98d2b2286) (q (ReplayFast.packedGroup 6 0x19d433486730626045c08f814909bd0a6e0048cc719a6331465d82b90066107c04b918100dd00a63388669005202348dd81a9150e36bc6bc8d8d1b7211642f985d91b5a32c42d88165178502360468d3f08ba0582046c45d150d00a633a866900520c6c04691bb05360cb41998daf1b7217cc1e18b7308b2472a199c3331ba21acc22c8dce866719d4334831b07860cdc5938b2d0a4e17cc6508de4865b0a6c04686750cd200a418d86710bb20cb46d78d791b5a36e42d885f317010cb6334808d0ce2176414d91bb0cea00a418d8337065a37440af8b2a865b0a6c04691bb0cea19a4014831b066e0cb433486710bb22cb459585f31b12372c2d582531bcd0cb6004921319b50a6e04691bb0cea19a4014831b1b1a36446cd829b08b24712165c2530ba10a6e6cd8cab0ce219a46c785d91ba62cac5b88b81015f0cd419785290d5e436a046c6750cd200a418d808d1a7e350c69d845b1a3604dc2fa85ef194619a4339845d1a8213a46a484bb164a2d8c358832d0666440a046c0290536116c33a8669063602b4879867308ba13a405782cb1b5e36b46d9808d1a4d0b2e339866908ba13a4228833705962c9c8e783931b82373c25d8b24872719cc33484e90d4e1a948e785271b8a2cb45928409096a2c846ef844500720542165c9370d4e15ec59391cf072602ac6e08dcf059646b21c9c527239e357c65c80ab01422ca404786ed0dde204440087070e02059c0de8104815f19d4334831b0012333481a80ae853719d4334831b1b22116c69186690ce611746c784e91b2e023625d852716c500a6014808d2375082e6d98d570d4e15ec6d881318aba31e2092cde50d4e15ec1c98ddc811b00a409886a7011a0a6c105812508b21134268857720490496046820b028a02b433a86710cd21764092844f0aaa40f40f1817706d60c4c12982db022e029420e8daf1afe374419b8dbd1655107633486710bb210746bc8db11b7236d46de85f30c6a325a20ec33723050a6e0988029011a02b4879829b08b2113c49b841d1afe370416591f91ba1107633480290ce243cc098808d053611642ec844f0a8202b420e8d791b5a36e42d885f319622f0c0b191311409107649b83370c4a10745dc85f31ac2028404786ed10221c1c39b91d302d51896653911c883b0cdc33486710bb224dc20e85f303da2f0c40886ed011e02846a885b11ab1107633a86691b1235840f580a1011e1bb440887070e6e09ac13d90a302ce02940548d1902820c4c08b429b824a0f0c226829b0d4e15ec056841d1b6636146f28d5f1baa36fc02880a122fe07b220ec52723560e4c6ab8db90aba17cc63c4393866e1acc5da855d1ac1049622f846104a6049414dd1d91b5d04960928db31bca0cdc2f991da824b19a433885d90a4e46ac0928cb10be636e2092c3370d662edc6c485ab1bcd023600486710cd2331c6668cd119b60cdc2f98bb9206a11642ec87a1199d00a601480090ce219a422d808d198205b4129829a811b116c22e8029026202b400486750cd204940468db319ae0cdc0a2816d06d60c4c08b80a5016223f48c18d17060a03245524125926e00246688daf1afe05b409282cda1221da20b6d131208504961b59192811b116c49b8029026202b48798527011a204437687c3011e049410584af02da154a14dc2db0baa18b2105c14523850496293845d08a2002435386750cd23334669833708d62ed42a98577095e082a046c52708b6117422886a70f1a02340a281251b6236b41c8840d0832107c676803900fa054416a857703c50496293841c811b1cdc38385270012331c6668c9f03d60cdc138808d02de48bc0b5402988a202b40148d45024a34d2014c451026202b422e845b005209a4165829b1abe028465c42cb9b9a02846ad429b866e099c353857b0cd219cc2938bb50726137c0a48917038611ac6ae42699b6202846ab42678012330c0508cd282db156481241318262366c0048cc9233e365c90a844f1b260f7c1298d988263364469d8d8d0012332433a86710cd2117422d8d970a4e094c18985d504660b6c3164125814200a2056c0ad056a0acc6bc40ad99ce3632014c45b126e117422890f3011e00a41c2845b126e023c37788010e5a02b4085c6c31a7102b622d8937011e1bbc400872d08ba19d43348313216e35e46bf8d850a4e08ca046c26b002607ac0b78d7f0a4e3612045d1770c5900a637887e90f8a1bb440887071b1a364469d8d931b2e354c293855d0aa612bc0b64009824a022c046836706d20dac187800900524304363845504cd00a60988009824a02341b390b3021602b41c490e70d9e00a40468125015a00241b4845d061e022c69281af1b4d02b60858125011a0da4187836706d642cc86080ad04ce1174005410b824a02341b4830f2166022c87f845d0d590236085813105360232056c08b015a04dc8a785f322a1099e0ba80a502e205dc858808b04ce44140d78d5e84cf34740d28d30811b042c0458087011a0494056804d1a7234f4133827504f209ec1b381e521dd099e05686c90d59042e0458125015a19d433490c106d20c5c8588d35034a352422c8ce51a81022e092808b0216099c22b800884cf0494045826702160da4187836706d642cc860826902e205d41658177014a115c88882b7001509a6045844b08a602b43234267824a) (ReplayFast.packedGroup 6 0x302434791128c9f0ccc6f244078666357a137d20f0352017c6bb8dab066609bc6d3432f80a208da137c0511aaa113c22c82791b46367c0f280a10e510216352808504e90496014838702be483c0d4805f0ce219a4352864f024a05ac22784590caa24dc2ec832f066e09bc85086ed10221c1c39b8407002607ac0b781ed1b11101e135827104fa17cc6b98d6106ea09445cb863b1bcd0cbe6cd8d531b260dd414dc63921f509be6538dc282d7002466d8cc9198617cc19b826e824b00a40af83870536101c197832d241e05ac0928d848c9f483c8858d771b1645ec6d5887117721acc0f68da710221cac22c914b1b3d057e014920f0352017c0af827504f61ab4228845b1b42373449b864e8d5b00a40af827504f6483c0d4805f08ba116c49b84b5058e149c65c864f81460dc48554407880e0a6214dc029070e35d4203829a82bf00a433a866902be36846c8833706260e0c323c371163d18962ef905c859f2e3c0048cd10d4e373c2a68545171a2e4416785788a9736446d086a523dd057e228815e89731bc4047440780a200a490781a900be101c25a82c70a4e357c1ba809f011e1bc43f4876b232512d61998da6880f11848ea82c6865f1a9c35282a503320cbc19b8407096a149c6af91a719f512d65c78a4506ea0a0467144079aaa33ac6d3817b0a4e26fa197cd8b19d2354c6cb817b06ea149c4e7432d801233246658cc3206a0cdc203415f8052057c22e8299866636120afc0290532057c22e8051241e06a4196832f066e07ac1998dd500be369c051808f0dda2044383873704d609ec89b90f902ee345c1c9c0a902cd0cbe1998d96865b1a9c35282a5088a0cb419b8393065e368c6ea82810a4e29121c9ccfb0667149c163432f883e28fc5cf82810a4e369a196c6750cd233a46cb8d930a4e107c1898b4882bf00a414c920f070e057c22e816a859f145c02d416b80a206a402f829b066e07ac16586ed10221c1c39b826b04f644dc544817702d6059c05591ce85970b2c6d18d5d013e023a165c08f014602846aa429b8d4e15ec6c58d531b2e364c1ba85270aba2fda0afc029070e1a9c35284450332117435282a50d4e15ec14d833702be149c4df8b9f176a2e3c52280690382338a14dc6a70af6362c6748d531b2e364c20f83750aba2f5214cd20f0352017c0048cc719a63324665805101460cdc0f5808f0dda1bc440887e90e0e1cdc3b5826b04f60a0413e8cbb198a010c14c90f9197a01e4054817702cd0a660d4800919860dd48c9429784a6093433886a50b39049629386b30249057e67d8d5f1baa05ec20f89ba811b1a9c2bd8009206a335c6698cc30aba2ed2037cb2d164e10245904029811a01bc69f8d4d005211646c14029805201bc0468d4d1a72350c69f82990d4e19d433886690d4a17646a085b102be0c6c35684450d66448a0afc669011a19c42ec806f1a9a350c69f802905321a9c33a86a50c4a113c18984450d5d01be04680090d4a01bc6668db902be0f0c22c844d04a60b2c8e58cb50ca236d431a838a82bf00a412f806f24560a5c6b480331af201440468db91b5e017c88a827903ca36b41c885b102be349c05581a700321b0440886ed0ef2023c89080970c9d057e6bc808d1b7236b42d886690ce217640048ccd0052097c9158daf04f2008414c86a70cea1a941968313089e045c2228db10282051420f819b22a6277a037c05f011a00a413a827b05320a5c12f86750cd206a403783c308b211340af829b06360b2c12982cf09723742167c6a50ca21a9c22282cf0d5a188c2a542cb8ce219a416542cf9bba35ec8e6839282bf00240af8cd0853700a413c802105321a9c33a86690c8d057e0048cc700a20a6a037c1a900be023488a802905321a9c33a86710cd21a942ec8333063612d42a0844f088a01bc6598d2b1ba2057c6e68cf316e22e045958b4d012e0cbc1678483204d01be35286a70532111413a827b04f219a433885d9126e079412f806f0d5f0a6412f86ad0d8a48b43578d808d5b1ab45b846c58b62370c67886af883e188c5a746ad970210245a6406f80be34cc6ee8d7b231e372c055806e896b02348ec8029052e0a6413a827b011a017c0d484b50cd2094c1998675063619a433885d90d5a36246be8d851b0e149c2d38b708d5b19cc33484e90d5a2dc45b18dbd23c2372a356c5270a52379465b8dbd17022cac2f885ed066b0cd419786af0ff112d649b800919a20a6c22784b4866719a449b802904f2008413a827b05320a5c35386750c4a113c19986478626045c0a0814503360e148a989a306b62692312c08d005209e419684b58012336c20ec6b319ad023601482790532002435386750cd21a943398451088a117422d808d1a9235046a18cc11a8a3384196841f0636346c27484bb168d0236014845b08ba1a94353829908a2111413c825f001219a4339808d199a36bc6d8922b1b6636b4196841f0a4e349c27484bb1835023602f808d08a200a413a827b04f20a6414b893708ba0ccc196841d1afe34ac6e08dcd19e6373c15c80ab0976025c854441d88ba19a433a831b126e017c14c845104f2079413a827b052e107405584b50a4e0b5411944b59baa37146b88cfb00df0e44019841f012e01bc00c86c50dc9107635286a7088a473c6968cdf0727107c5a4433380120a6c668432d8042))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae204806f80de2cca0b2c04f00a23482057c15d026e00246638cd119860ae40d1808d19b617cc88d8cc8811b018c028800908a2099c04786ef10021cb4046823703ca07ac13c8cc8811b00242d2862d0c92116c66c85ab199d00a600486750d4a00a4859808d026e328c69f8d43198234ec8dd85ef0bea02bc69e824308ba0e0c69b82a3060635241b8827d021628543588525147a0b841a287f8815f02340148009048e3302046c0292166002433a86a5011a33346d78d8d015e367412183831ad20a8c181827d0216149c6d9845d0415042e50e8a8f063e2952057c009021502360468029216619d433486a5015e059419b81ed0496090c1c182a306060a6c135844f0cb2117416382cf062a191a167c14506e22e6455d832112250b1e6d4910b1b5646fc31a8bc8853736841638d6c84d719d41818337053609ac6b882c786e209f451e429b9b4e09ae29382ce83db059419b80af005242cc0048ccb04d60e0c0f68371171d07b600481ec84d700246658cd10d4a336c14d844f0caa0cca0b2c029216602bc86b81a9011a43cc00486750d4a33246c5824b04860e0c1518d6506060dc40b2803921f2342417e8adb02a236520b2cce90c66025442390aa815f00a40578165048e0cdc00486710cd21a946688cdb053617cc2278459049219442e79134815f00a400480af005202340b28247066e002433a826b04820c0c16381ed059f2e3c5de831f157d0b1e33a82410606002466282d521f2117465e903505fa2afa137c5c1231109ae004845119a61a9c3528cbb088a107c5cf81ed88ba40d20b2c029001242cc1238cc8811b00a485990f3011a05946d78d8d03da082e6dc85f31b7242cc6c68d9d00123334352824b0486194c6da8d69054618dc13e8a9e83db11446ab819f1b3a027c85990d708b636b4029808f0de21fa43e28d8d195e1a9c6d8845d0af636cc293855d04162ed42a985ef0bea0cc419c84b682cb02341c3802921660024352816519a236846ad8d910a960dd419b8039172a0b3c22e8dd10c3a188c5cb8b930bd2194a0b6c243054505ae08780c282cb00a4046838702ca19c4352824b048616720b2d0b30012332c196845d02d502360148009021600a400480af02ca023401490b321e6091c0d490b3238e002466d8cc90be60cdc5dc887103da2044376808f089e099a0b2c45d0119057e0af8d5d012e338a0afc0a1012633da092c00919a6333c1ef8cd8811b00a4004808d0217091c666408d8052023400480af848e3342046c029216602341c280af1abe365c19b8373024902be8cd83370d6604941b98d60811b00a48598451048e00246648337011900a633a86690d4a00a40578d3f1a7a042c227845d1a9a195418983830669042e0af80af1a86018c0148d490012330469e8d3f0cea19a4339810b07060c4c16383710a9a151459b8b3b0aea05b4271410b9a7e058469c8051241e34f46a290a10dde2004396810a82bf00a40578d3d1a6a027c69f81a31a7201446a18063241e023c37788010e5a1b0a057c02900121a9402f80af199a36bc6bc8d9d00a20ab40af839304de113c90f865502ca4284377838310021c041358121028a45cc69341659b7235e4338866908b217646d691b30b620594683426f8726002466686750cd236cc293826f062609448228d690606343417e8aae872711746ce8d791b66149c1c18451150e002466682ad00a2017c6d890a10dda1bbc40888010e0e1c040b68d27015605a408281770242076a14cc03f00b5057e0578d790052367415680511b5e017c6ab819f013e057c6dc808f0dd6203c3a1829906f60b4431c921e8533355c0cf805f1b3a027c6bc8051055a023c375880f0e8636e41c38daf001233346d9852704de09446b481e706f642e4168861b17f509be6dc8d9d0ce219a435286530ba236d431b838a82bf36746ab809f033e0e1c6bc82ad00a20dec371805f0a4e42ac5c78bfb04f609948f140af80be00a400481a9241e02bc14c844f02be33446bf8da11b9a0144051808f0dde2004380838304d604840a291731a5509ae0ed912f00b5057e0af80290d4a02bc14c844f0caa19d4334838304d609bc189833586e22d0430e86fc84df0e0c352844f0caa19d43348cad06260cd435f835b04dd01be1ad806e84d7483c0d4805f1b5636246ee80510146023c37686ef1022200438387370e5a09ac1b88bb1215509ae0048cdb0352017c6cd918503d609ac13d828119fa44dc87c817707263462199c0091992334c19b85f30e690a660af91d90532057c01486750cd2193c25a8333196e0c4c1b883348537002420e429980520e0a137c61d165d04965c78b950a4e17cc6f240af8052057c90781a900be02bc6bf8da11ab60dd404f84071b42356c1ba800919a237441c386a51b22152c19b8039172a0b3c30e844f0caa2e5a057c029070e057c092826f05320a6c1b88459015d0cd611986fd0a5217c42f68335163d02be6b08ca51aa219c433485d91ab216c45fc8b93015e302214dd20f06ea1ab46c486710cd21a9422784590caa36042ec829a8d5b027c1ba81a900be101e028827504f642aa14cc02902be101c14c864f058e06a402f809f00a2483c04786ef10021dec1c3833306ea1ab422680510352017c6ea863923511ab62948cb700a219c433485d91b8a0e442d883c91726) (ReplayFast.packedGroup 6 0xc6e35e801882bf0264026815e859f0cdc0d482b506c50b360289220815702ac02790ea80df101403742cb807e0542152c00919b50a6e0048cd6852f002466a42898012334a141c00919a109c60048cca84df002466442698012331a133c009198908de0048cbc8467002465d420b801233020f6c009199907ae0048cd882db00e402d41658c261aaa0afd17900ad04c609f90d0824b1fd43a040af80c206a419b816704e21cec38540ad8f8e1db2047c09b2331022e15c805103520b348c940858e5a20043b4406f805219d4334828300520da40148367247201bc014866906ce43043538671011e066404281370116116422e85d900160b6c057913502c6482c505408b826e0d9c338866905b60934129808b0ba2002c0568527015f0e2c30f8c7e815b36146cb8cfb1ae2378c15982870b522262047c6690cea0c5c54490e900510216014866921821a9c33886a50332021422c845d0bb2002c8dd85f31aea354c6748d8f02f616c44fc844f081211144ef40858d4e00a486083670d4a021469a8d491a7646ec6708451088a35142bd855d083e2e8413282d514c9021601490c12452018c0428d511abe354c67180510566149c2f990b508a2116c0af8d5d1ab2023c20f83910dea1034046c76f0f290216014806f0cd20d9c338808505b6094c04585d1001618741c54085a18248a41b385271b0a33ec028809323cd01be0148367247200246638051198200a48608cc3033e018c66482b300de02340058085089e116413391f9199d0216014800b0012331c86086710cd240d4042844d199e176453740858012335c66186a719a615ec098406f80123304661819f0012331c66482b30be6023466d4029801219d433486a500520574858806f07060c5409b80ad19a236bc6d08371163e02148598d9104ca05b40b040858cea19a401490b1062a01bc1c180ad1a5636846d78371163e013c157815d026e35fc0928d5b21ce33cc04a80af010a3642092c0ad00de36846bf83830cea19a401490b1062a34ac6d78371163e217c0d6804f055e057409b809f015e364487a827b12b902be85b8265209102b6014815d0cea19a48588315026e01bc03180ad21ce05c40ba81770312008405787a71b3a33b4686804f012a00c409290b31b1a17cc1408db900d6116c372823f1b5a200422e85a50ef644846d94125805202b487380af19da05c40c48d0d006205743d3804f00de36740ba802102ee018c6bc812504f23632092c2ad012a42dc14086e8815f02b401490e70cea19a4858831500de0e0c3528289024a42cc15280af048618cc0b0ca2b06b628a2057c029216201bc1c180ad21ce057433a8669062a04dc09290b30d4e1a9488580af03d50496014815d0cea19a48588315026e01bc1c180ad051205d4052801b02e2439c03186a70d4a19cc0b2920f03d61114223844f02a20a640b084e3024207540f681050e061fa4378808f041602540928cf88417369c6d284b316ca2db20f6cd251a5e04961b88b65200d02b6031802902ba19d433490b1062a01bc1c18269015a1e9c6ab8d9d009e06840928d792166090c86b8d8d1ad209f44ae412586f605743d381a1009e018c09b82ad163e257413d826521ea3632056c02900de09a40318383024a42cc12190d703da05d40d690d702ba19d433490b1062a04dc1c180a50166082c0568d4f1a060dc487b40ad835a013c056420b835a35546b3820b1a1507b603190b11a3a349414b837504dd049601486750cd242c418a806f070609a41198251024902b604f83752156023c58f86ef04ca2004684870101590496858815d026e07ac9078165046e1a9c33886a502e205d405280b3033a01dc87a859b0872016c09081ed035a04143f2812483db07b46914233870e42c433a86690636018c0ae81370466102c8588165241e0a5c0ba80a501660a6c6a88d4f1a06079c01b8231058f00643658730853705d4059817102ee06b490790b102ca0a6c04f8375011e42ac375827b101e43d438b81c90246341413e8d08853705946bb8d0b1ace079c86680ac852f42c468e8d251a3e068c04f8375215609ec13e90f51a4509a60048ccd19960a2415782688513018c0b8818902ee439c8588009199632fc8968cbb197a0abc02781ad00620a248c0806a8513002413d828121ea3322137d0b300a621f4694845b207509a6858800919961e2c65f8cc3035a0dd48aa8cbd024600248588cbf009e018c0b8817721b9049603182ca815b029c091810480df00a40ae806f0512091c03790b30012334466480ad0be6336a056c45b08a209bc092406f805242c400486750cd20c6c05690e702e205d40c4802104f201bc6668ced1a1a36341269163060a35a48b4826880df05d4010827902e20624873815d026e42c433886a500de09ae12682530b3909a617e8a1080df002435386a519a232fc65e8cc900de17cc0e9812719b6241c2288409088a2402037c23300121a9c3528cd1199210242f9806f19b602be2288444815b00a4858816502ba04dc00480af0f4e33346d78d791aae0684031824d04a635a46da81e7015a097c87a922b05ae024c04591151b7216a485c40ad80c635e40568d8d216e17cc3988db90f8e11443798269011d07ae0f58232815f00a414b80ae846f00ec3538d4684170dcc87b41ed9a3a0dcc58f82651455)) (q (ReplayFast.packedGroup 6 0x257620f841b1cf124de31f891f8da2202a416c82d0a59246615682b11dd924561408914922f011c07d491580d6449c8b64913a2ea01aa469c66706e922b605f81749153013c91148a78b42184c30a80808f7f02e408f464f8c9e20ac3df85c10c3a17dc32f86b4853f0a7c03e489d84ca18747cc489983261aaa44bc53d00ee0672438c37910e1224e43d85490f4a223e80d86b491170764299881c910b0764425487d8a6e207a43dc47d09da124a42ac47d10a921c627685490e9621be2b188658cce20aa42ac4ed0e96124c3d4882690970b541c448478a661aaa07fc533094903e607f801b01f120f630e86b6906f08a418148238cee166a19fc343067d207e30a86aa903b15fc40dc44f0af1205e06288158d021e1c24b480f8c1a19623efc3390da219123d1c045086a1e2e1cc83c08f1319e42d047878c8e0dd2297c52f115917ee2a285628bdf18042fd452f8bde1e8c40287bb0a5e22743c5880f110a1e1c3ee87df0d551e1e02f80630f12225c1dc8786867f0d6c19f429180ba0184148480f8f4620143ee880f0fbf018c03085ff0fbd203e3d188050f7614bc44e878b0d8a17bc031805d101e10ac1d587890d55204611483068f13017c031867309561e22407c603114d202611483088f4f0ee425547a38d0e1e9c44e850b0d3e176c2f188a90c1a1e8c846887a8f4717bc3d1480182261ffe34b84e88ffb1a5c18a47f585b6194a3f4c48509511f6e11183088f4f1e9c44286870fb61a7c2ed85e3115218343f485330f16225c44587bd08fe0ebc3d484908fd322143f487eb8fc216723f4c67f00ba01841028223043e215442583510c161f9681182928fc319c4355439b8cee16742cd804b07360f023edc5ef09d6141427c888b112614cc3e3c485094d1e9e2f785350f4e13ac282888b077212b23d3c6870d3e176c30985ef0bc622a423b865905b621ec3d1c31f10aa41c4432476385ca0c1a387c3b90b4117be062805f00c60174297889d112e17bc350870f030a20f443787db0ec6193c3b387a68f3f1a5c08983148e1f1c3c6e385ef0d42017c030889700c6419c3d185308bdf1e7c44b80c50cfe017c031805d22ae0dd483385ef0ece06143e3888a8f4f1e9c44547df8c1a22a445385fb8c3a17ea3edc05f00c20cfc1ac835b10f61f5e0eb83848fab17bc1ba47d3882a15243e8c7cb0ac11f3e34b81130a2a138a297c50b0a5d1f1e3d3883c8a5f14bc44b47c58b16009a3d3c0f101ca215419088368a5f017c03185450a5e193c3dd882b0f961e9c2b147c3816605ca3e0c5450a5d1ede23f87b58f7a1eb63d484928f4f06cc34386b906b20dcc1c2887a8f4719941a0886e8f430b6c1c4479f90de0d1c1a2884b10aa21943cec21b0e451e6607784aa8e6f162c39b47958a4a455a3c8c5010926124406283ab033a11240d984610acd1e3e30686aa85230b14148478d819e06123c5c05f00c614cc3c4c8970f0f1d9c445477da2ae0b846e383408ef7352c34f477985b219523bbc2e106811db6031805d0ed91dd640387de8edf0b541c1476d88ce10a23b5c1b3070d1da61d5859a8ecf11fc298476580a21dfc88b90bd0862003c197475b80c6429a2d7c5ab066507260e485af00d506b60d68759834e1d620d6c1ad1e1e06bc7a141ad835a06a40d88f108eb306ac0d48f1e8eaf013c25d91210efa04323a8d0f10dc11d2629b819c8e8300e403d473f817205ca39dc617088d1ce605f81728e6f16240134189816606240b9473580be014415c81a9217d1cc629d86aa8e5b0e8c1d0867c8e5310ec1e04727890a1292391c2e506051c8629e81648e3f024401580568d7f15b40f042b58a721aaa103c0f701fe02d418140af80621c7a01bc1e9056a02a401b80af0d7e081a38cc0b1023d16be2d787188e3f0a1c10347138e260cea0e5d0c503951c1e38382cc8e2b109403647139b8e455a385c39707811c1e397840706491c0e16690cb01551afe13d8177226d10ee1ce839b0cf909b621d86aa840f07a417e826d040e1afc39c4701a23e1ad237ec3750df7199c2b046f58c660dd2379c47f075e1242378c03d00b50c6634b831286230c4433783188ddf017488346ed80a242e2375c0510e911ba601d805a815f0ad405746e580c245c2371c5db20951b6629d904e8d9f0fdc8234057809a015a0b3c05f02cd08c6028823084db0184136416980be05a20b7c05f02dd01ae02e806a881f018c20743c980a60f2211ac05104690436027810c820f013c0834109809e0422082c04f02091036031840c80db017403646cb88ce402a17fc68305fd125e3408496892b1a0424a44938d02124a209c063082512463408490851f0d3414746c990121f52363c8090f690d5e40b83568d8b205c3cc46c3902e1cfa360c8010ead1afe40087228d7b200437d431b901e0c6a358c7770ee91abe3bb87648d5b1ddc3a846a38eee1c52333c7d10f9d193e3e887c08c931f443db46478fa21eb2319c7d10f3d17d63e887888bdf1f4438945c18fea1f822d5c7f50fad152e3fa879c8a531fd43c3452590461f6a25bc8230fa512d63b787a289671f1c3f5441d8f8e1c9a196c7e90659102e3f487c4880f1fa43ac4019902200621c9c8110e410e2e40f86a286eb20743514357902a1a8a19cc81b0d450cd63ff866686671ff4333432d8ece0d5a00cc6c10031) (q (ReplayFast.packedGroup 6 0x15146434d61863e2f926afc501092d357638c81588eef0d143bb4d5b878e16ca6acc6470d16203434f4d578c3a4262699c31f167d2fc618f8bf09a4b267c1a78ad89a3f0ef4115c22b0b41347633f868115e5344e30f89be9a230ef42244d05868a0d4c4e04ce1868a0d4c4e24cdf86ae201466549d586a60d2c4ea488d911a2aec1a4899099ab26741a78ad6997713d461f4b9f838a22f2522c0cf03823ba2458c54920b5227e05980fc912b3ba4780855d1e0d1df61a2877c91270d141a9834b137122361a78343131d22261c181e0910f2b141a4899c90ff14dc66a4003855e000a377c0950ddd21ce3468d24909f0abc670484d8d1e224a41fc51514891d5e0d78756811f0ab404747e388c2344a0c0c3490301034e05480d28f370f9c68847979a3a347a3cac1ab19bd193e300864e8e2b025c38a476d80a64482018c0311a6517f629e8d048bdf180465d4293868a017c03087768307060c149860d11610a4e3cb81830c1a1a0c3ca85ef0c2a17fc427833900c6017403081250a961704149842b0bfa08141d585810b06167c2f3852e8bdf0d4430a860d109d060e3cb85ef10e6060a148c4670ac1060e2f7805f00c60a443ca86830d5217fc02e876d0852227c230879b0afe06cc0eb87e3107e0e2c35181828523185443f85ef110e1a0c2ff884d20460a4243fc5ef10fd221e1a5887e90e7152c2ff887310731a0c1a28338870f0afc1c347e386a620fa3cdc5ef0f2a17fc3f1888d09d6018c02e8465075e10a43cd87a9092e414c06688950a2e20e23f1c5ef0a3222d419088388bdf1e542ff806300ba01842f787e30c661194214484983ae33323cac6830bfe018c03086150c1a184c443888910920d443ca85ee90b703345cf4853857e0e223cbc7970c26214a3cbc06300ba17fc306885b08ca10a43cb852510b218346a8885a9aab32fc0984d538c661fda6a8c06300c217ba6a7c6790ba91c6608e871902b535360f382309a97011c07e48e986460c7c4744d4994ea182462a4d3b86a60d545134a559a76295479e4d1b8a66129a689c3e11a691b8e68986e28d9f344c72d86cf1cc1344e68d8d12812300ac04842b983ce0ae41184d478cfa10ec489c58f004d1036343901d0d690e3e1c7841b081907e60fc82728123024448980569a8b04e404c80569a8707c411f4d41808a01e2372c5b10dc934fe29c84aa9a7b11fc24848d391a6159a2b7c56f0d55072604981c89a7705fc0bc8e9a9a7314640ed4d37835e12ec0834d359a6a0fb41f98fd89a6b3f1c1fc8fca9a6705fc049806c9a6314ec3e340d3806205f406947098d7a1c22697c59b1a5b19dc2554d2b9c3e388c1ea8e209a530f547094d1187be3442693c91f0c79349630f85b29a471b4c34f45f58bea0ff2690c66f09d1347e68f8fc907f63f2a68fc3f107e63f7a68ec3db07ce0f947e94d1b87ca0f841f38ff6915f0acc4574a458d2e2912141c015079109be8f6826e80df01bc1414d179caa10846fb41cb83964642689cd1307ee0fe47ef4d139faa0fec7ec4d1187b2391a687c5870b39343633b866b09c917d62fa880c8baf0ae438245d38bae19ac2e94d0b9a163ce40be8ea09a1705fc0bc8e969a1310f435547a7890a14e43d34d078d0e1ad2682c61700ee1122681cd031bde05f470d4d0382fe05e46f64cfd8c1a166a67dc3e107be399267cc0cd092d33de23e849099e704bc7054ced825637f2675ce0b024e37fa674c139026a04b476c410d865e432c086488f911e1f22673c6b919cb1bec4154ce38c2a08a448ac78906051e4e2c385d48e7b11f483b85610f621f22386c4d102920462373c1e70dcb0aec197462981f603d429d84a489672334460831f1179059e0d1837321b901ae054817d02d1004e207862909661e4a001c337050201ac0b3800300262452035c70d21261cf437386e5000a01aa670c37105a1337e293816e922b0aac48a4cdb809e06bc4094cd9827e04625dbcbb70c51335e191890e99ab06648aa874899a70c7c57e4cb980d20d5465c4cd18d121a7a667c4850d2e19f2666c5370af5002e316800a99971a1c34f4cc986aa330a663c6a9198b06640cb804100f91e2e2ce859b00961e2a661c60b00d2330619c854b085932fe34b84de997b0ba406f83068deb151429546cb8dea1b2a65dc61b0b0617da65cc1870e22125265bc045010132d61c18cb3857e18fa658c1d9070932be0658b9e82cb14e40b24cad88ca18f2655c3690705329e6538e8f08363a2a653c41f08423c9a652c4630ac1328e469856299430b6c64fc1d9071131fe80d86b6866b0cd4323849098bb124c323833497f714f42224bf781d61f6a5eac67906052f0e0ec8b20977314cc28987c6976f12cc4094bb184ca17e25d7c4090a552eb623f8492973f11f42798492972b1ab43d74b9386721b4431e47618b821d825c8c7f306712e3e16d8382971b17042fc4b638f2a17e2593d11f0d6d08061a38200964b0ce4368864096430da41c24abf849a0e22544c5450a592a1e369849294f705fc0bc8e9894df0afc32047ad8f5a20623c3c787092129560be8ea4948b044c2428a0589c6116427247138c0a188c1ab8825137d080630282650e2507fe0ff82010cf927c61c883c9237a104a4efc3910b620f224e7c0e7061126fe34686b69043208440149bb8bc2400c7c785b11fbd) (ReplayFast.packedGroup 6 0x42e685c8b08a32f1a5c84151939672463e18f8aae98ff18642fc47ed97c20c7c575455398fe1fb2205c4b90816154a85dc68f0906153441686b8a11f42ec847518d82ba065a437c86f0d71462e330852c911f223c2b1514f8a8a152462f494b8a8a15244a550e78a8a439a3dec7bd229d109e2048426a313031424b518588ca109a8c1c7f70ac12c96162834d16494606111859ea2ff122c33e517b8ac211a461c51798d0e0d34651917786e644aa8bac2c5172145ce833852c8fa713fc3e99052a2e30ebc23184ff20e741cc69e47bd8f7a1ea469e516d8a9235ea3fbc6670fed459e1d78786a2c70b1431f5161896e1fb28aec3af20a5456e870891f1b1d45662c3859ea2ab074c3d051538c1a36f28a8c60d0b4544261d78f0e982b30543058603146d30565a78605145929d660a860b0c0629d260acc150c0a29826e9cdd32212288a8a7c47f0a59453603e819aa03f11fc80f514b8c3a18f28a4c01d004a0f0226ac4d50cf941a669e9069151130ae3308786951311fc5444a659856180c3028a64985730ac3058a92a28b17ac11285a2a2870ed42d050a3a1462b6c1a68a26a283141c8934d499a9218043028a76a27718243bd51378d122d6a688c58b042a1682039c53d0c2601cc688513589fe2dfa899c131206144c62858be0a25f44bc58884ff15e544be285850515d544b62828b58a24f259c27f8948a24743fc4734c3d987a13fc2859122987b30f42829126a253065c3df8154987b30f427c8c4ca24f13bc634512389ea310a890c67f06ad44762c1861b0bf144563458aaca16b129485a84aaa227178c2ef8b16a22310248764af58a92151457a464f8812193a887c5e31631442e30e840ca213182c57051078a2213e44a651059eb23ef42ae8fc0a203162c10150ffa20243fa881c453218d44061b5906b063a244287fd06b168511262248446a1770d2c85d50fba2ae419c80f4dcb8c1a372a535c61d1a0d1f462a187d1201d29a653486030c0a180453550f7809e443a37dc3750a9213d437d50f588c6142c2b04d279a4e332a546d0f5190a181454650f58c0218245454a9f953e18143008aa2a1e743cc301860514d943ce550860b186d43be3028601147143b62318fe6a00f039480350eb8d2a08f42c385e70ba1439e2a48beaa1c718043028a94a1c3187c2ee863ca1bf2dfc18f8b3a8c9f120c2a6864f0a5543762a686b4a1b70c84484465f8c3a17dc32f86b6986b142c2f18cde8deb11fc37a4a9f993a18245504a6994d230d43058a9ea1af05341c250d3837a328a866c399082d29a6303860914d1432e25e86c70f794326344877aa18f045c27450c58a8a44aa496c3211259430619088e0a17f0d444c34a5986a2296285dc35114ad42e65ff831d12bd42de1a8898aa16b039429050a386960d4452f50a18a9a1514634509b864623d2848cad5069a2882847ca1f069a2b4a835c31f064223fa82cc0e51a5d1dee33f877aa0af0fd41f783e31f8d222e28c888aa09f162c10a859ca09718342c385e50b354126349867c9a7315ec69c8576a08f115c32b4d619ac22bba1d3c60d074d1de630887789bab18146ea50438c0a29e2752c60d1d4940ee82c8ccaa06b0b5c1544dd59baa42ec78f502588fe407623e8c609ba337444b9834d1321402e1a5835306a225e2803c1d3033933860ea8ce115ad3d0e2c0859a9e7b0c7c6004f3986ea1fe432382f709253c7e311868d0d693c3e23f87869ddb0bdc3fc4ed980d2061a6fec5351bf93a961d384169d33152435a4e97896e200a747c80b0b5616ca745c5830c46356a3e2c5a30b3a0ef43e24e658bd619626b8c6670c92191c347847d0a9235c272ac695062d1e1e340878690b71a0442d83748ccb199417f4e238d2e044c271485b8c8e216a710c4770af537fe18f8a2a9bfb11dc2bb4def88ee19426f3c1c1037623ca6f2c1d90af1378e19c85c11ba9377e12086569bb317ac3284dd58b06188c2fb4dd38c0a180c50b442b80d210aa6e8c355069e28526e7c06906ea3736319842a874f0e9c1cc8dcb8bd6166a6e2c3c10b4136965b08da51555370e16b91389b83176c3284dbf8ffe32fc08985229b7b161c2f2859c9b770d641c148d388c6234a6dcc6930b9d36d62a48ca29b67188c4df4d559aaa13826d8c321125136be06e80269b5b1a3c2a6912a8893112c2244d9f8ac6415c34f4cd59b3e30424eac9d519a91e6629c83bb0f3136ae2348566868341ac1a0487f83ae21fa3e8c7bb0fa136a61a583451731369e18f83211249369618f8b349b470c8418f892e9b430b541544d9f863a25ba6cec21f0b41366e29287ec8f2314f4402880d082a199c3c84d9990561ad2670c32311ed221e67088869b2f19a43554d95874e46d2219c4330d55364e4cd834f15a9364628b84de9b1f17746684d8d863e302a6c5c5e30d3d36262c385e70b9d361e30f85dd213136168768b0c9b070c7c5f146658cca124a6c0c353069627626bfc9a1069e2b6a6bec7dd0fde18f26bdc68d0c3e1ad262acd7b18a9275e1a9834b13ad35ee30f8c4e9af318743118c8c9aef18743118c509aeb15146404d738c3a188c58a4d71892212f41ea85609adf123433e46e389d2137c08885228d9f1b8c3674d6d88fe35b43b346f58dea35b683484909ad315346314d67891a04543ff48c1819e03344604d659926)))) (q (q (ReplayFast.packedGroup 6 0x24484540039da63e7c7d58f4f1f820254001426fa1be2ac2048c60d0bd60e6c568908d04de478404883c1072e3fb47d18241049a18342f58c3d23c20eac68e90ff08c2192c4dd90a312ae43cc8a091c5203926ee884831f1ba63b5c57a89bb161544264dd8be318021f4c5f750ff8bd61b3a7f6d2151b7d09be30685eb211a476c1374fa38b4616742c483c09e0f41ac87f4ad18c1a17ac568908a9daf3b5c847836d233d3b5e18f8687224a1dec1ad85e115852b46275860d0bd60b6c56891e104dd2b4616d84eb012218342f583c10b121674120925504df02bc4ab91e5221102be6d280af063e2ac455791d9155102be56890df24764772048c60d0bd608948a2803f04ba0b6c92b860d228a00fc02485eb044a167433c825d04b2413c11f82db24d607e4022801b073605dc90a8ea524da192c22683671b7e477c61e812104de484c7f6926f1f4602bc7318ed7050e0242057c2bd0d6617cc76980af1e0d49be71f83e71f6d49b6328845b0d9d49ae29192530a3549a630683bf2289499e23a8658a3c3168c2cd824123c1499618882410b3a498e33c866b062949862c582150472080a92fc05b04b1497634391c4a4b7172433e474983ae1d2292cc47f0929495e29b860d0d5619c43c59208a41b0d6c47e470b8bd618346de8587047a4834112870aa4ab148c28d836723e5494e089925186ce1ff2906c6950ba944d689691349edf0efc906426f9ede09bc7c1524f891205d2926c58b042e1672925c31f15e9478633c866b23c146d623e91b4a3bf078c8ef5249809203ea8a0d0a1228231f290ac44f208145fe629862318ad37162c58dc4a08f122c1d44ff196e23c7c5b94f918d2e45fa116c0d502d5036e11680da9ed713bc5fa46d588c21b525d8c58317611df6132877c9ed30d0c5094bdf8a0a2f7a75cc3b7090e12aa759c60b0c0a2f626b7c6931add3ab653c8a8f08fe48526e2c60d1b89234e30588d28dc7162c37143a7874e105c239904685170a2c7c88eb9050e3daa145cead04fa0a2c7594ead9d5a0a047b44fed9fe23fb2138c35b067909be3598f7e84cf09c4014826f04cd3fc67f886b31f75491e025859a8e2b00d438a41f383e609da922c0b9022d46fe63091bf18e545ae8b5819887330e640134ba58a1614145d25243882e16241cc85a0a4830d441a28a469b8b00740128dc4a3cb2ddc2a291e4820f029c083523f8c1a1aac33a8302a3c7478c5d5426f84ea09ba84bd09709c9489633d8304a3f319dc2d05109952e0d34884512d8a1644b2884cc2f189a31f430591089eab3d5435c501da03a44aa68ec6831a39471634791c4a03b48941ad901d23f21e1a91ec45308aa137a521c54914853e8e7d186b31f3d479e27584e118791b8e33586770dc6009a6eaca5f23ce30446ea8c0ca4772ce42a28b3aa4730f6472751b3889a116c32b501da366407291bd1b3203a311206dd02b243a036a91ad1e9168548c65e08549176548be1cb8026a45b0e5c90e522b85c20802883c50b220d48a63898c92a44b2fa41ad8baaa44718143c34ffb9592099458d40db81b60c127f1cfe319f63fea910c6971add2f565ea859ca43f036c013521d85ce0ba4013520d876e4832908c2eb2421486e54b84ff14f1486634b81131409485e26984c70cf948565508a9d149e289c53c85830d1a0b843418334a427400c7e186b3200148461768026a41f48248e3520d81e2481a905c4630acd45062a48c60a24f4504893850d189948261b38028a40f32f418382e7004d2f1e5e58623178d48162318cc0a4071a5c24682ed0cf94806241854d20ed47fe29d9017004e03742535131a25e0c7c898495792ae301a8fec175033547e68fc8baaa3f71aec4df8c830a8a323a8fcc3af174547de03b8bfaa3eb13e448251f382260c428f8c0e3061147be33d8312a3db148c400851aa3d71a0c3be51dba25e44c418f9135a26a2d82898d13117d213fc60351318a0a44c27aac68d1709255e8f391da929b0dc41b98f549297252c4ab854d129947a61ad8b30a3cf2ffc2a28c06a3cb2ddc5a98b6122e22dfa8f1cd3d177902d605a80b70cf91cee29e873aa3c30d9c18951df82ea06528eecb33166a45c459c51db97ba2ffc8b88be895a32b4c5688acb159a47662a29170a3af2b442a68acea39f181c3bd51cd89f22bf28dcd1b917cd294e5298a1aa397473c8e64f23a396141c79151d58a0a144446c49458a0a14444a2493d8a0a144449e51d389f2144446d4c3f8a0a13e461f4bdf89f22f7a61dc50509f230ea8e7c50709de25428e6cc3f09f625128e5cc4309f62522791c4ef12a9383e7938e0f07c23c8a8e4c11709c9448e1918ad6a0d741ac8918323154d471e29b86aaa38b1a3463751c3872e0f4a8e0c25b0de2095a8dfc4091841317e23f847d18bd46f68de831f156946f66998ad6a3771a2c3bd51b9863e2bc249bc61d126e332a6adc61b1ab546de18e8af2a2e745cc8ab51b58d1e1d1435a485390a618fa416c68f0a9a120c41686b4a36711fc2418c42a36314ec253510388aa440a8d7c31d12cd244e349867d0b1a244a8d6c58f047617528d5c5db04c146a627c8af6a34f0c8c47951a5876612aa3a2c745097d351e3498d4694a70c7c52951a18646233a8cfd12520fe20ac33383790ac546760808310a15b0abc85650ffa1fe2ae28cdc3d90979) (q (ReplayFast.packedGroup 6 0x3e1612790969e1b405c25245d78bae2742439c1b12159175e50186871ff6280480e85d710e6413c2ce85a30b0219e42c38589213a27f431689990bba3e1417e89af1e1a012401380b1062e0c5411783590b6a26fc873c5ab105121ce2eb8ffb1402280c2ed85e713fa21cc33b8679213a27fc4cc8601064226bc46290e71b0e43fe49b8d8186b23602873c4eb09f248644f748738bce27f42ed8a01203a168487389dd0c0e11948ad84eb09f221cc4f78673001648f401450e787561a1c38789e50a0a1a7c40284151a7a27da872c58313fd437e23290e090e713e428289ef13ca12141df83b70cfa48444d745f58bea1a7a2ebcffb1402407450186870cde19ac84e859d0b4226642ed85e707560c844fe89af0d2e27bc27c83c71b0e1a7c206880b100606c429485ab0f620ff420088730b7611b42eb86630981425e6dd8d12a0b30b6c872501d8c3a27fa805c5e70b393fee16d8ff18bd6422a7f6d01104ad35f60e9838090a71874343838506b220f441486d110a505a66be85f6815302a40cf81689fa310543c24fc18c1e0ad2365c6070d953eae170834506793e7e1ed8fce9eff033c24b4f6b8cf219ac18b4f5985ca4272543ca870d3d3d5630882d90ca53d3e03d82a89b030afc1c14d7f8c2a34b42d042c783fe09e215cc1e7058e0ae2091cd811afd041e09181068e7701dc39d4f438c1a45126e8d00b1ba1347e30b8d1e8e1f184c3874cd98c2a49324adc0b119b1110e027895a839702640e5444188861aa42204ef18b62277c8618234820f06840834ead84520aa26f2d07d0ef5375602483c09b7f047c6dcc2e90609359659f832312192fe630685eb0b392ce628c8d1a912b0d34162837c90430d241ab47f98bba473a388c47f0196124c38881808f2f14646f2471990321ea4249878705ee0eac7a187f88dc714142858c488317062c64e8607186d062e3008603187100de4108cca800718342f5800304462f52001c60d000600dc03b821f206900de30685eb000600dc76984770ca2115c907403780063b5c29e860d0bd6413c01b83b90122166c33b8daf095500de30680030a7a062c2f583a7006e148c76b844902da1b8c61e87971c9248e473046e38b3616241d386e308aa113c21f43a788a6113421f418b806e000c7698ed70c1a17ac82783b50316161c2ca866b0cee009c2918719187a155c1e983a705320cfa3d1c05b04b91c6638c8773822a281238cc23f24bd062e2f58ed3006e3c1c57a818a8e171a5411e86c3822a0c5a0c5c60d0bd6413c00180371da63b5c1da818b004d0e9e4a5914106420c8c8eb418b876a148c7838ed72422062c1e9860d0bd616743788094867f40047ee83e71cbd062e2468697022a425c91040bfa422488204ac4730d9d00de001853d0bd6183401b83b920b100de30685eb006e166c2c486790cee412c82780031da63b5c01380d50ee60254061810f02220f4c2ab851b06ca1b0c137870b1fa240041ec8fdc812b035430685eb0b3614f422480b90316025428d8154812b19ac33b860d0f4611cc21f4037817e16542c386790cee000c1da83ab0c1a17ac82782771da63b5c3e280d50ee60e9c0618101021e04441b2851b0aae0cfc0d987190d8606546d2826f23262ce421c870b220a225437a80951efe3e7c2f98036812b06cc2ab851b04de1c2c882837301290e9e33586790172457c0ae858706ca2ce45a18ead23d20e9c5fc8d652282117428d8fc09acb116c22e86e2874f0e9c5c44bf99f323bc47b882fd1ff52ce66d2826f20d2464a3d1c45308aa13a23b9c66b0cee13ac61e811114091dc608783168183044c711867b0ff902fe0018ed70c1a17ac82783b5004e03542ce820507563b4c29e80bf0336065c03281b30182146c61e833f2422043c7ac815704860c5a19fc55706ca0cfc361d141168647a47e040c18366009c06a83ab091a04447ac80c3140a484427582cb01820f443158db8867f34746d2826f067e48ec2b187cb082a34f459c40c18182428c7568b4323d21b0c15f823f04b51b0e1be87730ee21b0c80d82951eaa18146b240c19a3a369413780c1067f0c7c8c78a11156a15143029178818348ec2b187cb0f92105480d8d3d1fe102fe0018ed70c1a17ac82783b5004e03542ce853d017202fc28d8f4f02aa062c2398444817f000c76b860d0bd6413c1da8027018202fc05c815d01aa3b4c19f92510a7a0d9401486aa874f188c5c2433f8c1a17ac2ce800307563b4c29e84050f460e9c217845308aa067415f824d08ae36e48f38dbf03662fe48518ead1baa47a41be87730ee21d7c20a901b23c63d5419f82651ac92fe66d28d6d231e2fe491d85e11fc53d66336866f01853d3e06a85eb0f460e9c0cd824d0172055a76bc60d077a4512769c5eb1b7b183484640038c1a17ac00182d72115351e2c38af58d2a2b4611e82608e17492c87340af80fa0672001c60d0bd6000c29d908d1d4a482435540918b120edc2cd40038c1a17ac827839b0122412c6de85870e1608943c58003015e0d9401491c6815f075c3d0400387820e5c8288279211a0d9417780291a8e05dc56885570a36476c1b2807d023e05d40d68003015e4502568c51b049a09042e9864b0d9d26ee7b58be8929b25347d3837b1eb1025620685e117c646d45f740918c1a17ac048908d1d4a483a048c60d0bd6) (ReplayFast.packedGroup 6 0x3a0416583eb1cf10e3e22d8e86846311449548e7e821b4a7c229844d08b2116c74392a10576094473781e700a239f40318e831cfe028c31c810d1cf22574118872b0e66451c8ca84b508620e3c2a3846e821b39bc0f38299028a39a411890bd19b5003e006800f02194aee0d081a3257339a41878e76a56f0f8473f529d895e12ec94e52b587ce3a12959c3e51d011d1e9538e8304a61d1c73a52b18342067c7348e6b0292133487251879d0205248c352af861e39c23a3c4591cf61d1c956c45d1d0d4a9e03183df1d0a0f5473c82531cea4aac94d8e6d0142014c0d2855d214e1c5c95352ab855a4a7a954c2ad00a6028c22e84571d0639f4031929b1cda06942ae90a70e2e0f5473c92a7853204841bd81cea54b39a4951c1491d014a7608f8e68a187092c48cc3e31d091dfe94d8283889e39fa084c619253a246473482531cea1dfc090929f056216c411a872f0e6607dc3c0828302111dfe02d82991cf24a7401e8e6f253e0e361c685b10efe42f437349199d0e4a740a282991cf209447378253049639d47388919071a430c6a6529d895e4a749518e68a53b12ec7418253089e39d494e8e7ea547051408c801b00b54a861298e74a53f092c738529d87be1d1c742529b87c20f741ea8de91d020b2c73c47478e8e4a4294cc3d91cf127c62d385f313e212ec2588e691d020f641f38e791bd2052414c48a580c2229294bc1a5252b113c741529380c648862258e7c800308d437590d500024882047c08f1cd14a461f08de88e8f0ac431c80a3049609447388e6f0b621b9c1ea83dd228e39e4740874705964a3e168837b1cd94a363598e76871b16c41c683c8a5171364944c6b31d05358e6b184e8a4a3129c83687c2a3f747ec72483e11f9947ee1ea83db1cad449e89389418a0a1444285894091d723ac8fd8321063a2f728fdcacb06462b9278ac6b70d0e47ea712c61105ae494255dd283068e0d3455d44c5899e131433e4cf399e638940968f1499e704f46795287a4221ff2942d285250e25f40668972a50f03240658a18a50b236445d80cf119d4a0e1a58351068a28f2491c53d087d23ae49d88eb063e248a77ac95d1de948369068efd084239fa906c425083639f2676c28b14aa25344bc4ceb8226146a4f3c04901f9231e46389e7019a266a3dad20d11fd14ae23f87b50a5533a66748ced19d54a061f083d51c953f5e1f58fd49cb339641f38fd6a1f7180c87d527f890a412293ec1d9070149ee0a7825ca4f30704905527788ce159a770c47d09e2124a52aca551dc11f56301878683031f540c052758c2e40a2939c66f0cf2173a8f0c2d523c13b76034842c9a6b176c1f38d349a17342c76e4d4f8cde353a3e2c6130f8949c6012802305dd49be309859aa4db086c8f8526b81b2044428a81569a5b14e41dc8d2d0e1d497e3018356845718541df822aa4af01ec15352558b16085c387525184360a8a926c35506ad492e0eb8578a4770d4c4f6523984a60e22910c6d700ad486621c9232a42708fc12a4bed95ee0c7c5f6520f8072056a8f9c9ed019a26828f7c1d302b547a61e884e08f3f186c3cf85eea3cb11943ef51e380820202494c31f1251478610f86150551477e10f86150b39477629c83b9094902fe05f8026a3b318346ec4d5b8bbe356a8ebc1a7033e382a8e7c6a903310b261649190a38b12148dac697022613928d6c5451a0d1d1634787450d71467e29b81729e1b14ec7864039807201f23e7c4850f9d463e5dc85330a26462e02484a4a0c733dc23e9062975f120c5d751798226055a8afc6130b45447e29d84aa8cbf19b48f7465d8d2646b42ea80268bef18048af85c10bee197c32e911ea2bf20a419c865b0d6d451611e8256a0cf151480d906723161ad2772c68106ad3b7676e8e7a9dc33a04770817b1dd13b76772817b1db93856095813902763852884c1ff04e51b6e1f38f0885931b6c164420b82e2082a3b5c3590ed533fe05e811e99db04cc0d98ce919d90aae0d0812b19fe041213ec061055609f4855510585560b42872c0b9023142b6172804706091bb600880170dd941663069058a12f17742dc500b8b0e402a80ec16d04a93ffe058811a9ff72ccc18f8aa89f0b0afc3224d8182260562682c0eb0611299e53685db0bc2299c2c38af5145932d62ea9211232d27fe11189fd8c1a2f524f7d21d004e035c18245d58b1a0f3c2ea439d8c1a088c82790330b3a0c1c1ce804901ae009a4f2c0f120e1277634486230d69274633d866f09c5175e1ac87ef196909fe50189e513fa175c2ff89d10cfe1834500861f0c2a184c4c189ff13ba160c4f782bf07060d6468988250fba17e413f871293df177430f863f0fde1f742f7840913ed27962c385e715ea26ba4e0c66f060523166c0883c8f3f106c31e45d78bae1e7c11189988f3f175c4e8879f1ff628022d7c5af0b651e7e682862f14061a1c19089af118a270480e821f042a08944c186091f0a0d644f2822f047a27f42ee909713de1a5c3cf81130cf619e4908859b07960ed4274847913ba11742328ffea12f177434384f91b1e202c2d590e50b6927965018321118a26bc341831123e6043c4f780270122279461e871988fa1c627c2c6870d062c9a4e0c9c10bce27f24e0c25113820b8468282051f0a2094413874d100e0bfc6c780c509d6055c08984f913dd))) (q (ReplayFast.packedGroup 6 0x13c742800f03720adc08b92bb061e39dc157813b03fd0ade0278e8502920ada0fbc04f1d0a003c0fb8e6907be39ec38682b787ea3a02159c4d1023108c69548109251d07de0278e8503ee07fe1ef8e7a83ef042473681a1055a01440278e850c764aa48d1806308a639f2027c1091cda07dc734804f034207fc73f809d04a6092c1288e751ce239bc09592ab046235320ffd2a103ee39a40848e6d04a239bc0d0804f25524aac1258e711a9a451c949843083ef07fc25781f71cfe09442288e6f1d0e0acc740814909a20a6473d824b1cf20e3473842b383ee39fc22681f71cfe39ec159803f07ae39e2159c4511d0e0944737805b049600320ffc00f02320acc73f81f7821207fc73d87471cfa07dc73681a508aa3a0a159c1ff1cf60524740825108a239bc74390c3001907fe0848e6d08b23a0c0d2815103ef4a840dc92ab057e0424736809d08c2003c0ff8e7b06f604ec090814908b2073c2be87170566114c08f8e7d0eb607dc1c0887685670424736837b0242073c38b92ab057e044c15990a700a24a7a159c87905070da41c0413b9cda0274230800f0232134426c8e810afa04ec41a883321b107fe0848e6d0e8e39f400783d51cf200fc1cc8053013a33741bd83dd1d02052412881191cde134c263827d03fe39ca0dcc1091cda003c2ae855f230e3a0a0d5c1af03624ae205ec59904a9023e0478de8802f003c25784b10232051c740400f801e3a0c14180bd1cf6005c734800f1d0606ac0d0877f1cd906ae0078e83255a06ac73880bd1cf60acc2d885ad0dd506ae0d5800f03710a0e04e8282801f003c73880bd1cf60adc04e92a91cfe39d42288e870596169c25dc2491d090ade05e8e7b014a005c73481af09760acc2df400f817a39ec15b8e870b62005c73481af09760acc05282cb001e42a215bc0171cd206bc05e8e7b09760acc05282b70b7f42a42d6c02100c216fa219c5b1086512e60d7919888671d9437683c8859f115c22e84511cfa3a0c69b8e7e859702f473d80171cd2029404e8e7f089e112c74187571cf906e694a8e7e835702f41658e7a817b116474180171cd206bc2268e7f013a029415984531cfa018c22181210036016c4ae40b99d06132404cc3f71d01005e05e8e71002e44647398051017239ac02f82b3013239ec22c8e83035616b204cc0991cfe006c1674099802e446473980bd1ce202e473582b3089a11442278e7b1d0e3a0c2d881ab1149005e00b8e77017a02e404e82b71cfe113473d81b91bd2026c04c8e751cda0dfc96092b2837339ac04e8e7f089639f42278e830a4e113474381091cda065404f8e750372094c2e941b9821239b404f8e751ce2027473f844d1cf616c44fc81b9049a25640068e6e865f185c21942cf87c20f746f492a300b5005e05c8e6b014a008400b82cf2126117422b8e831cfa1e5419b85be859f005c15b80b91cd606a405e8e7100a2017c15984b8856f02742288e7e802f3a1c00b809d0b89005e74380b91cd606a405e8e7100a2017c15982b7102610c485e9117059e12bc9458e7b0b620f2400b832e859f02e4735805f056606a405e8e7100a2204c85e8023059e16c41e98e7a859f02f4738802104f222bc73942b78b4a02e473580bd1ce20acc01082791ce606a4028805f0fcd02f605e830f1cee0adc04e8e7f08a2113c9448e86856f0adc73d8053017239ac05e830f1cee06a402f82b30b9a39fc40980ad059e0dcc94d8e6c859f008416785be8b9b02f41878e77056e39ec39782cb0b8b39fc227928885970b2c94842b7817a0c3c73b845b1d0e116494440bd817a02ec0108cdd047e0adc73d84b58b8e173433e42b799ba02f405d8021047e171474380b91cd60acc25a8de913e20adc0d58e83089e4ada4f8c021013a026c73f8e750896113c1248e7d1d063a1429389f10b7f09e473942b799ba171425a8de900a6017c15b85be896b3a1c02983c300be042495f824b1cda39d4742819f06f6027c40986cd096916fe85783e7005e3a141228e6e856f3374090811d0d2619f42df92b485670acc92d8e87056e42cc739525b88a2116c22e84571cfe39ec7418e7d1a6f0f849538de88b8b171492d42b39ce20acc88c8e7292330aec397c4511d0d1b963728cdd03f607f42628e8107ee092c6f446e5804a0f4a0fbc04f00a24abc7344011857a10c2006ce7103ce39ec372872f0e66451c85e81f70f0200440068e83096212ec952400d9ce239ec0f386e50e5e07dc8a382bb024201440848e6d089e39fc04e80151d020524958800d1cd100561ee8e7a80230aec2d88051021239b41e48011002a2464741844f1cfe02741ee881325623a0248cc121021239b40d28d37086239a404f81491cea3a041298918a583051c65452bf84a6091c2e9529987f23a1204ec09d01424a6295ec01f00b54aa604f809b253339b40848de8896b0ac425a4cdb813646424aec12d1bd11cae29984aa8a8f04e473644b58c6e0b421f1c44d07f239fa165c24b07be3a12118c72f228e07dc006c431001a0412086c4591d0504260848e8504620b2c74083f507c60432237c44d1cf508c673c81091d0a0f641f5810d82a239ea084c10d021239ea0a8c44d1cfd04260848e8702a239c412982311ce9054625a824b1d0a11bc73d815107c63a0225ac03f04963a1423792991cf511be2268e7f07ea) (q (ReplayFast.packedGroup 6 0x2c124a1c5351c4124f60078b12918f11d44634937960a2674562817102c63a6a463c60d1bb2231c2aa8afa9233141420648c78c1a41042ed86191636150420684f9163522be1d5904a914b1a3c23e84bd0c923662447c4f90ef5089e1138fd4909f185416a9138906b180449b4833956e2d0418f8b8a8f2b1e243ca861d0c3e34cc58947958f2a1f9e3118b828f2b34cc58c47898f12326c3118c9c8f13187430f8c988f031a4c272477f8b06188c2da477d86aa01a481182948eef182c926476d8aa618f23b2c4f912791d862bb91330af11d6e2c390488eaf139405891c881f70124250905101f51d1e170834505fd1d0e306859c8e6700e40a9455b8ab635ea397c96f18e6145462b472d84ca1dda38ecafb15ae2b140afc35b0e9504a609481a102bd1c5e06480cd13991c363868979068625da386c34d068e26e2376c3550692293a375ce47083e3912373cca71e4900d60158033006a38a207bc01d004203da372c021004a1f148a446df918e1b7c06580cf11e91b7e4a180c915d905160a283108daf099408146cd8aaa15f422684e08d6b13e41e38e8f210117e629980eb094e19ec243848920560c1a19dc5f90ec20cea336c737045202720c0c349030118ee39683d28c731aa416d8e64827708a4354813b0c6f1e2418345cd8d2608f484181130cf628122e2c545111d16fe2a290670f92158a2d8c46908c6309a2d6c5010ef5169e39b859e8abf119c31e455d8c1e408210ec611043a40d22a3c61105b2196226cd21d060d12ee2cf8679060d12e61dd8d3e896342b4391446f8cc21eb221ac58d079e173a01ec047007a055a219c67f1721107630b82a8881f14cc2bf43e388ca2e4a1e4c0cb0f590e46011801f01e90e3e1c780cb019a267a1c7c9eb01922bc21c6c38d13c60324574438d819603344cb42d395462a5c2338a6c85a3283c0648b1c859f0b3c76d81351c250b3e093812d1c050b2e62d854918ed0aee8a78c7a856f151464642b38cda19ec18a42ad878e16ea11ac6830ef908c672f8e630d6638fa113d1fb07da393a0ffcb130bba2c620fbce1519e506e62f5839c835712148ee41518a2a1f1a09dc3b7077e128c903410d86aa182c6e741038c02447205cc61b0bbe18f204ec6150b41026629d90b4811f0d1c560408d844e03cc183404f8c2e47da00bd1410d69005633c866b0625003e30a821f201500360d890a6800f10d48664001801a37a400780011cf6001c73f801508b23a0c0d281af1cda39a400b92270131005e00a80071cfe000473d800d1bd2005c73481af0171005e0038e7f000239ec0068de909a2026200ac00d1bd2013400a92a9002e39c415680011cf6114c73e875b0e86001c73f845b1d0e18e4168836b009e0d9c73b404f802a005c73882ad255200346f4804d000239ec2298e7d0eb61d0c0038e7f08b63a1c31c884e800f11bc000c001021a39fc00a80171ce20ab42288e87000e013c7789220809f048400784af0206013a003c0171ce2043473f809d001a37a400a82ad046a435436b87330f02000495483e51d02003c02b8007252e0f2473684af244e39a40d792948003005c738810d1cfe027400a82ad001a37a4954800f011a023c25781190242000204ec5b10e5d023e0868e7f002a005c73882ad255210cc397408d802a005c738800d011d013e08c8e68802f005c73f844b1cfa02340278e7a811b005c0a8404f802e39fc94a80171cfe00540068de9001e0f9c1f28e8508a23a04743804f035606940d78e6d1cd2051c08b404f85620e4403192a9001a37a4026800f0862445c027876d079239a494e830f2519013e15892a900c600346f4804d23a202343ad87430dae091473791910242151c158857519520dac168862f0c3611e420c840e802f00346f49299002e043473d4017802a4aa40068de9009a003c2e1824508b239bc741802f08b63a1c37282b1047e0fdc0d58e8108a639f4031910d037242ba00ac1f71cfe39d400b804f002a3a1412782491cde39c404e86d721aa1b9c1c7409d801a37a404e800f23220fdc090812d02763a020fbce75089a005e73d804f002a3a140068de9049e09247378e71005e0b3c74386e70e6643543c086d71a8a39b41f08e7f089e112c7418e7d0eda277c00b8e68809f00346f4804f1ce207dc73d85b11d0e114495b41f782a200346f4804f1ce2169404e845908b63a0c74382bb07da39e41cb83d307ee3a0426884b91cd106e6090813b856639a2086c00d2521042620e86de809f12ec00ac00d1bd20f9c1f18e7a801b005404e8e7f089a39ec0868e75049a39bc1238e71009e3a1400a809d1cfe114474385a90dce1ccc3c0800f0896113c73e8e8313be1db42578e69001a046200ac10d1cea091c738804f1d0a005448c82bb1cfe3a1c22d81fe802b013c74280151d0e114422d81ff1cfd00560278e85021a39d41238e7100a2093473781091cda16a43739147027610c40d28e83089e4ac422c8e7f002a3a0209dce851ce216a430c80630a5e39f422985d2821b043473f844d1cf6043473f80532552013c74281091cda4a4c2288e870c6e0ac41188743252e429a086c04f1d0a042473681f71ce20dec09d8e69034204ac0ff804f1d0a18ec95481091cda04340e7871d0d9a44141698e7304f607e2086c1091cda1574086413b821239b40fb8e7106f6) (ReplayFast.packedGroup 6 0x2458682d915ae173c577850119a2202c36884692026288c40686670ace07044ce86150d12416c2a083ab075e2b8403b873b0f22114c23d880115691c7631789b88b9f18bc58d910f16360024586850b0f3223dc317800905b22c6c5868ad719962014401901b158a1c741a185150356173a3cccb1b05b2448a398c6150e611d1630983b9012233f433b858b223e1e646d742d996360b6458c8b050d0e00246c245cf96322b8430383570cfe2c6a16ccb1b160a002458690590c3246b441586670a8a142c2b0846105b20b6c40745cd82c62a222b5c5451609157e2a28ce6899b0024586850b163512fe30f876c85b3176c413880719962c6a0ffc6070abd04de2c3845d0b9d00260048b1a82031a043d640098012150433f810112ba04dc46381ff05b213320ffc10112ba04dc463899d036619fc0048541160a133423f8aef158a2ee40628180820315ac47b81010a2207fa080c00902021d7409b88c70cfe150425f84cd933a2c14562888713bd12fe004856b02021d7455a847b05b20454582847f15de346c8c780f485b30b6457d4101801213ac0ff84cd15f6040416cc4831609040627581ff02021a1c004854105b22c6425f8649101a362a0ffcab500120b642e681ff08ba43aa2e6cab50012150416c8ac1163115ae34380090a820b6458c895b15de1734275856b112a145c4018afb221e27e480d847d006e1d146bd8359156a040450245cd92b62bbc16c8b190012150449e8afb156a173458981ff0c3e24623aec5370eb924f64ad8aef09e224f44a689f98012150416c910f1a0200da4a6c93d12b62bbc278847d0012150416c8ad70e8a040455a910f129924f64ad8aef09e20b640ea81d913aa443c16c8b190cfe00242a0840d19be187c304893c8e8b2b5c0048541139a1d124adc5330a32256c07483bf0959256e5c88afb13f2076428c8ae9156a256c68d901704720d9c32f4b918aaa0022574cab50012150416c8b19221e13e4560c037081a0d6430f8a05862208f4589494d806e0d641b9894d062209247b249f98a3214cc3ae800893e303940ad49e38a3241b24efc16322e525e629b90648a5b11fc5d6852d0c6303148c6455d86e21fca211c5870bce2bd214dc3ab2311002616c8b190c62108c2758b1b0d0e277c35085ff0c12181c5118ae10a6a0a6c57d8513221e2bbc6c5880510161054294897909d640a40048b0508062eb41d580c50bfa15d444b429b85b22c644ef860715c21824511855d0536231a4efcb1b05b22c64318842309d6456c58989df1996202c36889e30c7927ae1ad8dac87931a041e4429b8ce2347c582805b0a9a0a6a463c2d91632181c83e853515c1108e58d8631118e2b5c49b899d13be04dc2ae88f705b22c6434389eb084641f4589851122b5108e4638ad7126e267431889df084527ae2998aef160a142423f80cb150d108e4f58355084527ae16c8b190846182433f8b9313c718648758ab493bf0b644dc49378a6e492a463c55d11ee0c8c58d455d926e157457088c715f6145c23885769373443c58d48c7956a15745708937118e2b5c0ec84710af525e609b907d1dc925663508f850711231e3478b1b118e200c80d89cd05b22c6435b8d131626186487548c78d1e0b6458c84f91b15225616c8b1909d6362a2aec937112a2bbc2ae88c715f5157628c855c918f24dc44a8aef0a322c144ac857903aa275456b82d91632181c2a68b1b139a449244ac95915ae0b6458c8607126e1a044638579036607544ea838b22ae1ac480d89cd112a344c49ec93d1445256649b81d90f2e15e44638aee926f18c416c8b190d5214cc29b853515de2674570893715ae0764303868107120afc16a8a2306aa1df466187df040a0eac2ed85a28de71414379493785b22c6429a8ae10c0e14cc5778681160a14dc4ce834f22ae406c4e68dad1a262bec5898ab50a662bbc29a8ae1118e1732318c2d9163225e4230893712b226e40ec89d515ae0b6458c857709d6146458d8d1d0bc6337c3189099139b0d6c56249b988c20b6458c89790af525660ea8ccc926f118447b895915de14cc2bd8b1b126e2564577853305b22c64230857708ca2b844dc813709d62c6c2f1851315f61a3c6f249b9826e26741aa86ab0c2e288a4acc46105b22c644ac857712f314d42328ae092b323dc23082d9163213ac4bc8ae10a6a15ec58d86871b16201420a895901962eb4582497985b2119458c4959933a24de0eb9122918f13ac16c8b190a2e2c6c57d85e31ab24572211c00f144510662838ef685b32c6c16c84eb08310b6658d8959084623dc463857903aa0b6427c850515f62bbc2aec7cf177212143b044239636144420cc00305b315744ce895905b22b5c4638ac506b610645778b0502c642ec57d8513177212148c785770af241348184419960a0ebc16c8ad7158a0d6c4ce841913aa0c8c787816302e223dc85d8d6d15f6108c28b893724663d1a4acc2d90a6614dc29a8aef13aa2b845828505075e3c3c69e8dd30c8e2034840893c85b325e429985370a6a2bbc5708b050a0a0ebc23f88870f0e3a946e982d912b125e600181370f1d15762ae8ae092bb075c67045a7842a169a3cbc5330f2d256630889591996201420a897915c214d423b843f075625724bcc3af12bb34f458249598bb6499a2aec55d026f267409b8ac502c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd66c7877502051de63bc903e922f0d144bb48f9861e08fa465c38f1196033c47c48f786aa2902279c8f709e62444278890489e713cc2848b6c91ef240c5aa84fd16c10656858819491e314d423b843f888a350421f43fd89de414c7e883fc91d3477433b870e8d731a342a286b8918f158483387c88be317c440248b58c06205238ec48502a2145438e8859072e1292459c21f05ae45443fc9219055122be300860315c522b63008008910f18743008b928b6323a42d8477988b23432295c0cf0a551d6655289a3019e2c8a397c1e903ce3e1a31ad05113cd0e361c6893f019e23c22f9c48501fd17c620a8bac8bbb17748f980cb01922bca2eec949119a033c47d45d193a60c7c4cd45b195920c7449045a5a35e2c422a1cba90bba2e9a168c2d112e105fe77287cb0d020ebc23184ff102a159c0bf8cc0897b070465144b394aa110e259844313420c8c4c8444389660c8418e89d888232f8c3118be4881b11dc32c4395849242cc150436f9ff62d4a19bc66f09c90c2e18f8c04858f2e5417f426195b206a619188f882df114c27040a986b63eaa050c66f0cea19ec163406b8a162ac2026c0bb023d004e28a8679002619bc1e981fb0bce0982009c04d0a321454090806b014213ac00982df0786120c345867f0a9a12f43d986490f761fec4158d070be24032050c4eb00260f4c22d844d08a60284343905f11ee307463385e308ca231a050c68708b20f4c22d844d08a6151482d911111ee417c60f401387a6116c226801302de3192009c3d30b4a116c22682df07861a2c24180130a9a12f4324880d1b1623dc648401389061a2c33f8543097a1ecc32486c70f761fec406882b0f9a403c1ca869f0ac241fc3cc82bd0c6a118c009406b87a61694275848f078601ac45a872f1166324c24185430d1e12f43d986490d8e1eec41587cd22de1d2c3cc85fb0ac20af40d480a108d22eda035c45308b2113427583c301520c2c8a0868f00d6417c617430b88a6113422c80a909060f4c22d84eb0786150c347806b097a1b1c3e6905f11ee45ea054cc6920be02a20d6c36f1b3d05be343854520b623dc63840a9a37e30848a090ec80d7120c8658bae809b104428a845308b20f4c22d844d0a3213ac0268c7d18f201ac63d85e3221501ae63c806b0bca10347f985f304f23e92035c6790cde176c45785d0809b1454229844d08b60f4c22c8859082213ac33c866f0b62245c0268ffd081a0fe42ed8e670ba2091c32b404d8a2a114c22c84eb089a116c42c841107a604842d889170d0e19ec1e1806b1a7e12e430783ab004e221c13c88ad014a02ec0d68dc1006e1a7c15e880b0a520ff4200846b009a3d04788806108850136026805f22fa37840b780a9066e3bba035c5150d0e216428c84eb0cf219bc33d848f024209e448c88ad123a1de4908894d127a01ac0d48759006e0c2c8d5494d929a184403886510bb640ec6cf846302f2276a3bcc9190a321454456891d0cf6123c09083690eb201ac49e894d0ef238948c940a98152367a3acc1a9033e1d640a38f5a929b44f404c807e92333c0c77789191dfd24f67648ecd12323ad248ecf411e923d2c48cc5f308c6309248bc67b190e247448b84b91852118c48c8fe6923b19ec7fe8463185212e448bd21116ed16c622c845b089a16c46438c8908d218747fe45b188a6116422d844d0d0e417c2d88fe71ffa245c48cc5f304f23e6a48bd05b190923de33c866f22a617946ef85d08823145422983d308b6113428c86790cde0f0c82f91410822176c2f185d1057622be32b824122a510468a08687082213ac47b82bb115e10448a0867f1996201448b8c230c06000c4fb88211769245e2a48463183522be208868711ee0aec2758ccb101614a445783fc91ef2254463c60109d6362c40586d1229517d62f185f4912b11a42328c22910f48441b4485981b203a401348578c12458a3bfc68d0efd20062778d708ff3183473247998d1e3a623c8c3df250110d634984348f1b09ec55d47658a72469238ec5152389175634985d4815305e40544709890a463a35ec6890ff10cd634083348c7718448b246218c122c922e7c67f19bd15ae1a9878c84e30d0c13844cd8eca3c8a218c6151b850e861cb83a1095509ae354815703c209ac1c142d98cfe1a0c58440d3a3262dda035c06b0e12034a161d06f02e5089e0239074838f011c01380f5122e0edc78641b7836e47ec1f283dd07ae391a0dbc1b7038e0fc41f48e4c838f3f1c1fb8e42836f089c7e4402d8cd619e4338863a80130024586856b163606dc34e802d00122c342b18b1b0d0e0b6456b87c92036273435c41b780122c34266856b163600b40048b0d123a332a068cc2b0b5900b616c8ad700122c340e0899d005a000c58c402d805a2c4c2118ab4805b0b6456b8009161a03440db82c3038e00b2161c009161a0b6456b8b1b0b9e2bbc280871d19a2202c36882c30c4211a432140d196361c740048b0d0b9e2bbc2808cd1101a199c6d5402d90ae216421886bd16361c740048b0d05b22b5c2e78aef0a023344406866710161b440168469075e404c2b38ae1144607140e0861311ee26743cc807715f611f43c8402d96361c740048b0d05b22b5c2e78aef0a02334440284151abe1244240880d0cce202c29484690806159c01681c5038203423ccc71d1636) (ReplayFast.packedGroup 6 0x5fc3018008861f274c5f18ad518022f5c1a9817f0c063022150c5db0122166c33b858b095105262ed85a30b3a0efc39b409595ea29fc2ed860d209e3b5c548802307a6000c0a4865710aa077c883882321ca02c41508223012a05b425940958bb60252150c5db0c1a413c76b8a910162439401183d30b462b5c18790b308e61b3c0b68247054233b2411c5db0c1a000c0a48af50cae208c42a81df18fa088c07c88f50de233a247ac5e111ea0c7c4954a918bb62a4263ec60d0bb616749318c7790aa0d9a411c3b91046477253fc6570c1a176c8278ed714fe0454548c0270e6e0ed467e4a7f9dae176c3068c7694e7176c2d183b50f89195e0a4860d0bb6148c1dc859b0ce23f020a4c1490bb6195c1268c7c8caf000c64283bd0c1a31ec2ed83b50cae146c42a904f004e043c65648558c1a176c8464149990a0ef41da85db0c1a413c013810f0cae31ec28d8af500061674769866b24c61dc46568247029210e60f08154829318342ed8c7b018a203c1ac8c3d0a3610e40a482a1051617845488a7310aa29fa656c1e102b132a62ed8ca79eaa11442a34c858c1a176c8af859b0cd63d0c39b8771048211cc32c4c7d88e6203a63dc5db01220ee4135859b0b16216232bc65718f314540d54657822618342ed86570ef233f41de8c77a09e31dc4f346578c1a176c32b83b5077a413c013848d18ee47b4239845d23b131de226845b0ca1195e30685db22be166c33b8679232e09048d991ed08e6117432b4c5b889a11020b8c027202e05ae42c817102d52bd62c385db15e9313e495832115a91e761a6834f0f39308e30184091bc5306e5ca860f08ae23c2602c34b21212f961a980cf02011e763ce899a976f0c7c84d4ba7863e2be23cec79d130928f61b985628e1b1c345d3834906aa28f25dac687164d2ebe00d807c881f14640ec840e975301140ce4b138a9219fc8ab83750f62191c23e919b19ed129e0798b12876714e41dd84a7094a0ecc42c43bb8a72121c80b8859077612b25d3c34f0e192e563078dee9723462c2534b258bb6183c23b90411bf9089e11384aa897b0d3c25e49f183aa27c258dc32112d10c2e1858b0e9633334c5f9477d8c161df2589c0df004d1dc61768770961b0d3c77249138916244a582c61d03fd2bee06288088bf314642fc47618a821d82206c60f08191d8624285330ec12bbe1d585f38a2617ca3b0cbb90a261d8249bc2d5203a36823aec1d70eba24da298c53703aa065c858815486830994204848302c60d0429846eb8d520aa2212c12d024e381a20dc6e7025a1bac68b841b084a37d2574ce61025a3cd20fcc4ab15d207e22bfc0e50a76075428c819d0afe44fc0fc4ae9890a1482570c2bf08392b5e14c8258958b03c491240f781ee0c1a560c455087d2aee30b8077054d2ad610d82d50612097452ad0450711290618f80088fef1fdc0ff4a23876642224e5c0ed243d22266c585e3123e05ea3ffc0b102311bae3758df08fc70da43eb47cf87b63e2a3dfc5831ab51ef670b81391e2d1e56096812b1c4d1e4623e81008f0b184c81043378cf60cda296c1d3071107462a2852c839b074404381cc8f0719ec68d473387361ffa372c61b10ad16e607881f8883b01dc20e40bd817a096a2dbc12b1c3d135e2998576896f180430d863c896b26241a98a2487ff0d1c1a4898a858f0b1c72d8f9f1fb10f0e0758808858f1f8c3c88e52856f1efc399426b8c260ee429c8d2e83fb0d4c16341f98a7612b20bdc6071959052615481f8823f047c0be817b1dcd047e00081791d4502ee64a85051895015603480008027004c02a823d0486092c01f8397002601540ae81fd023a05040a4811f017633fc25386a7096907f600983d100ab00fc12582432386137426b805b0282044c11f86e5210e1a9c0a840138496090c02a82470532004c8e18459089a116c8d9823f03fa1b9428a836904d6052c07586cd07720e04069836f0f2a09bc419854508ce3ff2135d06f0a2a05445dc826b02a9004e14c8055048e00fc1cb824b04860574229823b202e004c25a83690051004e80b8859002647fc68d815506d222220aec3c10187184c6874055807e016c01f8239072e08f401382ed23864a1c123845b0106272c2c0848d049646cc226845907560f0c121822f00aa388c3e784eb029e145c3b180c31a3a057425b82b707fe1e142948415101616dc23485b918a62bb462785e30c020ce417c8f7a8b7334f464184910cc2362a2dbcc771a7a311a1ffc40107fe178c2348c8e856f314464082b70f7912de2db8a230bc21a2420085b9096e1e0a511cc9518b241a464445b79446177c20087850f06105425b85b70b72186c330849118ad288e3448d8f1d2e425a502c3d91fad27e67e98fdf07aa3fda163cf7f019e0b1a4fbcfdd1fea0f7c80042ab97be26ea04fc09f055517de0b190ba86f718742fb42ab86f60aaa4f3c69709ca3434339867b1395276e29984ac939b405c25549cb9f2202fa254c85909511b9e65386e71d1a109479749b99a96279c2d0499d933a0d2c1a989ca933b2b2c1a7899293230d241a289a092ef144427c895292bb256c497c1a9125e0c8456c41a9863e06a24adc97118260c7458e494da022095249fc31f161524f679e8b0a923b475c70d81a11c11069e0d38f19033e3c4a0d3c1a703423cfa48ccd791921)) (q (ReplayFast.packedGroup 6 0xd34526474994ba0d1c5cb40458e921e4c47182230bb64564687861320a2011400f81d70a9e0a7c0ba91ce91c71e4c11187490f2607f42ed91591a1e184c23c85db23e20c0c184852301da48b46a786cf048e29523a4c5db03fa1e4c17885e30e92205e2ff90151a1d1d262f1879303fa02543a48a3906aa26d23a4c5050bb6088c8ac83ab02bb205c18440c38446030a022c15d1baa01143a448af81f200023c9c69d115e07f404a85e30f2522be0fe85e3012a161c2ed88af170e28e43028f0f16e922be1d583af24de2d423c9c7930969215669e8b068f270d4451c44b5944a0d1c5634473896a11cc1aa899e83fb003c8a9879303fa02541118da483fb454c11181fc8fab0c7c6e947d3966e0c7c55641fd800602548a9820520960eac30685db0a0a1e8c30c81fc8f47194c1208651089a174a3c9cca9012a454c3c98223000608d65ab8b23155628bc4d48b5d02c6181411a47939952412c82c861922a6088c28282050756000c04a81fc8eb30d541a8898e83fb07f433f875883fb2cb400481fd13651d663c986050eb11e4e3d18a288eb31d643c987a3942225d40fec2e103f91e4e1a382650f0e198c5b14759954a28a43ac8351102900e601c819c8eef0ed49374769915e00221f3c85507cd1236246830e8ba3184c5394099877249ba04ac099012a176c7ac8d470bc61e4a2a1c2230ba105ae2ed865702d6129204cc5e3013111ce178835109690266190809882e30d4c92f416b890e02fe244879c81332bd43b480950a86178457a8095017e325c63680990772470c618860302d60d145e2416b89f20bc433f8473077230c41d5816b01ca14ec0e9888b033a3234032920482d70ee42ed816b23c20b543a0817082d7281c61883ab196e2a6c664806907be118c76085191919026604a8af518da13e405f867f0f46089410a9017013205ac6c6409993c602620b5c7a3043e2a6c503816b0c26222c6188c8d0eee15243e58ca482d71e8c10a8225202e176c048921102d61e723d1c5db0b3e168c33b85890b161aa442c84aa8ed302fc04a883f0a8717844b442f385ba1e8a05fc5e3012a02fc57a88e2817f178c190809515ea1da41a8834506960bcc05f854285e702542f089691536221460540bf8ed2025457a80bf0bb640640bf8615043e477c2d18581075617843438c6d08fa0bcc19a4769812a2bd405f87d31256178404a868718da11f42788095192e1da461883af0fa91da604a85db0a6a184c3b483e70fc2477a3b4c47d09e223d43c385810ed11f4e57a80950fa624ae2f08c5091eb19fc79c47d395ea178404a80bf20321a1c2ed8c6d191a152458985ff07ce087c2d183ab0fa60f7c83140bf8bc602fa3c9c5e1162902fe04a80bf0f26238e2f08f591629232616a854e817f178c04a80bf0f26178458d48558c02182454c482392da1814471476394420d1c561473f86a20d1452446df86aa20520bfc351068a293205fc17f042a08941118113012a1e4c2ed86df0a2e1de44f380bf0b361cfc41140bfa12a0e5c05f46df812a1e4c36f86130ec51b7e04a817f043e088c08987930bb61b7c1d588550b351b7e2f185e1191a2c546288c81192e2a6c285847f06a2488a0bfc1130d2e176c0bf86a50c261c8c46485170ef2167c8a486df00b21ca490888ed872e279a464c17f0c2602543c987638bc617843b18d7519191d8e2f08c8d18a230c48b88c8082ff23240bf876301ae29ca464c5db0b3a044c42ad2630cf20d648cb85e3012a1e4c33f84732166213c2f08b15192e2f149158a9a9047178c239c5e108e51e4e34b85db047a0f443c9479d844a08540134773a02e051a084c109041d1cfe354873383b220721cecd0f0d520e742bd46df8a2e044c6c0815703aa18d232cc6151d59195e2cf85a30cee41522e8c5db0b3e12ec254c5890b16129a239cd8d16290f9e64b860515350e7622c81368177142c05d438d9b4e0e720a3c859167102560a38003012a18342ed86570ca22154299845d1a71089e00d83bf0292176c048859b0cee19c43358226828f000c30685db116602540018af50cae47641c6845b08e6176c3068659049a09042548225010205fc42a85d119fa414431a8c770622176c8ec811908b6051c8ec845d08b615ec8cf800307cd17462ed866b0e6e1dc428f86ce871b1a5c23985db0c1a025432b8659049a47640018af509520894040817f10aa37441cd845b08ba36446b3817301f20e32239c0950bb611cc23a880e88e718342ed809500062bd4254817f10aa195c23985d106ce49922e8c0030bb618342d190510232476422d8fa3007e17440a3c1470d9d17462ed860d0b46476422d8fa3007e18d465b905102e60f9e2f085d11a160f9c1ef8d031c0511ce04a91d900062bd42ed860d08ba12a42ce85a308b63e8c01f866b02fe18d465b88551ba20e6c2398d910e7e0e360ed867f11d6110c685838d07ce0f7c701465788ea0252259c58715a112a62ed8c1a88e7183460d85550e650e76476832315990e3636f88c918460e320b8c21f04b90256306809502e205fe2ed904f05ca088c819859d060e16242538dd482e305c457a88550bc22edc0bf430f8d2e1dca0bfc5e1189d05c630685db02fe024493492110006413c0b8417f95ea025442a800302fe176c172839c82ff1784187831f0f3a2bb456f899b1616) (q (ReplayFast.packedGroup 6 0x26620c4c465202504667ac82f315a204645fb8189001e2f0c5d28347034314142858a70831304645688189034247c40e990a503a647c411089cf0baa090414141a195a2249c17986a1008a003c4e28a7f138d062608c8ad117ee062417180e303a62f0c28d804d02a9062608c822105e6273c2c68bf7008a003c4d588f70d3e201420a85e723020a6c3ed41199eb20464275800f15a20bcc0c491d512820d541a3875d0a0a26f20c4c11909d606242c381a10bce46020d0c223197a1f6c52683bf0ec90626568811909d6003c1798a290eba441a08ccf5915a2046406d8023165a0624349848b079e47243f185228313003c568811901b6009413b8b2d06d60bcc0228af50a3e179c7d08f35044605dc17883091f020a140f482090e4a0cb41988f51031206347b28ed50256068401981c8965b2b1408cc1191657179c2c3822323022c6e3ed8049040d23de58d834911ed2c6e4de834712f926ae3458a3106aa26aa08ccf5904460464242869306060c2417384a7079e1d5c589c4a115991d963498757079e1d9257acfff1b72046a08ccaf50d2a0b9411e9071062e037c08c4af585e6003c51449c595ea0d541a389c4945328a41aa8347134528a6514834912e92bd65258349130d2b7e0788d3095b3161c93f4ac581e22b1488f82231edd2b5e282851112492b4611182f3001e1c8c3cd4acd8bce456254dc32311f929ce0788ac5236127064d2835514551fce58f83491349163e288858e8187179c061462b8c26167224dc51109f22542179c00f05e50e76020803b072a0952179c0450bce161c111918122a6343c1d585ff0c263d641798d05213a2704184867b018a37541cb8d890c320e7409b836919620e0c86b8385057e355461e862a873b179c6c48619018a343c35485ff22a6011424d813708a215dc0a6839c8c5719fc19c87f31535126e33f8339225a20543688a9b0c7e29cc59a42f38bce088c68786a50bfe161c8c0804505e61f6c84e89c1016a012424d922d076e362409b820708a221244a085ce85e7179c11191530b0e4604184804905e5126e90e862b004d10ee33e843b09363752493c369171d163e27c892683fb163c0fe4ac7808a173a561c5050a22251a54dc67f10321dec3d4866109262d7a548c4eb220e346c2664a7fa1fe355a3b2d22d205912e633d8765097129ce1628a2e94b3129c815830889730b9c25384b9243929567d087071f1d231630e87ef104a231431f49cfa43a273a526c67b09122926243902c946b0d1c1a88ac69427087c16a825c896b301452c909082ff05fc25a4a0788ba431a4e3ca07138e0d1c4c44a0786920d545264219843203da4e7c9ef004240b214ec29d00f9263e241854d13bd25ce0ec8d5c8d3b487481642218442273a287c69d12e60d1c4c745098a121404287890294032ac42808aaa93ff033c77049e398be12424e9cd9306a60d2c4e9489382b602c40ac421d80e20872446c8931119084600e82111e9d089e34482268a1324242848b5885970b2c2a28d689387270c4c283491491270e1aa8347138526c659e831f1565267e16d896984ba350c12d47398e721f0c18248f591ea0d1c1a28a1091eb28a41a88aa481b7036c3fa48b38cf60ba48e447f586060c24076921c8f371e6c1a6834314511e6e58f834714551e36941878d1ed2285207bc2e701ed1d2600f80788d3b0d541a48a12828f37fc5084045828e01142f185e1012a2e0a0a3c1470bb627fa331ce2504360b5c7f642278d162d9a0a3c0450d3a17842f18045012a2e0c0018749008a198c3cd860d0a66089c2ed80910bc202548279017028e0c8448544e78c1a11dc1dc840d09ce433c8a8479b8bc2198c022879b0c1a178404a867f13622de45c08a350c0a0dd41908633121631ec5a6846300d210a42048b708f5b04443bc4663808a02542f185e11706198c02280950bb60b5c10f8fed08611d262ed86118c2222ca34ec5e10e91198e34e85e1008a1eb439f86628f5b17840228749812a2aca331c7490cc51e6e39f87628e9317842f18045012a2e0c190890b22aa0c7c59e4663808a17842f180950bb619fc5958b5b170626c45c08a3504ca1834067831f0c0a20e43d68b3d0b82198c63f87f4808b003c02245438a860d341a58a248a8729741a88ad8856f335c5a04045808a0adc2c382230a860efc1db9207243a129c315c23b04ea080a15bc62b0f36011404a85e30c561d2415b85f910651d263158045056e222c471879a8e5b161c04c42b7801e176c0228587013218ac2f1867f056e0fbc27c851107ea142c633872d12c90ade31585e3012a2df415b85db008a161c04c862b0bc61d244b488f504463dbc2a149698bc618ac15b8095106524ae11191f091eb178c04a867f14722d045a889b50382234a15bc045056e238e2a187db102f42743d1c3b705ce129a15bc2b70f451e6e2f1879a8f47178c315879b812a1e4e55b8321121d1cb654a8c2d20de332450042b7808a2fdc31585db008a161c04c85e3012a1cb429d906f01ca074c0ce82b7032d1cb6534867f08e6455c6e38b8714722adc4da8b2f0e5a058c5ba46b79a6a1e6c72183eb1c9918ae8a9860d0bb618ac3d141fd894e0c120aec6870d6d0116007804503fa178c04a8b5e808b1e4c11180450bb607f43c982f10bc6205c2829159075605743a4c7490686) (ReplayFast.packedGroup 6 0xdbc34584f1121506e60ff829b154d051e04681a50bf206940468491008a19fc1dd8c790c6e051c3f7836f124a06e441946378bfe211a25cc60114610eee0d2808d0a320eec25c89bd0922270402287d30d16223a25cc1a5011a12444e080450fa613e43cd4491a0de230a138cb3513522c8c5ab816304e107162788ad1145105c659a84f1166d051e0b8835681a334b438780d901d21cda046c08d034a051c25c913509220694046814709b2071402284f70ef603443448ad116f113de09d90ee81a3184c068877b0756198408080c5044618da248c1a5011a051c26c81c509720114517912d0c0a26943bd4147811a0114248826f15ce369427b879b116a18140a348b58ef6034434483ab1362161c2f3926e8f370b5c00788331362180486444f784de1e3416b800f106626c46c78469123e02e2248c08d034a011463c849104de1f4c34584f70ef61814300883305ae051a248c3b913821e340d6c73b089617f2046c08d226a06b404680450cfe1e6c45a89bd06ea1dec323866114022d645a58b3309212806022808d035a1e6c45a89bd0ef61a245008b3315a22d32599c0450ef60ebc4d248b5808a02340d6879b0452338c18483ab018a2ccc5ac88b516952cce67183ab034a2804300860302762d42500c0450ef603444d2cad1226d1e6e1378ffb1b4a180c1d780d0835b06940d681c58fe649b43cd41ad811a01143c681c5134a3fec00781ad13621fc44038cd0934b0714500850106962cd20e2cb3b06962ac20b8c1c5133a2a9c0b889a4811b0694022808d17ee2cca59ccad1044d2cce1378ffb0c06142c2e741ad85ae003c4198a4d136102360d28045138241bc072879b16ca000c0468615035a003c10f81e8938325041e18975838a2a9c1a989a48fe725d43f94941928227020d6c68706962ab455884f70a9206b401b44b981d612e2597c5010acd10c6307843090bb14143ba466d9256069226cc229060e039c06b866d076a2172183c2290c2e0c1c26c867922851366114830709b219e468f4ac188d2202c36884b68863145c29a8477158237f216bc00f043e0b5c21885eb1fd9211e42385f28de72f9c5ed86f317f92c7e3f78924908f0edc20b884715f70d940144ae784de14046d24a9b8f1a1dea538cbcf1a7a2f4a528c50509f22b9a515c4f9188126be28584f918c5268e3028a24843b18342f5821d1f45249630e817a8777184c1dc91dd1a220eea408c5830cb506e630685eb209e49a40488772827706e4111867917f1023609d8229011a204475c83bf2439242e691915c91ff0c34815876491e3187444448c38a6e07540728519225106966b281a511e2230c2828902918723c447f81a509d619fc49281ab1202230c45f834f20d62b444858c23120d249647891f5034923c628881a4918713ac539906a918313e4499487389f2230a25cc4b90609217690e83028e2f0f3c1ccc52323910ade4608717124903be07780dd0e6d0a462fe8399009d06960d28d64850b003c10f86150f7d06960228a71050a0694877906b15a20adc4e090c91679069653881a5050a198c022867f20d62b4442e8291128227c4402485d8cfe27045998b3d24be201466846638c1a18f62f588f108ae2e5215bc9410cc50a1631e885c83d32cf45a08d8f0c02186c3ba880b04be1b4465982a2838b0d3c1a5898c834b29c4022867f03be06948358ad103d20a444a08805038a0a1411184a90a4621cc2f58f64850b25044de866283d328ac4e08b3d0c0a43220e2c1e913460a1447f41a594e201148358ad10c7a0694148880d0cce07141a782b70cc5071645f89af038a26d20d2c21b04f62d0459e86010d12363c405880d14a21b4433384a903490a46668829094e301148358ad100062a6c6658803203629c457d8b1f058a20d258fc1611aad2bee57d8b2e94e328ac5a08b3d14e22c7a54dc00310bb41ac568804504f61a1c665880b10061b4480d885d15360d0c5b58afb97060d6c6d9485d90ba217c0e18b4090e743bc331c77b06461a2448541a591fe217442f8b4116760694599463da0d62b4433142918646242a0ffc34b069a28420e1c6010c3a20d46ab8a6b10e618f20d2c29108ce07fc93b81a50c8a0ac40e14a5d8c0a180452e42b78c020ada528c69f10161b4440284151672338c1d58afb092d1a76111808d077e0edc65e869c9197180c528438f91960e3c4a34b7188ca10b25b5c6010ef52d9e5d68a8c96732f845f38be3165b11a425b4a7f8c26402a50ac60317b5235646a8321142929c61328774949b186c0ff41c3838642aa331c5eb0cc528c63018b5094532dac5b386e5146127c61ab89bd8c0a180c51649ab8bd645424d1c1e906ae06ec30288d092eb0d3c1a189a292830d3c1a689748393379c0e449278c0a49323e2c61b02f51efe15182a9202240723a2ca6909531c3c2548d2c83d307a44d2408d997a19b404e86790119139e3a284e68c2317ac30841718d0605c23bbc51913e11d9618687c48eb30d1c3ac46b5805e3512350c6a722d50c362c48776809b0c3402640d18a02034215cc6971969014602882b88cb7178435a446f8cb611ba0b4c60102d10cc633f8c348173180405c42c9a49e494204dc09b05910cb64d88b848343068490d42f38d221efa0e2c1c51b550a6e1a88a2a850b06f459d41e9935e071445f41c9973e)))) (q (q (ReplayFast.packedGroup 6 0x15c4a8896f103646ea08cc7950f79040614d8049097232c40ec88851012031428e82230e460c0c12c82e7138a08fc08c8c7318ae2a7c080451d987e31cc2778c5689730a6c024849104461c8c181830904ba096417380c505aa08fc08c8a0d18e6315c5e58a9f09710a6e02485db04461c8c18186750cb2472c14d851d0f0a1f3e53488b48e731f3c408451d84460c2432c8207003e2c6c28e8b2b122a0f4c3098479036d19661118309018a1c8c2ed80490442273c32c8973110a13ac4e2837f0e7119661118221139e0c2406285db009212441bf8659138a1ce232cc2d50cb122d64478b88869f01141a7405780ae2ba2447c9c50b9d206e4b6860911c11ce653485cf18e6315c080c47d02011c0e6df81568dbf243420d8b4e8d6f283462b8a9f0dbe2a8212bc349131d012612b804904331bc435b404d878211e41cb86ce8093013412b84cd0432046411187db1eb2081c02489150c26484c02283cd8cfe332c402880b0da20f32195ccf7150509ce4028415100e125c47b881884af0134139832b0e060c0c39182e702321cbc11f82568e5f1c0c1848723029e0484022836b05e2091c16a827514aa2f0c61e4703824201141b582f1049a090c64f8c3d0a36086c0f98a54865709cc19584f18612052c91c432b84a209ce111830901ce0134022867f04e6076461e832b0232273c665880510161b441bf8383079b0afc16a8a6906ae270c4e3861b0c7d0dfe30983b512290cae139822306060b9c391804d06fe0464909427384461c8c5e18723111d0136026822306060c2433c8273040e01242cf427384460c241818679009a039c2cf8bd5245a1aa43098273029e052c195881b13d10cae23c8c3d0aae45044fb4273861209cc0ec814d08f21b3a139c723164102ae1e68d4e80af2bd417284f0809b176c11183030e460c2416f804d040e147c2668af500762cac02b862d0f123cdc0968e6280af25c44aa894912d61a4423e83c70d02160c30d85ae809b088c391830305ce0c242f3804d0712052c909404d86d60bc4090832b0eaa0e4c110830305ce0c24129824905aa09cc03c804d029a076461e872e809b0dac17881210656101c36e86c10e361d541c98303116a15646588739009a02ac02b871f005e3a547538ea90e063a2245acc3d0a361cbe3c4862d1f06398c397802f0419223e28d8d5c8cb30c2407384d900f619621a0c35506811c4651f8a6312f6298438888d6908f38ac71683d51c51204671a8e3107aa38ca404c305009a054a3e7c7cf07da0f847c447cf8f9e3e323f3cdf11bee0f546f9408b9c6a38740458e368d6f0c2401d8206858f395c0978e1281131adc163405786561d4c20390d50dba351402b871f01123a746a68e9e8f3704b43cd8e0e8b6f16dc707408b811638f23cdc3ed07b63caa0e7c32b080e1b746a2871f0fcd02ae48e832b0ea643c43cd80ab0126073a3f9c04900960c22055cdeb015637b23f3cea307c23a823cdce0b0156386a372c6f100b603cc18446bd8c3a1db2336c5970aea0e241278cbd060619ec33c82e714b20ea622583a88c7718ec28684f512a918ee4b384fb18d118de1dc84788577453c15d458d8cf20ea20fec6790b1a07f2280c26516c50aee633854d057513de8c1864489e30c0c1828047206d12e623e84b882032fdc0808c5689730d240804491892213fc2778c64892332ec624446f88ca0ebc76e4431953e13640c543c382962afa1bcc5990f460c0a1a7cc9d0bbe238c5958c9885af11641d4429b85aa202410d839d040d04ee300813a84e31cdc9088cce808734b41dc85390c26112402189cd24aa01e20e2c6890d162fba0d2c68b102104ee237877a811b07140468271167e07a44d9834f034a011433f813b169e136451b866315a22e1c5c086090c3e45d209dc1c504e2023459f81e913660d3c0d285f902762b445ae8b871702141435e4271811a2cfc0f489b3069e0694022867f16f609c40e284d9146e04ec5c382c508d218243ef4271811a2cfc0f489b316f606945a781c5038209c451b834f0cfe142c4694271808a0f0c5ae850104e233440078b8084e32034333920a83d302340d2892b2379071604691bc83730dc431f41478c3a1f9a046c1c5034a011433f808d037207a426c894121de0d5c0a341e983720234022867f03d225044f881478fde201466581c5028e011456881ff0a0a2cd451786e516b507fe2828b5e83d3071425c81b9011a051c33f822919c60c2418183ab0fe6031416f91571b8e09c42828814837319b4046c1c5028e011404681b921de36940b8c5050b9d02360a38045011a25d46d285050f3502360b88615038a02340d28517028e01140ea8da510661414007821f0c3a1e6c31681e906f23d9a0e2c1a50276069404681710006145c0a3804505ae10c47528da506de464c2f584090a0a3fba0b8c1ff028e0694022867f05362ce4248894109ee18dc1ab877b0fde05c40e284f08c6f069409d81fe892307fc59c829b028e0694022867f0452136467183090756452406280e70fe6124425c83750ef6191c61d925909e313e45aa449180f618ea14dc66d03ff051c046804503fe1f4c6d2868b09e20a6c4ba879b0cc60eea14dc1471b4a1f4c23e84f10d1602340d281ff008a075414d81b900060eee877877a8537225c0628a8683ff051c02287d31b4a) (q (ReplayFast.packedGroup 6 0x79e2348b50832b0654017804d158a074c291814b213a19bc4e88459116506561c4804d01b6007c011802f205e084c47f81e701c647c40a9829d0329079e0268ac5005e079c1ed42138fb6013406d8589004600bc56280e30a46093c84e837f0cde22cc10685a102ea331a0f3c0230d261c5a026c2130099022e0988d62809b3d64045802f009a079c64f838902961e3c30685730ae215a432a845b09c1079e16d804c81271e6c049404d8446022c01781e705aa01320f3c3030cde19ec1848389043204c40f38d62809b0134184909f0606022c337867b005e32c41c281311ac60f442268453041a11641e689d10bb613ac24884410f9d022e04582138cea4272045cf590115050e1ff86ed1391022e045814305c9079e0f380470602084c07b85bd0b8e096a0f3c25d0b860952045c1e7011611341398309060a433c174820d08820e7c81542738116079c16a909f0446114c181820d18b5079e0f3808b213a00bc33d866f05d20e6411081fd939e088c1bf41e78116088c25441438186022e7ac808b0286088c0178309060619ec33782e703ce039c1e589ee83cf148c22c81cfa1a2138a0a1c223005e12145fb81fd0116114c14b82d500fe0afc0f3847906d60c0c1e68679041a176c19284eb09a21d141e1867f0d0e332c402880b0da2050c4e3877a82871914234846504fe20845d0408b83fa0f6c1bc81fd052e0b5403f81e7005e176c1278249060640bc33782e922120e641f883ab005e0c0c33782e907320c240a1845d0f86048414d80c506d60bc40268a6908f209cc3c483270116073c0158ed084e744d433f827319950fc6184902f060619bc0a182e701ce27bc33c8455208d050e0a184e886f307f414b837907b7088c1e6c30304b20b9c11f4379805e12145fb824f06120c0c1bc80f30cde19e490e834f8236411a0fec02f069e0f3c0fe82230612375456641fd83fa49fc17482e714b10d3e1a785e7044600bc3498309060619ec1748399026e0da486b84de869f0a5c01781fd24fe0ba41738a59003e0d3c120824f0cb90d3e01781fd24fe1a4c5fb88b316260c22193d0051872118c64a42e58446086214dd039026213920a1c14309bd0a5e3ed909d05ce0c0412a823f213a0c042f3825c83cf0b6c0f3420d8fe648b20f3c02f07120834655872320e212c41728113029a079a106c1dd071107c6302877a83cf1a5c18b81f113ce09148d9414b826236e408b412995be449c14b411ba206008c20b4035806a052c1fd83ef07ea391a024c11b00920f6c1f68fb482373ec471c83e11f5d04061068e1681ef35bc489802681db483477a8ef2806b052c01a83f107d2396a01ace4b07ee3f3a017c0ed005e00d4184824d0712074c37840ed805e00d407180ed00b501363918368805f00bc01a804d0fae0a6c28f89e506d101360f3851a805f00d407b802f076a036a017c0f7006a29cc01783270eba1fcc026402f81ee00d40178599076a1fd2017c035069e1d7405580f70fe60c9c23c8a730b2e166482883c10e460c2408d8397079a0a5c0bb836b020201ec72b8f31005e04a444c8f62879b03dc01a8a73069e1c8c828811b06121d740558297113207da07bc0f7006a088c2cf84bb0b1616244e540f7806a0d3c7ac80350b720f344bc8c3d052e1c8401a80db003e009457a85b9079a25e461e85db064e06dc22982230bce2454909829f057e03dc20d86df078620d45a843cd806a1d7401a85b9187a0a5c193872108f10d3e07191ee8297052c1a783eb07da39821a7ce5707e63fda193c00300690a6e0e980e30535083679983ed1e51012671d83d51c7900d60248bf70dca00d207bc55700f6252c7fa407b81ee25942328934806b0124111830306121e8c25c8457041a01ec111872300920c24079830305ce0c9c12a834f0972114c29986750d56096432685db00f219ec07f84eb0bfe09dc33c866f17ee2bd417885d90952114c1b58035079a223a25cc34f064e088c12a820d009214cc18186750d56096432685db00f60c2407980790cf603fc275872317ee2bd42f384410dbe124622083cd078711045a9841b12210d3e1938223041a012429983030cea1aac12c867b01fe1134336432784460c0c33c8723195609242cf420d8092088c18183090f46088c18186790cf601241068325894a1aa42d0420d8092079e5fb8520812734ac19285b6806b1ce404988470fce079c01a820d0e4a101c1934325825634a470840938e721e6c049407b809208a430a830305ce4594181830901e619e4387807a81ef118c23489388157441c31d40498092088c05587a1208a0c22055c0ab044603dc391804905b609742f4921282973f4c7e683f91c9104067178f7707c23dca055c0490156052c12683c3070641c41b440ab820201244fe80ab06024272055c29b03b2146c055429b90120e120a5c30902961e8210cc30305ce484a080c5eb009102ae838870281271c1c19284070dba1c7c75783ed1d61015e04990d88093015c10c805700920dac17881210156147464f824d06060c24050824705d203140a78253110a295439785d102021ada055c057024201241b582f10922146c14d822104460c0c18482e70296273c55a82770712091c39780ab14aa32742ef8c988537015c12884f08203315c1d78c3680af012414d810123962ad44e2851f069e) (ReplayFast.packedGroup 6 0x22f2171c2e308ca19fc30e8b9285c713e4232867f06722da451b89b30a9617cc1d58edc85bf142c5a541838a16060c4c183511331060e1aa818285af00241a982d685630ac433f83390a96170416f84090bde0b8c56683ab23090b8e2858b7885bf142c5b742b18a162dea015ca6900660114015827f88e6173a015c02b14d200cc022827f1996269c4028a6905be448213fc08d06d600cc0228ccb10161b44158827f0b9e2c1416bd0bf00110ac64029121051b200c80d880b0da20d541a9884310820b8a0c1c353143d00ae022803300561a1c2398a690ef5014e215840916e900ae534808d06d600cc02282d720162b341d58ccb0d0e201440588030d8a14a4368901b2242060c01582df13260d444bd402b9112119421685f50c8a100c146802b00a60ac4377835305c7070c00442d7811a0114019836b14d2332c40586d10b5620143ee86870ef60b8c16b8aef05ca0b9c1a8897f130a0bcc4c342e780121e7c4cd42e586aa0d4c004879f14410b8e4d382df86aa0d4c50b42d78d3e202c3688529100a1b14444846508061914216802b05620a343778353001212dc51042978a1646a2139c207052e33dc13942cb97be0c7c528429d973633dc5ce427384e6307a14dc505040d0a5e304849719ee25fc0678a1a850f31441e38c4084e7081c305832a8453332c36981918ef6064453a8d3d14c6180c54542238a0a29d2110c2cb0c3e0aea10dcc1900d229e210cc8230c02206a109ca570c0a300a0b9c081003605ca107c5150fd10836608860514bd068e8218c568023068c00842098c3610240b44207840e305c3058a76840f18243038a60839728e43058b50831b186c0de818c837701a4614419f8d7e41020c8ca750c16181469e8c24827304e45368607154506363fb927682c3191c5d640c38c12030a0a7d0250929052e62183c718a500ce7ac80328273182c3048c3882130904122865281e7141451540f191ba2eb446c40db926203cc4ec40c3869a45d2049c5eb1f45022e2758727015500ee22584468067088c019814f0a6e48fc01980db004a030c3168033005e07a41b2814f0ab248d43c48ac5044624ac18483030cf60b7c337803b06ca07a491a802504ee06ec6db80930116141c28f8fc48077088c7b88309125605dc30a803b22ca39040c681911e8a3d740cf81390395022e0f4923506ca36dc012853704ee024c0dd85071f8a03c47ae808b208a15d41cb810881e304ac09c8f211c8205b4922814b0331030e84e8033125600cc06d87db0bce19e406183972301030e01980f10bce0b9c104802f24e607a413c845108ae48d410380c3001e133428f82dd227a0582104d09d029e00cc104803301b61a4c33d85e705d210d41e78a068413038c28b8530829f00cc06d80330006053a0fecd7718a9053e0a783a3072e07f48c041f7a1ce344a0a7c1fd005e0d9401981e9029e07dc939909c83fb053c01985e703f9081e33d858c83fb00bc0f4836503ef48d43c48ac51256148c8938fc4800b0824002820e829f116c017836508ae00a40198721006624ac0198003029d05861b281611f4e3af41408f9682c30d940b08fbb1f7a3f0c75e841f14cd053e019814f14e6449c23c803b005e0d940fb81db811a48d20a7c033158a148a09bce5907f233ec7284049826e415c0248fcf07ba3f2a09bc9f9140a3f341ef8fc880930fa41eb8fd88067012401982210436136430a9257106e0b9c13c41099c823ecc1f68fbe81cf1d044a640338066088c2f589fc8067012411081fd009200cc2fc802f0e1a0d94110808104460c24181866f05ce02342188277246a039c31687891b6e3afc7cc8f7122ae0a1c80d89bf1539039e56685e7201637541cb86a91b1204dc22882dd24f615da06bc23f04b100ce11183030cf22fe4019830305ce012418480e703b600bc1b28207246a2e2c13b80d706fe27ba06bc479010240147b68fbd1d763e5414381a080670c0c33c8bf90065024e0498a7880670124184814d029e0c0c17380e701ae00bc1b282f1040e48d45c5827700660dfc013403388f202048028f571eda3aec7ca8e3d0d6a00cc1438108840f00bc04641db97ee01220ddc96f124225c444e88e481e706f40dd8c0681bf323c2a48c6e809300ec024409398ae08045d54049805e076c3ed8049005e0d94111820716363d0c566862d011a48d43c48f5d1c8204e448840498092024c06f87830609037e04980490a66037c0798817094907de7de8e3f07c23eda079c67b1491024e3ed802f03b60124250849901e6037c29982230e6e0c0c90e80930af6115416b4093889a0ea2024c0490fb600ec017808d03be43440fb89108093148c3ed82230092024c18140498446012418484a11355065678e812b1ead0126111830906060124049c6790cf61e8c192404980760c2425083030cf619bc1738cbd14b219e4079802f0e1e229c23c8521012602340ef8049073e0f0a049c4d1069d01261b2804901261ed20c9c68d097d04a63168083049e09340f5404d88ce1f7a01dc6f100b600ec184402f809a00bc84e82230fb640bc3378679208a1ba40a7814109ca083491c859e822f06441c4404d9eb20134094802f0eba145c06d80230916427408b855507963482094c02f009a064c33a82e3060a03c42918128832701340ca82290c2a0c2435581931641))) (q (ReplayFast.packedGroup 6 0xd6402280930bd600fc12c88f902ae054c2ba91d90c32426205cc19117f1028e00a8033005601140518183017244c406042019ba2173a0c1c2cb01831a1c5348dd10ef502e628b85550181028e4d58015006637440158045075618d48a49051017229a4051811305660e7c27585ce817302e40198635002a00ac3068093007e07841ed40b9a0a2452401986350756005401580450172028c089851705660e7a077c1130a2e055a05cc3ab002a00cc6e8802b008a2fe433886790cd616240c885910e520f4c343803f08ea1b3c275822881470b2c343869f100a10546e882730ef5022e33b80ef223d00de2c18500802b028c16a803709d6028c00a80030eba00ac0228a6904ea02e429d828d220e022c3e383bf076e037490891ff04ce1cdc88086a50df102e605d86e3224e074c429401581460b54051803709d600ac01980b90446060c1008221220e0b2421183a90d4e0b5c00a83590732142c2888d7912c50b5e242830f04cd0b2616d80a284cf0efc1db8270844300dc11182010066060c05c80a309d600ac16d842308f218b441f855704420d6413380158cae092432f80150649099e8e190cd08bd088e05c80a3057e00dc275802b0066011433f853311160b9c16d8a6907520a148f289768173028c15f80370066011411182d70172251408b82db158502e6019803705ae088c05182bf008a02e4371811705b602ea05cc0370446028c275802b006601140ec80b9187e0b6c42980f2822f187421940b983b206440ff8d810c6a094c2cf40a3806e13ac01980a3017214ec133861505520b241829107022e1f1a182c61505460f3c19542c98a7603940e982c9032d099e29d803709d600ac146854f220e022c3e383bf076e037413886a52486016c133428d81ca074c907830481730a34051803709d600ac019834f0172441c1d486d9071102e60198037069e0b9c051802b0cfe0f0c8e982850c163b4c13b897706ae1fbc232851109f2126c05c894e869f028c01b802b0066327c0c18201107e3b4c13b8dbb044108062858a6481470d3c01b80a30a9e14b489340a3806e088c01580330cfe0b5c76982770c5a0f443719127187a44bc0d08ba5017611e41c5812102260b84132861d0d5e09d410091eb1f3a3c6c7c9829306be0d8405190f687a33b4c01b867f193e251456186870c3a36ec59343058a76401a035cbaf10fd00de03582d50056108c1e8800314d200cc0228305000629a434380370b9d0de60eb8537198900de3eb835903ae1a7c01b909910161504368884908c225641bc8a3521f90f7e83d8cca87a301ac16a8033074601141e883dd94d2173a1edc15b19d6054a1e8c2db00d50f3e29d81d7193e1d7413c80fb0dee065a035c02b04ee01aa1d1c50f0eb20d4c48b42778bce451207bc0f7004e19ec1e784e880d701ac13b853b0746185415182a9216609540b680e503a6446c0cb43a384ee000c2a78a6907450f36227840e875312143e38b9107510f0e5dc8709090a144c1d4c30f01e901ae035834f8c2a0d3c151406b84ee000c534806b074700cc02283058cfe332c402880b0da20d5c182817e828b051412a427784ee0a3630a82a3055242cc3a0825484ef0114019828d04ed097612e8fa3007e168a13bca6904ed0e7e0898157236a00fc917428d8c1a3fc2035c54f0066011403585ff0c1a185413bcac7051a11ca035c06b0b42162c13b828b84f20a8a13bc06b193e01fc92185a10b1609dc338803301f21aac1c481b30ae215cc145928501da1c420c8c1130a2e1de2035c54f03221854035419180660eac022819083ff076428b811302a906463438ccb100a10540c881ff0a1d0e6633f8bb484431a1c33f8b27044244920a2c14507010b8e2888872850b144446041e98d2e13543fe406ba4660aa2015c02b03d201ac30a802b001e0b5429687be85070b5414281d3050501ae0158033008a0b8c1cc806b11ea30542e7439985c644d401988f5182a2b1a035c06b16ca41bc28590da870b0a5c837850b11e50b8e01587e303d1072e17181ca86ff2f145dd8bbf0c4646b21bcc009068a2f221a7c27922923442182c305068a0d44920873f1496293451f43058012023c1828a4d0ec5020e16a8082869b0eac56642e9960e2b8c57882e900110cae29d809d01de35fa184c85515e10c1650b834715790ba680f86311759023e0478a1e85630ac4512860b15c50b8e304860714590b7e50e8355132d07fe0ff835306a234f44c042d78a0a07fa158c6070c12285a146c2d707060d646ab402b811a00ac30a8da1109e003c16a80e684ff2bc45d68b0680570234769802a83ff0ac41a9835112f900ae13f802b03fe09fc534802b008a0a3416f867f0a0a0d5c5a28b1f16b90b7e1a983510a0a25f2146c27f14d200ac0468033008a0024343828d0a0a0ac650c835513290a3633f8357118909fe5348033008a09fc0468a6906d600cc0228ac705ae0a341a9835112f61a1c478428d8d0e1a7c158828d13250ac647882d680570234769802a80a7142c5be402b80660ac40158b5108e629a433f83390a962e1c4da8a3916ea014c034840907d210a2158c02b14d20234019804505c60b7c019802b008a023453482e303060ac2171c2e905c62d3c27c867f06ae20945a3876114d50ba644582e78a220b96172835306a222ea172c8cf06aa) (q (ReplayFast.packedGroup 6 0xd4c869436d89da0fa41b68870897f0d2c1fb422f86b208ba01dc03b08f10e861c883a089770d0c1a28ada8973262c06488e485db0bb436144b786ae328c4128c951af6323a258ca9711ca06f44c544a98aae450423c8327015614847fa449b8066144c3ae83c289331fbc412835e89231b2417944878b622e62228caff12aa0c745fa444f92d6303418e8b1688971694603444799aa002221ac8e5144e0c7452f4433929246dc5f444318066145c3ae81fe885b13bc19a44298aa6215a20fd23b15e50bee1a882fb153a2a5c5428aa30c3e2132207c99115920d4c4e44347881e289c1a38ac8881f0d441a28a4e880711f45f24385870a2cb21ffc47d1dda1e421fbc68d0c3e0ce42ae8b2687e3187c5c9433588fa1a4419a43ed8a9228f43a5435f8c3e0d7a1f4c68f0a9245dc6da43e196220d2c60343d199361ae464443cf981a0d2c58b43b397d20d2c579439d98260d2c58e4395896e0e168b082f286f3062460e436189fe11f42a4907686bf06e4689415f96222b6c57f815f15910d3e3ae806b08e221242aa851e869314441c2433d847a3952187c4eb0a6a1cca146ca99152645b454040e5851a0ecc01080e503a614ec0ba819685d70bac18742e99ae6002201cc53303aa039401c8776845f08bc8ce42299882312c2a4874b0ed6158a0d4c1a905d102ce03b853d112e06640599248830b49242244181868a0d5a035c37900d605d202bc38b0d5e1a8c0b1822903020cf40c281b106be015a191c35313650b7e16f835305be0d444c0430f8472465a184c5f119950ba66d88ad2853b20943f7855b21c109de2a0870083ff076428b81ff1b02123402c80fc84e30c8427e8aac811f4904047401d803a169a130c48714450916023839c845b180442942298692277a111c2450729063e345865a8313187c0bd411780ca003c00ac02b002a0194051d15305ba09da038c009063e088a032c0a300ca01c400a830e80e3028c00a8033008a01c447580c10d12000c4978117038a1a7c444880b0c3616ac36881890445045e0518065002a00cc038818f0006045c0608689008a17cc1b08a9a844724b400441a9863e469a0c7c02b0146019403880150066000c022818f06c209c40e24189863e0c8c0d48189043b0bcc004418f81821a2408b8a9a80e30194051906f002a00cc038857f075101c6019801500ca028c83780b9008a0b9c54d406580ca0054019827300ca028c00a802b00660b2c10e913080cb019400a8033008a19fc038838d11d603044d5868904521a7c4028415075e0d5c24b82fb0012098430d888880e30194051802b0446027433b86790b161854338881f22ca01c40c7822c844700cc00a804505ce1e342e7421d83aa044c28b86cc80cb0054019806504e601940518015005600cc16583cf226101961a783ab01460054019804500ca0e3447580c1043a1a2434f88051016105436884970452088c17d80090f8a0982032c015053a028c1a78003006608a430a83ab008a173c665880505d21b1420a82bf06ee0c241548a7100ca2dc2174c8051016105436883090c7e19140fe8d3d11290a768a480a3069e18541d58015005600cc0228537000607541e7822901721a7c40286c5082a1eec8b2806505d20a742e7434f8066005417383ab014600ac02283d1069e1e34898877b0d12088c1edcd8315d90d3e1a782cb04e60f3e0ea83da869f1e3417383ab069e07541e783dba292145c0898d8102aa00fc4768dd487a3000c05143cf81721dea1a7c38d022e088a187c6150e62490c904430986120c7c3794271877e121434b8513247a0c3c1db920904e10a765b8829c80e3185403840e181c22ea2038c09d0b161cdc038916485d31bcc18f82e8853b0a741a28343159503065db8c4e8147005406080a306c200cc0228687069d0d8601985110a1624a447940a380660054060802b014608840e280b9008a0d3e13a834f0451071627c85110b1e0c7c477411791d60ac43038da28183028c00a802b00660d8406082290066011441f80b9075209d2060c01506c200cc01580a3044201141e78117045202e44ea899d13a6030423286230b0613e435e816906da10245f54117845202e433f833922ae1b4480d81c5063e00248e6811706e220f21e7c01506c200ac01982290146088405c8399808a09d21b0c0a3002a00ac0198045107e0e6444683610753402418f82968733028c299860d0bd61faa1b0c0b90ef60d3e30882e78faa0b9a182d1f901fd0b9e75988cb14b5088641f83c2838b13e40e2418992a6236c0c48932838b2fcc5f78bd10442437a051c033002a028c11481c5059302e402282cb04e90ace5f8800884eb22343bd40a38c22028a0e2c0a3006600540158045111a184411485cf22620714139c505071908a63b4831f0452285460742298c0e18045ec42238cfe0d5c4028c2b0d3d08865f9860717a1071630a8191013a452431a80ef0e824592060c9d71a49028e051801500663744022838d11d61414343877b1ba6180c30590c081731a2c3448ba70389028e00a80331ba2011405c913107ba02e4051860d1b8a024c2f589ab007e096447c8015006618d43068093007e07840a940b981460d6400a80331ba2011405c8a690b9e030434d8a690cfe2c9a060c50503f902e600a8033005602e416589ab006618d4051860d1b8a) (ReplayFast.packedGroup 6 0x11840b19067105a1f2457f8561225e143441f88fa80f710cc0ef84430bba03e452280db1dd101b68b38c388023003400890a300da068c27584ff09ea01ec00185eb0c1a413c0878c3d02261de42468bf919fa26e43ce848b073d043e30685eb209e49a4048802710b2043c21c41a3837e0a340d18a8f0c0a321a0d1d0f30a8a0a3c30685eb209e000c76b830d2422009c087833d04864a1c1ac81a3041a0a843028a0d19320704346886e854315144c58a9d15420704295868d0bda1712121c60d0bd6155c28d808724ba0a8419f846119ce0d64931831104862fe2147c60d0bd6413c14a90f2826f04dc7f1428d8bd6000c34183570f960a3c5ff8a8f13f60fa493c8c611852044c1468ed7061a320c94383590e26321a147c68306ae20943e5860d0bd6413c00185450dfa3294230828f1dae0c349088027021e0cf414a82a1250e0d6489586bb0d7219848bf8be514110a862ab851b010e27da14ac30d10b209aa147cbdd097a27820dfc6831912151454f8c1306ae328c1f4882506e631d414683d0836b480432484fc80db428c341800d12b610d485c85450006110c03684eb0a1a449c05f89311276070430584630ac901b600184432172151421a806d0c0a111a036c68309aa12f44984011801a01b400884ff09ea3b4c03dcc59107e31d2008c00d00da0dac09083290d821a0c03d8351036a455445b88b91912108c64d868d153e151437e84b70e0243142358010836b0034036836b02420ca403d83510ea60a3c3418ed306ae20943e588b7117232242118a0f0a8a17ec64d81bf036a1a3435c90a7057a1c0203dcaa3151e000c16d90590a8a262c52787f90c32058c23088c680db0034036850d1da625c2036c06d00f60a3e3028c870a8a2a7c16d90590ff2186423085610f92406c6dd86ba80f701b41a8868300f6000c64484230a8a0d5c64d88251e3e327203dc68300f63b4c644407b86ae1f2c2a285fb03660e2416d8971210a283a036caa3151e000c82c898b0962293c30c81630b7d005e0688116801b01b4006801700f6287c3048295225e0a3a14ac83f11e61444147c08f015b02542e7407b8c5e005c19080ad084601ec1478351012a19fc2e78505174a311c19c85c10dae1b8a147c0950342099e04785ce80f7108c04a883f12c2237c1a8867f0c5e173c1f884eb017e01ea00bc423002e2bdc58582972102202c2d5821c802f18bc00b80ada1c618245494017812a005c1a880ad187a173a056c423012a1a1c33f83570ef61fbc27584f9135e02fc1bc4017812a19fc53e868b09f21a7c4028181148d00360368b11152e1a0c1a88609015a301c22582c5002e0bac133828d001a323a146c5e7014608f411282b8801b2a5c58883510c12301c18e800c84cf044c3178c790a2a1c7419387790d521a9c901826705421f7a00bca970c120d443418357104a005a130c6830bbe12fa00bcc690d1e450400b8d7b0c3243ac64740ad952e0d44341836b152e182445188a108460d5c8ab8c8f0fde209429285df07e2187c31f8d7b1a2611b416081b1102602b41b186d71925042e6218c5718a602ae2ef838480db01b408580aa83df2904278410b8a16025423481ef0c1240ec2a2810a83df142c04a846903de43ac30c8d2683df025428584690b9e456c25a40ab80da108c851846901ca02ac3418adb22262c5c0c9835b159103963178a9e815711a431780c7181a2a743c4862080db108c234806d222602ac3048a270a160392055c0ab0a1611a4198915b0ec502ae8898469162e187c346905d0a8a2c22036c46900da025428580ab01cb18bc665880d0cce159c0d983e701bf332c40586d101be361a055c50b08d20cc48ad873e80db18bc54f80ab0d0611a4317806d09fe143407285df068e07ba072c96b107e314a036c46901ca01b20f7c789172503962a283470d06320c063c46909d901b6341806d0dfa0d4454e40ab81560254285868720b61a7c40288032036031c30486010519037e30f8359070e190a063c68303020d5c1a88a42815702ac23480df0c12031c27a8a8481bf1a0c23480df09d630f427a80e518de136427640df8d0611a4063835101bd02ae23480ab03de182406383210d0e22c446d40c7953a031c54241ef81561a0c23481ef012a0c846658805101620340c086d10cce19142b382bf03660e041ac8193123507be31781ef04c202ac341846901bf1bf427680de84c30d4417d8a7883df148431784a9017f098447480bf23b9059e27f854910020d8439e882b0f661b1c23587990e9610543e6862710f6158c0678166824b151403640c78a9201b2006c61f0d1a177c063868107e21c04593833906ae11b436884990c7e21dc43c8329055e00343a940c795d62f8434184be810f00b48e1859a80db15844328d7a803313bc23e8be50d1e0b148b3878706ea0ce41c583ff0f220ec41d68649024a1ac406382fd051e0a540f7801906361bfc370806d00621c54043837d0c421f7c08286b307b2130a280c61f0c4913f641586c70f9a0fb227bc01b004604541b3928686770b841ad833a89e3297452d8609181d13b62ef83f0871f4a14304838e888b184c22289b90d4e02d20cbd0b10ffe065a1dec3b5077a4842272ca0d019e315a26fcc53019e282226ccd3b216d013e2a284f708c2119c57285fd009e0eac20286f489ab))))) (q (q (q (ReplayFast.packedGroup 6 0x9820fbca7909de297c309821d03aa05cc30f83c70c5a2a847b082f306e607da10eca7908fa262c0b5ca9f17c9058e005895b02c6002c56d8451089e1a4421a861f02d6444c214417b91d610d422180f90bba05ea0b9c453089a470c491403980160034299803902be17ac306926909ce413c04380910ee6114421a844f11d60f1c001844300fe01a4678878e8073108c0068039144e2c740058adb15fe2c5c88981730a3202fc572846520261fc4364821c82e700e457f8b17163a444c513800b15b61a4430f842902d70d6c24340398846002c00690a30a66058c28c80bf007204e434181bb02721a0c0b9816b047a098463a416b82720ce42a58a9d193630cc162846523ca3b741d5816a847b1a0c09c817300fe1a0c09c83390b560f1c1308aa3187201a411e816b0756470c66483f51d8108f692e8e8b193906ee6068c1302c22f720b1c00b214611444ad8435089e1a3c2ef86090c3e1a0c25f8b270e020ce40d885ab0b82004460840378a661c72005c00d00163b4c10c8347084608842188d1d0bba03e40b18139006e05ce5048a0f13c205862ef861f07c500de09c81bb000205cc3c4862d006e058477141bb843608f423f81bb151d08f609c824300d208f449d424391ca08f628383c882c708642118221086203e42ee85350c261e243168d190d5500de3c48a9f190e320c5478037177905860b1892117560dd428381608433155403584711091084e5d6840a8017003400581d185b6070623a87f882f3147c2ee84cd01f205e20bdc06900fe0002005c00d06d6002c0908329068e1d548ca84231116070429b817a8383222c68e8423068e070409c81d1154631d458e8a0f193630e462c8bcd0d1e0f1c1d784ef22ba0b8483183350f5615342c185850a96104c21541d183b20dd48ab8647203607446808d1283a331bc629915d1865070629a817b8f122a7c68e925d02f62a8c63a8b1d1936327462c8bcd0b06099423e82e1171a0cca0bdc1d906721c0459386d10a820d642bd927d08c229ba005c00d0846002c28f84cd0eba03e42ee81798f1218b4785400b8846003454f81790fae01ac3c4800b02c905e600683470846010c03f8179144e2c7457f8b1713422b9488983c708ca01a41f88cf5089a33ba0bcc00d008601fc1a3842302f22a8c63a8a0f05a2326c61c83c700d200041c883d30f1218b47624179a4ba1a0c1b583390b56170436880bb0f121c0459381b102f2177c637854d190505e60bc817b186505e60088189186d02ee5368a9d0bbe0622021c5330772010c309909f089102165138609163900463bf81030022021416640818cfe173c1ab829c80231b5c081826306c5003604080110176003418581c1035220fc898908f012a13dc0bc85ce838302ec006801101020c2c30685eb211e02541d4815f010e2fb40e0851b1fbe173c1e3893f0425070605d80110752025466588050102003418585eb211e06a433f813314ca0d5a05dced3010200440068b0f064225942118c8d152a02540e0883f177e02ec66888050fba324448c90e3176107062118c8d0d12025463384f919a2202c2d58e8b192105e60e882e68103004434380810382000c0bc80110a16025427b81d105ce09d20e8c60d0bd6413c76b830d004d070600880950d0e02040bc800d125e150c0df85ad038241bc8dc41c1801a00440df86870a160e620dfc4f103de0c7c4d141799da605e20bfc225037d05e600880950a16332c402867f001a05e40bf8a6906ad05e600880950a16332c40287bb082a05e42118081001a14f40bf81c1107e074c2e78a8d03a235220e0c17f038105e600684730022142c04a85cf0102332c40686671006406c40287bb0846086441f8a8d07ce35242fd91ad0c460c2454481791415086600684730022142c04a81c18b9e332c401901b04322a341f38321235a188c004408181020044285809502be000c343869f1006203480d8ed31ba207043bd850b041a0acc3028a52841b199c3cc880107da10420e0c011010217ac0d180031da6374404a850b0d0e1a7c402867f05ce0d5a0d1c1330a4202fa099c2950b160262040c423001a004404a850b0d0e1a7c406866710061ec480d8805082a1d342ab82bb21ea020409986130346146c2b0846103823f7422991c307a61104491874883830a1c1ea89e283470aec0d1800913ba2c52099c1331861068e3098539077203446888205044a2734062874706fe2f22099cc1f2402309a040c50b0d0e1a7c4068667057643d440284150a42020405f8d9f03460c84099827e8347254c400894681032b8c1908938802300440068c950102068c82585e522a6012c0dfc23d0baa4844385879c83472a5c7698b11180e323c1a8868317820d6c91440818022003464a808102bf1a542f284b281030044634800d192a323c1e385572282000c30685eb010e3b4c22580810a3630f47ee40818c1a17ac8278a03152e49a414a8081185e01a476141158b062d8a087c68f1e3e439c74540db819e1edc2e6407ba24e148c03d4011801a00445138b1d1612000c06d811509d644bc286810f11f5045600189a115b607042fd87cb022a34744938008822b000c4d08adb038217ec3e4901b0a8a18342f5904f24d20244013921102be0454004833d1e3e2c5a06dc00313422c242a285eb05b641644078ac90c32) (ReplayFast.packedGroup 6 0x3be10f80d101e2176c08b800f01de325464d8c9d0a92043a078c84f19b209e2077c00f24ba0b5410f80d1022e0c9c2ed818b0f1236ec3b640df8c021e1a06ac68f0e96344c41e8c8a818714f403b81d3112e066406a817481771804130406f8016087c007806f022e003403d845112ba23ac2ef8465072a111a056c61505aa213c108827880df002c30a800f043e003403d895d0bbe01bc0b9841d057e187c05184cd0a3e18b47f083c708a220d403840a387720caa037c00b001a01bc07c851f099a110c007807b12ba177c30f81790c5a332c038838d034a3c2c4028601161a0adc567406f92ba002c007807b043e0ee405f8d2d0e1e457c27586790cd601bc1ac8d131b0e209c2288491088d01ee060844e80df0c4c18a82490162091407a400d8c2a0032036c279109d00f610f8615109e24dc00ac23904f1004607c81df0896177403d8ee903922b6a006c21f109e42cc49b400b80da003400880150226145c0058117007a0bac4f3848d07961e72036c00d002a004401bc517091a06440614015801a01b401b8011001617ac306815f0006413c3318015044a027c17382c880db00dc005806f006e002c006801100da15fc1658423012a02e454d406d806e00440058095001a01b408b8225042a060c04fc5330a321dcc80b83b7094901b601b801100160254006806b00da01be0df860103dd01b6165820080d7146405f40438d1613e46c588030f62202c2d58095078e361c30f84c1045e16ea01bc011001a010c10c82eb006e07fa021c00d00223284006800b012a108c021854f0fae01ac309872108e2418409488490b3a1154124825300dd010e00680110016222c0ec8095008601b4079822d187d01b61d1809507b9010e0068011061e003400884230a6a002c343888b03b2025434f88051006105480d80431a920f9c036809f0c0a31c400489ff1415027e4c48a8313fe2892036c0df0daa35ea021c3a30159004605d80030016010c4978043001603bc05180c1002223ac30f806d0c121a1c04a800d08ca222482e85050a8202141c640118016010c04a809f1996200c80d880b0da216ac40287dd00da182400840ef8176000c0058043038a108c005804300da24bc30480951996200c80d880b0da216ac40287dd018200461af8d871af606c400880708177002c021806d0cfe003422180bb11d6045c102877d057e03bc0e0892e81df0034005804300da02ec475860b1ba2025422185cf038a19fc08b82050efa0b141108ad68177002c021800d0c2602ec31e892e8177010c04f800b1ba201b434380952275027e00584eb017e09ca036c8d5063e4682021c00d03a20034021806b00da0e8c005800d0936010c08b8205012a19fc04f869b15860a6c1ab88c5128901b60058043074601b408b8205012a133404fc6870d3e1dec402820705620e3c3a684150cc901b6006800b0086045c1d18215044a35ac10280950cfe156480b868714d21dec27591d315220a1417180ff071603140e3877d00d2166435180a501623a4c04f818680870034021848f069e010c00583a3012a1414247867f1996201420a8357071e2d9a021c00d0a6a002c04a86130086075c2a78219238e065c6cb8675062e091c12481ea8087002c006806d0086251c1908af080db003429a83a30016025433f806d0936108c0fe8d4917260d5c2308805199613ac34d82770aed01b6006800b012a1a1c02184cd074619fc34f8805082a0d5c1c7860901e20c8450c4019a42207a2005c00b003201b4051c5e702fe028a036c06d0bd618348278019001a002c0018221183605ec28b80598322123402c406d801a002c00c90a300da0bac28b8113032200dc2468d1d018604e40dd83390da202ec077805903aa1b32077c5170d521e24066862108c215542bb40cd9936322461c8c231939016601b81130a2e26e40778059004e279c1cb85a104a2166a05dc0bb1545030e17580370a2e184c04391791b0207544dc40878c260164013830d076a09442d0406d801a002c00c90a312b610d422786090bbe1a3403688eb08ca14042a080851a3a0fc2042c5130be6121465f909505ad01b64ad844f086a12bc851855900723474219861f0d1a177c304833906ea0fc438080c3164e1b44323846d15b622044418931036218fc06685070582084a01cc5130355006600c815f003200e40068d1d0016428c001866300da02145138aff15ca11f4277860b22cd02168518d1d00da000c0428a85184227d430583af019e0dd4323814e810b17ac30690a31a3a01b48798d1d21461a3c277871880db000c2f5807f0c1a021c5f48a791886052c62989ed1832086c348860b00da3a841b9917f164d01b60cf8ec30a9a311200cc4230032002c01c8af3163a2b6c58b80852146444c77284988033058c01c800d0016428c00c816b03aa2a7c63a8c5909de11f464d83c7182601b430981730c5a1e247b0837306ce3ee20b5cc7518b213bc23e816b141d00660908d1d214605dc54e8c6f181a314c29788ab0c1200620bbc177150a07345fa41779a3a428c0fb860902ee06ec0e6c60904c105de0fb85591a3a08740ea861302e605dc34783c70bbe0b1430f842906e60b747a9417782ee048419483c70d82187c38d81cd0c5a3d8210ec609043a177c3c480c2843b2fa4155840313b107de52f81f70272)) (q (ReplayFast.packedGroup 6 0x23ac303800f00f61a342ef818908ca1b442808541010a347404d8338809f0044005800f006e232403d861f043e107455d8447057e097c2ef86010c7e366c08140378022002c002804f006e025410f800f0c2a045c02c8039125e03041c680710a0a1a243008274806f013c00280110016185402c803712b9016628b82eb00b100de01b800b001e013c002801111d6181c03d8123078634740b040378016003c10f804f000a004401c87890c5a00dc4ae8d1d024601ec07c85dd088e177c775868d0c02160c19c8357164e0fc424c870116c61b440d8846d110209f431f404f800a002c02780ac802300440058005043e045c027800f012a021c17580ab843e185427b916500ea1cdc8a18026810f06a449780c100e2142c5609080809f087c30a82d523c201d405d8937015609541758737010d00f60d9884a8023002c002821f001e00f4008883f0166035419384790316347431687891efa255c06683b307c20e741e782f906ee13fc2ef804f161103363c4818b06ae03343f788250c820dc478a40d5801e0c9c23c883f0c5a1e246ee853f103d02ce10f82eb0226185405985a10b463dac124828a816700f41de92528023002c002803d0022003c4ad807b11d60c9c2ef895b088e160c30d8169081242e2008c00b000a00f410f80c7224e148c00881e30165031e387867102c900f6427803d05d609e205dc23900d902e66c0825304a2092c15180a1232d02ce29e80770c2e02cc01d85fc81571a5c17640a5883a045a002c00500df002c021c0030c210016005821f001e01bc0028885014a045c06882cb0172045c04a861500860acc58c8601106a2b8413a4043812a332c40284150cfe010c8dc8cf71dc211f41d585a10b021fec17b82e9031e2c52021c0951996200c80d8805082a19fc02183db19ee3b8423e83ab0b4216043fd82f705d22b54004815d06e220d2021c0951996202c2d5804301550296037800b000a2214007821f014a2c741ce80c7193632742c18c7518b218543c4862d09de11f41e386910d060ffc0c580d50b42457c01685db017503561e383ab238603cc21640c7910a304c0078c9b0c2a087c28c806b060a062c64e83bf076e160c04f921124c2097c3c4833b1799030e12f8102817703cc2d740a580de0014061800b110a1854007821f024202ec0c580a515fe31bc1308bf4814b18b43c4925d014a168406385a2817701bc00280c30016221430a800f043e048406a8c7315fe31bc05d8bf481ab18b43c4925d014a16848af80c78b0200b42ed80df01aa031a06fcd1d01aa32646298b17079e037a06acd1d01aa0f1c23e8f750b6616bc2d586c905ea20a43f88adb001218041af40a58f1249741d580a50a3a26ec063860109de03ba079c2f51ee903be1308af2814b03bc64c8c53079e0292077c5df078e035423e8cf7114a0ff43d587a50aa211b429485ab20361ec420082f3055a344c260870506ba304206acd1d17d20ecc62b860107ed031e2778c52818701bc00580050c2a003c10f8519060a497406380c30d062bfa063c00b001e087c30a800500de146418291c324ba1e2431680c30d0637241e38b168187002c007878900d6062c4428615043e0efc04f80210292026c1ab8b2703761fbc0dc409b897636a456440058016003c10f806f01de30f4002809b18ea31046368afd012a045c58c8cd1018620144f984151efe0eac06a409b818e025400280ef0a3630f4005800f043e01bc13d862d0136332c401901b10161b44635852f11222be418f81c28137025466588032036202c3688d870c3e35ec801854101360acc5968bec818f0014077851b187a34740058aff18d2003c637821f0c3e31cc31686011f060be4063400581de002c002851b043e045c1938c3d08f2003c078c7890c5a3fe2055c2f31ac1005628d8c3d1a3a1a4400a85a10b0200b40558c4d1622324c1f080df8c020ffa055c6911a3a0f1c08580ab1ee611f400482fd05ea317200acc3d0756177c00a8c4d19260f84052c47d01bd00561e3810b08d20ff2002c0ef187a01bc090800b001e001400a809524ba1a7c40686671006406c4028415014a0eac06a820d0615035630a8d1100d9029667b91b905aa08a200acc59163a22dc45c8c9502ce326a002c00b001e4974077851b187a087c0378005012a1a7c401880d203603541ac80a5002a0f6c400893c802b087c16a884f002a0512052c0950d3e200c80d80d50c5a187c8b68d7b2006150404d87ed008711f4021409b9f060d64090827b06d60b540a28fad04960abc04d8230800b002c007862d01de347430a821f0f1200140528c0d1932314c647860106d9029661e851b01e2168401680a481e3146c61e91c3014b0f1c7f0400581de30f428d800b043e3e0c037812104f60dac16a91e101860ca47d680750eaa1d4c203839321e21b740028cdb05fa398c7858141208a03f444f8f37034e029408240ef81de002c10f806f01a2045c00780f117ea308463a8aff18d231bc1a586070d06031a078c0ef00de002c10f80d1022e003c0788c951936304c27a81b5191103c6077800b001e4974037821f01a2045c1938479031618b43c48ddd1bb61cc40918357164e06ec3f783710c8103be037800b043e034407885db05aa045c193800f01de308463a8aff18de181c34183f103260d4c1ac8d7d13e9) (q (ReplayFast.packedGroup 6 0x2aa403480450152009404e8dfb1daa04d428988ae80cb1e1402281ea80ab016c378801b007600aa012c0ad005e0154012809d00f600145b68065001e01dc51d40ab840a0d3203bc72d15722cc41708b5317120d045bb407185b61032032c00500aa2ae40028055004a003c2c3809d00f62db45b08caf0f5e1ab41a980c900ca08145fc8a9f10b50196002874716610156012809d00f60014190806509e602a488a8aad01f22aac050800f018232bc323880d00aa147c6c58f09164a1e4a02aca11155235ac02a406581520c8404e8005004a01ec138800f0e5a284455483550c162b1a012c09d00f602b40028033004a089c1908271156601c45558065001a28442f0835500ee44ec3c940778de201da038c033000a00941908aad15660274138807b015a123c6578647101a363c3c9807705b6183420686f104b90096019809d00f6001455c80c900e203e400284f316da042c28f83c7004a3be2038c09d00f600cc0028ab901922db408580ad0a6601c41e380ab1df6177c5c5899f24d2016a055c10b000a2db41e384fb013a14cc0198071015a3ffc05584a10dd2267c0448b8b0aea177c08c40ab9e5a04b40958e4f208a3d7a054c02f0159028e102810480f700144db832100662632012c005238601ec22683d308b6009408e823f059e03bc096842507d63802050c0cb01922aaa04ec0050fc602b204bc005156d02560028832810f180430e8d26810700144734077800a267c0544075800a2d62039c5230a7607e2036c0f901ea02dc252403b861a1e743b24023800a035a00ac615043e00548af80070d5610f401d40198bbe20ca00ac01500460062014c35b010d00660038785043e02b4068800f0032042c0108611006600148ed80831065006600a858b0032008c055808c8047162c0364019800e185415a80190a36147c44280948033006416a80948033087c30a82a9001e00542c483d30b2219ac003861500ea1cdc00c826d036d00660b6824b0ee202341b4876e802b087c0038615013a0054355843d0551005610f809d0e1e00cc00380210c2a0b541298023005201640f08d09002a146c29182a70d5610dc0509217098a054c22f84cb0889005630a8007043e027416a80210c22008c02c90e9005209241da870f1a3e003c01986ab086e00548e1807324220c6200ac21f05aa003c019845f002a006403b408384de034c234812480ef00cc039c08d106609bc8ed846901e1005630a800510660cb4079808d00290166003878480530084308800f0c59008e10f809d065e001e01086150ce619a43388675001e184410f91df0c5a03fc0118029000e10bc15491650446094c0f28269041608cc14481ed012e1cd2011c08306cd008603b80210d4249d2010c6150042087c29e807703361bdc8b240218006008409f814d00ee1854039802317f617f422a845309c210141dc81d500b2479c002883304de034c07984690fa101ce0718306807733648b2402380760014011403b80ee185466c821f22c9008e02c802103aa14f40018461036601dc30a8023014600ec1d5826f1b4a476c2b387cb082a34f406940238b3206b2010c0770a7a043c0198021004a008c00f83b505221cec2ba83a50c5247f2010c033021e11c410f8073004201dc087916910f901ce03b861500e614f42fe83b9004e061437b819a821f01640f1410b800a2e12082c0690c160e2c3be86a3057e41e40c341038d1e187486e4101800a2c8207fc5a10d4a19f206fc00516c1024e01985770126001431c808c817326dc0678b608127024c2bb853709ae37f42be81b3017226845848ae515e611fc1d780df1972087c51340df9bfa2b9426b8af3075e15dc584847f0a6e268468e857d0bba076409180090c06102487d837502fa373205cc4d71a3a15dc29b8dfd0afa037c1d5904b020202e42ee84df03b2048c07f80cf075e278207fcc191846139205cc57709ae03fc6fe84d70aee037c08083ab2096024c29b857d0c320ebc4f08c3306a602e43d787d9175a0f5c1f78c370b061a342d94101988a0ebc61440df812615dc29b84d71bfa15f406f8101188a27ec06780b90f5e125c24a814f0a0e11ec4af8e2316ed037e091841f01be0d4c0ec8547119a03e42ee85990831040626b80930aee14dc6fe857d020203fc0678005136d040629b80b90f5e496407fc0050c72369205cc1b30d46001410f80b8812715dc35484d71bfa17ac8a8809308b600fc36740fd8a9233943cc40f3800a1f4c5b640ef820203bc70685a91c3103be1fc83f31e4d039e6198d7b1871037e26c8d3b13410356007884f23c20b5410f828301cd03361a4912e814b0b5410f80a48183161c2f3862b022d02ee6ca8416817326dc51d8ed916a50216042850916c2140c5bf40b381da049c37340ad806602a60028f06812b001404640878d060d0c300861d06f606048ab88251b8e1aec29380a8810b1424488407ba57a0f4a038c3a107a50196032806f8772457a02cc2d5043e1072002c0330009013e6218c450a9a04da01bc11f1e76047c53d8ede802318542c582170b41002e33b822b202d001603780050016004401b88c9009e087c0078059022e24bc060803915760e34038825f10b9013e0058011006e23240028059009e257202cc6150a2e044c0ea87790172477a027c00b002200dc4648005009e) (ReplayFast.packedGroup 6 0x18e00e8005106100ae0128005002e00cc02f807f10d2218c428886122aa00ac41d405f80be009403180050066007441880a9008a005c34f850510c102a60198851004a19fc02e8061040a087c422860906a21f92031c6870049017e03f80a9100a00143dd875f00be018c0598875000e01243e0886c816700bc14988508153001440288670fba3542052c03310a100ae02f806300ba00aa051c033003901fe002885e80571d9c3dc856a804b0014435401d805600941908121003a179c085402b800a00941908121003a17ac5c5868d015a003401f860906a21a0c2ed861f00fd0096090801d000a179c559800500562634090801d004a19fc28880390bd6284404b86091b1e20144108aa48057048405680050242007401280710bd6179c5088097156618242888d8722b60d6423487d70055028629980050a2606ac2f990cd15f6207a04ec8ad012d02660c58021153d024e25c8a268117022c07c8459090a073a045c08b01f101fe59383570bad01b603f8533011e02b400d8599005e01b44ed408f800a1d74046408b890a1d5a044c4690df501b6023806c810b001447e406d80da12b203fc8e9022d01ee00280d280ef182c76e40738c06109a026c2bf0c0e0132038c21f0042045a02ac21f00a901be2f58ca680cb0014137405b800a2ac2015c08f143e0024302805b008a1a1c33f877b09d603348978297000a09bc4cc87e9035600ac06280a315b9016e50f8009008a181402d83b9225e099a02dc04500122b7402d8003019a2c3c232808680b72b7450f8009075619fc4cc810d08122c0202ac015022d012e01980948093001459440418c3a03f201fc005147500d60028b76805b03245014023800a244200fc60708dd001e2f5801b000a1834011866b0b3a00fc0038241021217244b44007803e145c28c80070c1a008c335859d0b36016c1e08ca1011a087c8798033214648dc1cb83ab09d600fc01a825b005a174c3258040805b008c00f85170d31008e650860d0046001c00f85190f16482400f80070c1a14641cd80230b3600cc02d83c10cfa00149384023803e19c400386790a32008c39485870a2e00b400f803f0c1a15bc04440239e86161c025858b007e008a00fc055006a007c02485790a6600fc003806522a237540ad406580aa012401f804702b5016e923859c80ab00d402485790a6e001c299860d1f4600fc449815b0066352a01fc035000e012430680550bd6016c2ce91510ce219e4335803f0e5214cc28c857880b718342f58057849a422a02ac5eb0de20a648a840358c1a17ac90a4007800601244a184770a6a1834355800708aa00d2027c0b9157101262f5860d009215d432885710036076422b92090f1d012630680490ada4102024c60d08ea024c32840418f0e013a01dc5890b4100de002836e806b183c21f40258066001455c401d80360014012801d16fe0014190803315610076056802f015a36f4012803b00b602b400d800508f2143402a801d006a00dc02090d11e01010609a82991cad00de00292450036148c07d849d01aa0efc89e914d000a491403d81dd006d00d600d8005008201240b6803501121344290404980923f3476584211fc9012600d80050a42134404490d1000a4914039807b207a00da020c4530092148426384d30235007600d8479004a016c00e816d05321ba40598453009214842918485095602cc35480ba803b006c23c802500b6284c14482cf018a007407d8e1500ad007600d8479004a001401a80890a42148c26484cf08a6106c8f1804121f203740458119003a03dc03b405b800a2aa41908b5280af00147b18f0102624114798812d058d015623181e68077009400d800500aa00ec29c80f90a4644d403d81bd0142016a01dc01b015a015402b803b004a1434309800500f606f4032807104d6026403783b90912068c058866b043e0e9c274854100ee42143e6880719962ae454f868309a901de022810b0bbe2e2a038c02500f6006c00280f90142148c68a86aa80cb1cb407c80a10a46016e0ee8ee880af009400d800500f6416416d8ed700b647044cf85cb0e5a03e404280a10a463be436d8e0480ab000c00280551572015c343905b0f25015e2a28aae80ab009402a832101be0094190800500ae15145bb4057804a140c0568321000a015c2b1856103661e842348b8a80af14f430987cb082a33e41d587e10b35015604c83b90115009605680051222009400d890900aa142c5634055800a02b448680050c0a18044688ca7121d0096002803311ce0d4c1a888bf014a234200dc005003600944884039801a02b2012c0ad005e009400d80050072240404e8117043e234410288bf120e0d4c33f800500aa2414241854d204e243202ac3530cfe02b40028105018a033c5dc89028073009400d8005013a22fc1a98831105e02b41b5867f0ab201c400a890f11a223f430482e1120e095c4828039120611fc0678056804b020c00dc07700b6006c01d80250152015405686e9177202740b6806500f6001405b806923c228ea03bc055004a02b4054809d142601dc3c280390bba03e411b4077800a28ec03d807f016e01a40328077177204bc09e90d11bd502de0028b5280ef00140328bb90a2643446fc812d1d2101962ee88ae80ab02b4054809d00f60014190851100aa284c508806500fe)))) (q (q (ReplayFast.packedGroup 6 0x4c0ac82890eb602c422e845901f6011a058c0d90a2a12146aa816f08b600d416180fb1fd63d342938ffc8027003c05180230a2a1de401d808b020a11e400b83b707560364074802f00ee00143a0802701aa0e8c534802b00e613848f480130406097c08a4073890a150401a84590f020dd41ab803f0c66209403980e6811707643664077a0de006a023cfdb1cba0f947fc400f8116011c1dc83bf060603e48378107016a01dc30a9257011e003c12f868301ee045203bc0b5008e0ee4534808b060603e483791e3020e05041d580b1017a096415f82dd0bb6222c31b810500560dd43ef86330196020c03b80be81630ee401d83bf01f2050400280b10e6e0edc01384a1026208ec07d862d054a10ec26d84dd082e117c40e863681f3001486840b5808e02c41df873717f1022e0238005077e0edc05890d10282009c0fd867500761aac2cb8258808f00ec00b801a8077001424286a90a76128c24f8047064a00ec335858b10b2129c045404781fe02c425186a9008e02d439b859a816b087c3538593016a14ec29c91e30bb600cc2f580f881ff127c25185390a761a9c35487790b42166c2ed8123024a478c05a803301f3093c29c853308f2041429d802b01fe29a431680fb022a03e476882811f5102d600284850d262b6405a81f506020bba092c49f0ef2128c3548d9c8247128c6e541158216045401f411f85e20252087c10f0185045607d8114823b15141d790728237020c04b8351164d03e604180f91725046620480d68133000c04c4117881200fa086c05900d2035a04ec0731aa60272068c1170219032606480d0822f0f3400d40c981920302089c45315f5043e6648080821b1e5c00d409d8c02452a00cc0050031014e01f809d0c0a010c029410194fe042a037c00705e201bc341815f021a040492e8700811f001404f402b8d0600ac67a403d807a03c2037c09b00de042201fc005011d0026004803e816f002405b40b3801202ca016c00900590176004805c80570024015410d801248c2049c0090125013e004804e8047002401140618012018204cc0090131042e004810a81cf0024073409b8012026a084c009068d041e004840e820b0024193410180122f1a07fc009028503f600482d081f700243c440f980120b4a07bc009031503d60048a9e81e3002487940ef80124282072c00916d9038e0048bb281bf002460340dd8012304a06bc00916a5034e0048a6c81a3002457240cd80122f72065c0091871030e0048c2e818300244f040bf8012283a05dc009131502e60048ada81570024564409f80122ae2047c009171102360048b42810f00245b04085801229e2041c009154502060048a9680ff002452f407d80122dfa03dc009174501d60048a4e80e300245e6406d80122cc202fc009175501660048a3a80ab00245c540538012289a028c0091341011600489b6807b0024037818a8073075c08040258d0620643d4874f102a02ac332401d8012039404a401b80be00260028008802f1454393400d806603ca004c0091da60232004c0450066006c0048017004a003400e8039013a173a01cc5cf0c0243bc3438b5f001e01c434f8147170626d4402880b2132160c067874d082a16ac2da85b3092e199424983c507621204028401d811a1a1c563869f16ba2dec5c3880d08d218243338b2f007a28da006c033002e011400d8009011a0034343801d00361a1c046800d0066005c02280090775009600d8059002e00cc0228009004a43bc2e740258d0e007651b913b170d005e00d803309d6142c28280bf00ea016404782348013005c00484eb017e01fa004c08d11ea09ec0078071109e332c12f880b10061b4480d8009003a025c1a989b480130c8c004401d811a0dac3ba8087004a11a444d401780b223d2006c0170019006e01c8117042a087c1128205008a00cc00e901711ea014c04f801b0106021403680c505c213ac1ef82fe80a700cc08b821f11ea011433f80550a16014c5bd8b4b08ca221a02ac117043e23d41ee4039822e087c5348045006600e403f88f50b9d00e60468117043e0894022803300fa21fc5e1801d05ca072c0b88902806b00d401c800500aa00cc00e890722aa074c5ba8045045a2dca02fc0a3004500e601c8055806601ea01cc00516ee017c02a80b9018200e404089ad16ae22140678045226a04ec5b94081806602e402f862f00aa02ec02c800f00b62c0c022809d0101030605c8017007102ee10f81168173017c519860901721a1c01982d900aa0d5c4028d8b0a0a2d5a05cc05f01721a1c02a85e316de28cc285913a8173017c01982d9155e28cc05c832100d6241a05cc6090bc601545a4835708ca1fbc8a58b7280bf2ddc02f868700de001c022805516de28cc5b9850b03e1015601980b906a60b7c02a8b08817300144d64031820e1d4401840b7979a18745e540b3801e213c061810a80ff141403f402d805a016a03cc1af00f102a628d80d10a4102961db803a80af183402b859c80ff142c03a4025804a070a028c02500a101e601288a880c702fc00385eb02661482030cb7f09ea2db202fc00516e9005e10f801680bb001c0c5401b80361664395402b95ca26840348a26804b00140158025063e0292015c00500be00cc031802b10d2087c112807f004a017403085eb22aa07cc03c80451d6d) (q (ReplayFast.packedGroup 5 0x4e01a8019002601d200cc015013200640038013010a02040d080db0175005600a80f4804f180401f40198066014a00bc00500d9004e302803e801f454c01f8713021500060078017003614540a8820f0d520efc000859d0f5a1cda000c00f0036083c1db8515004e000422a816e8003003c3d38bb9002611e408280170036083c01a83b7003241bc000821f196e3b3c0138f3300660e8c6eb8121095e3fa401f80a714d2102406080cb0186034c01887df0582019c03c8564804f04443ce401980320934007801b041e41bc3d3821f196e004c53483b70a2a2ee40828479090a00cc3ce83a3005604440aa81e107060d6401384e323d21a1408580fb0bbe046a013c00f0036083c1d5851517721e9c009810500e50066007801b041e0edc935879c8003003c00d906f0a2a005c5dc87a70026041423c80051e0a0064013821f0e8200040868044804f003c00d81510d52145400b859d0f5a052200cce031e020fec7824017801e005c0a8801a802f003c00c8599002d006601a853b0d52176c0078bb90f4e004c0828479014a00cc00c802d006e00ec013820f23c200fc20b840901da3b1c03480928077003c3d3800501ad009e01b85db003200b400780330d52004c3d38bb9004e025c01d8da1010500ee082847900d2000417e8eaa804f0eac007803317721e9c00981050c0e009c02d868306a6043c3ef82bf0dd5009e0078033006a14ec5dc87a70026041423c8027011e1bac34183530099009e1d1802b004d00de00780350a761aa42ed8bb90f4e004c08280c1017e00dc1d5809d007d00b629d8005005a011201bc5a12016160401f8209021500b600787a70a7600cc35480a500262ee401b87e9041e13ac011900b007e105c085803b01fa00b40c680c88077003c01a8bb90f4e004c0828479000a046477e4037801e14ec3d39232804f045c365401980661aa4805810b001e00145dc87a70026041429d888d0031004e2f5800f0026005e107801a8027004c28a801a8027003c3068091077e006c009859500ae055c3068091077e006c00981110c1a02443ce40138e86162c3d68026801f006c01d8017076e03643ce800f0026006c28a877917f1004e063800f002600dc0568515008d00de0098077011603ac01b84650129022e00980ac80ef004c05680050116003c0098513016201dc050870d01d602d2045c00f0026001403b8479020a02b428a80b10116223405ac10b003303dc00c40b1800a12143c0811315b1006604a801907e21a0c04f408b81d6008c0ef836503b60652009c00f0146008c28a8013008f274422c83368027003c05180230a2a022c0828479090a) (ReplayFast.packedGroup 4 0x72009c0130011000e00b878d0012000400180e301561a3c2a686830e0244ac0ed806f016d000e00b8009000203cc1ad80170d1e17dc00a868300a2000c00f809509ea11a42af401f802e0024056857f00c9006606f84630df5005e00480d10012000400280e5000a3b4c03e84f500aa11a4020803e8027000403140098012004c017808e802700140368029000a008402280250d06004c1a2801907161ab419c85c10a960b8406782ff000a00fc02c8017003e035a010c0190012008c464802b0092017c010807b004e13fc08e80348057008c012c013107217040048019016600fa011c009007200940118029800a021a012c01908d20092011c023004b001403e40238d060bc408480290bce161c00980a300460dd4323800909fe0094062802b044a00b42cd83ab1a7a00d2016c1d30d52184c057402b83a6402c56686a90c260e240ce80e1053d00a600c801309da042a013c04908ce01ea00cc0091da6001402a400f821603ec4df4009800a0234004806d001e047c01a8029007d005e10286d70201003e019809e801300cc0478005000600cc68e80190696004c00b838b0d5a002402787468013076c0218019069600cc68e8205001e002200cc005011900561a189ea8027009c00980f1002a010c0254015807a004e00980430029))) (q (ReplayFast.packedGroup 3 0x1c30a835b043e402c00740058006002434e801b0006010c0058009000211e40828011006a03bc2ab8ff5000a0182008c00b000618540048013014a0064250801110b100660828479006a023c004800101de155c7bc82fd1e05004e10f80028017000c004800124aa002c8ee821f0151000e019801700060064066801301ba01fc304800901721a0c3c6801d004301ac056401f820600fa00ec01700120004006808901bd004e00b80030032004c0664019802e000c05c868300fe0024000800d0f1a182c00e80070031007601f8003002e03740048001001a00563278034800700d4004800301e200040318003002e) (q (ReplayFast.packedGroup 1 0x4006803f002a0332005c00500ba00240478683002e026c003800106ae2094005807101c6007c01a400b802e000c04d800500ba023c3418357104a) (ReplayFast.packedGroup 0 0x12000c34e8017000a00240108009000a001c00b800b01ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37485 : (runProg 6 (evenMask 217) (s37485,get4 s37485 0) p37485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h84 h93 h94 h100 h103 h109 h114 h117 h124 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37485 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7849,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5039,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1842 36),Z5633,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u62 Z2774 62),Z6740,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4461 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1079,(R Z5281 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2093 57),(R Z5829 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6897,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,(R Z4802 u27 27),Z493,Z493⟩,⟨Z1322,(R Z5390 u109 109),Z1322,Z1322⟩,⟨Z2254,Z6108,Z2254,Z2254⟩,⟨Z3425,Z7163,Z3425,Z3425⟩⟩,⟨⟨(R Z675 u46 46),(R Z4929 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5499 u27 27) u117 117),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2507,Z6432,Z2507,Z2507⟩,⟨Z3651,Z7562,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z5203,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,(R Z5723 u124 124),Z1931,Z1931⟩,⟨Z2832,Z6786,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),(R Z4665 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R (R Z5308 u117 117) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z5878,Z2177,Z2177⟩,⟨(R u62 Z3192 62),Z6939,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z546,(R (R Z4824 u93 93) u124 124),Z546,Z546⟩,⟨(R u28 Z1410 28),(R (R Z5420 u27 27) u93 93),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6184,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3489,Z7264,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),(R Z4950 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z5535 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6512,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3689,Z7683,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4189,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R Z5225 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1972,Z5758,Z1972,Z1972⟩,⟨(R Z2902 u64 64),Z6855,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4738,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1186,(R Z5333 u93 93),Z1186,Z1186⟩,⟨Z2213,Z5968,Z2213,Z2213⟩,⟨Z3319,Z7018,Z3319,Z3319⟩⟩,⟨⟨Z574,Z4861,Z574,Z574⟩,⟨(R Z1472 u61 61),(R Z5440 u27 27),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,Z6268,Z2401,Z2401⟩,⟨Z3531,Z7340,Z3531,Z3531⟩⟩,⟨⟨Z774,(R Z4972 u93 93),Z774,Z774⟩,⟨(R Z1760 u100 100),(R (R Z5570 u93 93) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,Z6632,Z2646,Z2646⟩,⟨Z3739,Z7791,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4331 u27 27),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,Z5258,Z1025,Z1025⟩,⟨Z2030,(R (R Z5794 u109 109) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z6879,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z477,(R Z4780 u117 117),Z477,Z477⟩,⟨(R u57 Z1242 57),(R Z5369 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z6040,Z2237,Z2237⟩,⟨Z3372,Z7064,Z3372,Z3372⟩⟩,⟨⟨Z606,Z4884,Z606,Z606⟩,⟨(R u63 Z1569 63),(R (R Z5471 u27 27) u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6348,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3594,Z7473,Z3594,Z3594⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5010 u124 124),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u36 Z1825 36),Z5610,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2674 36),Z6700,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3806,Z7829,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z5049 u124 124),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1879,(R Z5643 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2787 62),Z6748,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4543,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1083,(R Z5287 u109 109),Z1083,Z1083⟩,⟨(R u121 Z2119 121),(R (R Z5835 u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6903,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4806 u27 27),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5395 u109 109) u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2258,Z6124,Z2258,Z2258⟩,⟨Z3445,Z7168,Z3445,Z3445⟩⟩,⟨⟨Z679,Z4934,Z679,Z679⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z5504 u27 27) u117 117) u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6448,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3658,Z7605,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R u114 Z908 114),(R (R Z5208 u27 27) u93 93),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1948 u46 46),(R (R Z5730 u109 109) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2848 u39 39),Z6798,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R u1 Z392 1),Z4699,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1128 u94 94),(R Z5316 u27 27),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2186 u122 122),Z5902,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3207 126),Z6947,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z551,Z4831,Z551,Z551⟩,⟨(R u28 (R (R Z1419 u20 20) u27 27) 28),(R (R Z5424 u27 27) u93 93),(R u28 (R (R Z1419 u20 20) u27 27) 28),(R u28 (R (R Z1419 u20 20) u27 27) 28)⟩,⟨Z2313,Z6208,Z2313,Z2313⟩,⟨Z3498,Z7270,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z4956 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5548 u93 93),Z1706,Z1706⟩,⟨Z2620,Z6528,Z2620,Z2620⟩,⟨Z3710,Z7726,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1003 84),(R Z5230 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1976,(R Z5770 u117 117),Z1976,Z1976⟩,⟨Z2911,Z6859,Z2911,Z2911⟩⟩,⟨⟨Z452,(R Z4747 u117 117),Z452,Z452⟩,⟨(R Z1203 u20 20),(R (R Z5338 u93 93) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2220,Z5984,Z2220,Z2220⟩,⟨Z3324,Z7024,Z3324,Z3324⟩⟩,⟨⟨Z581,(R Z4866 u124 124),Z581,Z581⟩,⟨(R u62 Z1510 62),(R (R Z5456 u27 27) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2407 63),Z6284,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3550,Z7385,Z3550,Z3550⟩⟩,⟨⟨Z779,(R (R Z4977 u93 93) u124 124),Z779,Z779⟩,⟨(R Z1791 u39 39),(R (R Z5581 u93 93) u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2657,Z6649,Z2657,Z2657⟩,⟨Z3758,Z7799,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z267,(R Z4359 u27 27),Z267,Z267⟩,⟨Z1041,(R Z5264 u117 117),Z1041,Z1041⟩,⟨(R u36 Z2047 36),(R Z5800 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2954 121),Z6884,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z481,(R Z4785 u93 93),Z481,Z481⟩,⟨(R u121 Z1271 121),(R Z5374 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6056,Z2241,Z2241⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩,⟨⟨Z621,Z4895,Z621,Z621⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R Z5477 u27 27) u117 117),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2484,Z6368,Z2484,Z2484⟩,⟨Z3609,Z7508,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z817 1),(R Z5017 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1829 36),(R Z5615 u124 124),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u84 Z2699 84),Z6713,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3823,Z7835,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R Z5193 u27 27),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1895 u39 39),(R (R Z5648 u117 117) u124 124),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u126 Z2813 126),Z6757,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4601,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1100,Z5293,Z1100,Z1100⟩,⟨(R Z2157 u46 46),(R Z5847 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3032 57),Z6913,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z523,(R (R Z4811 u27 27) u124 124),Z523,Z523⟩,⟨(R Z1388 u92 92),(R Z5401 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2262 36),Z6148,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3454,Z7185,Z3454,Z3454⟩⟩,⟨⟨Z689,Z4939,Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5514 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2589 114),Z6472,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3666,Z7639,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3991 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5213 u27 27),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1954,Z5744,Z1954,Z1954⟩,⟨Z2881,Z6810,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z415 65),(R Z4711 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R Z5320 u27 27),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z5926,Z2194,Z2194⟩,⟨(R u63 Z3230 63),Z6977,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z557,(R Z4836 u124 124),Z557,Z557⟩,⟨Z1455,(R (R (R Z5429 u27 27) u93 93) u124 124),Z1455,Z1455⟩,⟨(R (R Z2320 u46 46) u61 61),Z6224,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,Z7283,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z4961 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1727 36),(R (R Z5555 u93 93) u117 117),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2632,Z6584,Z2632,Z2632⟩,⟨Z3716,Z7771,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4255 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1012 84),Z5236,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5780,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R Z2925 u128 128),Z6866,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z461,(R Z4769 u27 27),Z461,Z461⟩,⟨(R Z1207 u20 20),(R Z5344 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2224,Z6008,Z2224,Z2224⟩,⟨Z3335,Z7030,Z3335,Z3335⟩⟩,⟨⟨Z590,(R Z4872 u117 117),Z590,Z590⟩,⟨(R u62 Z1518 62),(R Z5461 u27 27),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2420 63),Z6300,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3570,Z7393,Z3570,Z3570⟩⟩,⟨⟨Z784,Z4984,Z784,Z784⟩,⟨(R u103 Z1808 103),Z5599,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2661,Z6672,Z2661,Z2661⟩,⟨Z3763,Z7812,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4405 u93 93) u117 117),Z290,Z290⟩,⟨Z1049,Z5270,Z1049,Z1049⟩,⟨(R u103 Z2058 103),(R Z5811 u117 117),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2958 121),Z6888,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z485,(R Z4791 u109 109),Z485,Z485⟩,⟨Z1288,Z5379,Z1288,Z1288⟩,⟨Z2245,Z6076,Z2245,Z2245⟩,⟨Z3386,Z7144,Z3386,Z3386⟩⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z4901 u124 124),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1611 28),(R (R Z5483 u27 27) u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2493,Z6392,Z2493,Z2493⟩,⟨Z3614,Z7538,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z840 65),(R Z5025 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1833 36),(R Z5621 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2731,Z6723,Z2731,Z2731⟩,⟨Z3828,Z7839,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z899 114),Z5198,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1924,(R Z5715 u124 124),Z1924,Z1924⟩,⟨Z2825,Z6763,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4633 u109 109) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z5303 u117 117),Z1105,Z1105⟩,⟨Z2166,(R (R Z5864 u117 117) u124 124),Z2166,Z2166⟩,⟨(R (R Z3069 u124 124) u127 127),Z6927,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4819 u93 93),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1392 u92 92),(R Z5412 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2281,Z6168,Z2281,Z2281⟩,⟨Z3470,Z7201,Z3470,Z3470⟩⟩,⟨⟨(R Z702 u94 94),Z4945,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5519 u93 93) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2602 114),Z6488,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3672,Z7659,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4035 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R Z5219 u27 27),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1963,(R Z5750 u124 124),Z1963,Z1963⟩,⟨Z2888,Z6848,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),(R Z4723 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R (R Z5325 u27 27) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,Z5950,Z2206,Z2206⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6988,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),Z4856,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1464,(R (R Z5435 u27 27) u109 109),Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z6244,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7300,Z3521,Z3521⟩⟩,⟨⟨Z769,(R Z4966 u93 93),Z769,Z769⟩,⟨(R u114 Z1755 114),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2637,Z6600,Z2637,Z2637⟩,⟨Z3733,Z7781,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4299 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5242,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z5786 u124 124),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R Z2930 u128 128),Z6875,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z470,Z4774,Z470,Z470⟩,⟨Z1223,Z5349,Z1223,Z1223⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨Z3352,Z7038,Z3352,Z3352⟩⟩,⟨⟨(R Z597 u92 92),(R Z4878 u109 109),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1553,(R Z5466 u27 27),Z1553,Z1553⟩,⟨Z2454,Z6324,Z2454,Z2454⟩,⟨Z3585,Z7457,Z3585,Z3585⟩⟩,⟨⟨Z803,(R Z4989 u124 124),Z803,Z803⟩,⟨(R u36 Z1821 36),(R Z5604 u117 117),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,Z6684,Z2665,Z2665⟩,⟨Z3792,Z7825,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4443,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5275 u124 124),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z5819 u109 109) u117 117),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z489,Z4796,Z489,Z489⟩,⟨(R u28 Z1299 28),Z5385,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 Z2250 36),Z6088,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3413,Z7154,Z3413,Z3413⟩⟩,⟨⟨Z653,Z4924,Z653,Z653⟩,⟨(R u28 Z1618 28),(R Z5489 u27 27),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2503 u128 128),Z6416,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3644,Z7558,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R Z5031 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1837 36),(R Z5627 u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2741 u61 61),Z6727,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3833,Z7845,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7851,(R u1 Z5 1)⟩,⟨Z859,(R Z5040 u124 124),Z859,Z859⟩,⟨(R u36 Z1844 36),(R Z5634 u117 117),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u62 Z2780 62),Z6743,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4463 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1080,Z5282,Z1080,Z1080⟩,⟨(R u57 Z2095 57),(R (R Z5830 u109 109) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6898,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z500,(R Z4803 u27 27),Z500,Z500⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5392 u109 109),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2255,Z6112,Z2255,Z2255⟩,⟨Z3427,Z7164,Z3427,Z3427⟩⟩,⟨⟨(R Z676 u46 46),Z4930,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5500 u27 27),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6436,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3652,Z7563,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z5204 u117 117),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1934,(R Z5725 u109 109),Z1934,Z1934⟩,⟨(R u63 Z2836 63),Z6788,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4667 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),(R Z5310 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,Z5890,Z2180,Z2180⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6941,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z547,Z4827,Z547,Z547⟩,⟨(R u28 Z1413 28),(R (R Z5421 u27 27) u93 93),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6188,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3491,Z7265,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4952 u27 27) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R (R Z5540 u93 93) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6516,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3696,Z7684,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4191,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z5226 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1973,(R Z5759 u124 124),Z1973,Z1973⟩,⟨(R Z2903 u64 64),Z6856,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z436,Z4742,Z436,Z436⟩,⟨Z1191,(R Z5335 u93 93),Z1191,Z1191⟩,⟨Z2214,Z5972,Z2214,Z2214⟩,⟨Z3320,Z7019,Z3320,Z3320⟩⟩,⟨⟨Z576,Z4863,Z576,Z576⟩,⟨(R u62 Z1504 62),(R (R Z5441 u27 27) u124 124),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2402,Z6272,Z2402,Z2402⟩,⟨Z3545,Z7367,Z3545,Z3545⟩⟩,⟨⟨Z776,(R Z4974 u93 93),Z776,Z776⟩,⟨Z1765,(R (R Z5577 u93 93) u117 117),Z1765,Z1765⟩,⟨Z2649,Z6636,Z2649,Z2649⟩,⟨Z3752,Z7792,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4339 u27 27) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,(R Z5260 u109 109),Z1027,Z1027⟩,⟨(R u36 Z2041 36),Z5797,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2945 57),Z6880,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z478,Z4781,Z478,Z478⟩,⟨(R u57 Z1254 57),Z5370,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2238,Z6044,Z2238,Z2238⟩,⟨Z3373,Z7067,Z3373,Z3373⟩⟩,⟨⟨Z609,(R Z4885 u117 117),Z609,Z609⟩,⟨(R Z1574 u27 27),(R (R Z5473 u27 27) u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6352,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3595,Z7479,Z3595,Z3595⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z5013 u109 109),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u36 Z1826 36),Z5612,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2683 36),Z6704,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3808,Z7830,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5051 u117 117),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1888,Z5644,Z1888,Z1888⟩,⟨(R u62 Z2792 62),Z6749,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4571,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R (R Z5288 u109 109) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R Z5843 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z6909,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4808 u27 27),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1378,Z5398,Z1378,Z1378⟩,⟨(R u36 Z2259 36),Z6128,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3446,Z7169,Z3446,Z3446⟩⟩,⟨⟨Z680,(R Z4935 u124 124),Z680,Z680⟩,⟨Z1659,(R (R Z5506 u27 27) u124 124),Z1659,Z1659⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6452,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3661,Z7607,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z909 114),(R Z5209 u27 27),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1949 u46 46),(R Z5734 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u103 Z2857 103),Z6799,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4701 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z5317 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u122 122),Z5906,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6954,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u28 Z552 28),Z4833,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z5426 u27 27) u93 93),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6212,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,Z7273,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z4957 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5549 u93 93) u124 124),Z1712,Z1712⟩,⟨Z2623,Z6532,Z2623,Z2623⟩,⟨Z3712,Z7727,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4235,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1006 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5771,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z2914,Z6861,Z2914,Z2914⟩⟩,⟨⟨Z453,Z4748,Z453,Z453⟩,⟨(R Z1204 u20 20),Z5341,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2221,Z5988,Z2221,Z2221⟩,⟨Z3325,Z7027,Z3325,Z3325⟩⟩,⟨⟨Z583,(R Z4868 u109 109),Z583,Z583⟩,⟨(R u62 Z1513 62),(R Z5457 u27 27),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u63 Z2411 63),Z6288,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3563,Z7389,Z3563,Z3563⟩⟩,⟨⟨Z780,Z4980,Z780,Z780⟩,⟨(R u103 Z1802 103),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2658,Z6652,Z2658,Z2658⟩,⟨Z3759,Z7801,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4363 u27 27) u124 124),Z268,Z268⟩,⟨Z1044,Z5265,Z1044,Z1044⟩,⟨(R u36 Z2048 36),(R Z5807 u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z482,Z4788,Z482,Z482⟩,⟨(R u121 Z1276 121),Z5375,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z6060,Z2242,Z2242⟩,⟨Z3382,Z7094,Z3382,Z3382⟩⟩,⟨⟨Z623,(R Z4896 u124 124),Z623,Z623⟩,⟨Z1606,(R Z5478 u27 27),Z1606,Z1606⟩,⟨Z2487,Z6376,Z2487,Z2487⟩,⟨Z3610,Z7518,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),Z5018,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1830 36),(R Z5617 u109 109),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6714,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,⟨Z3824,Z7836,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z5194 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1897 u39 39),(R Z5650 u124 124),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6759,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4603,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1101,(R Z5294 u117 117),Z1101,Z1101⟩,⟨(R Z2159 u46 46),(R (R Z5848 u117 117) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3058 121),Z6915,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z529,(R Z4813 u93 93),Z529,Z529⟩,⟨(R Z1389 u92 92),(R Z5408 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,Z6152,Z2269,Z2269⟩,⟨Z3456,Z7187,Z3456,Z3456⟩⟩,⟨⟨Z691,Z4941,Z691,Z691⟩,⟨(R u1 Z1677 1),(R Z5516 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2590 114),Z6476,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3668,Z7642,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4021,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z5214 u27 27) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,(R Z5745 u124 124),Z1955,Z1955⟩,⟨Z2882,Z6811,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4713 u117 117) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R Z5322 u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z5930,Z2196,Z2196⟩,⟨(R u63 Z3231 63),Z6978,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u28 Z558 28),Z4850,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1458,(R Z5432 u27 27),Z1458,Z1458⟩,⟨(R u126 Z2386 126),Z6232,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,Z7285,Z3506,Z3506⟩⟩,⟨⟨Z758,(R (R Z4962 u27 27) u117 117),Z758,Z758⟩,⟨Z1743,(R (R Z5557 u93 93) u124 124),Z1743,Z1743⟩,⟨Z2634,Z6592,Z2634,Z2634⟩,⟨Z3718,Z7775,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4271,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1015 84),Z5238,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5781 u124 124),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R Z2926 u128 128),Z6867,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z462,(R Z4770 u93 93),Z462,Z462⟩,⟨(R Z1208 u20 20),Z5345,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2225,Z6012,Z2225,Z2225⟩,⟨Z3337,Z7031,Z3337,Z3337⟩⟩,⟨⟨(R Z593 u92 92),Z4873,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1519 62),(R (R Z5462 u27 27) u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2423 u39 39),Z6304,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3581,Z7437,Z3581,Z3581⟩⟩,⟨⟨Z796,Z4986,Z796,Z796⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5600 u109 109),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2662,Z6676,Z2662,Z2662⟩,⟨Z3784,Z7813,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4407 u93 93) u117 117),Z291,Z291⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5272,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u103 Z2059 103),(R (R Z5812 u117 117) u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2959 121),Z6889,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z486,Z4792,Z486,Z486⟩,⟨(R u28 Z1289 28),(R Z5380 u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2246,Z6080,Z2246,Z2246⟩,⟨Z3388,Z7146,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z4921,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u28 Z1612 28),(R (R (R Z5484 u27 27) u109 109) u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2495,Z6400,Z2495,Z2495⟩,⟨Z3615,Z7548,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z843 65),Z5026,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1834 36),Z5622,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2735,Z6724,Z2735,Z2735⟩,⟨Z3829,Z7840,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z5199,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,(R Z5717 u109 109),Z1925,Z1925⟩,⟨Z2826,Z6764,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),Z4653,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z5304,Z1108,Z1108⟩,⟨Z2171,(R Z5866 u124 124),Z2171,Z2171⟩,⟨(R u28 Z3081 28),Z6928,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4821 u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1393,(R (R Z5413 u117 117) u124 124),Z1393,Z1393⟩,⟨(R (R Z2289 u100 100) u124 124),Z6172,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3471,Z7237,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),Z4947,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5532 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6492,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3674,Z7679,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4063 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R (R Z5220 u27 27) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1965,(R Z5753 u109 109),Z1965,Z1965⟩,⟨Z2897,Z6849,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),Z4734,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z5327 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z5956,Z2207,Z2207⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7004,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4857 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1469 u61 61),(R Z5436 u27 27),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2393 126),Z6248,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z7302,Z3522,Z3522⟩⟩,⟨⟨Z770,(R Z4968 u93 93),Z770,Z770⟩,⟨Z1756,(R (R Z5563 u93 93) u109 109),Z1756,Z1756⟩,⟨Z2638,Z6604,Z2638,Z2638⟩,⟨Z3735,Z7783,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4303,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5243 u117 117),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5791 u109 109),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u57 Z2933 57),Z6876,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z472,Z4775,Z472,Z472⟩,⟨(R u84 Z1226 84),(R Z5350 u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2234,Z6028,Z2234,Z2234⟩,⟨Z3353,Z7048,Z3353,Z3353⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4879 u109 109) u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u63 Z1557 63),(R Z5468 u27 27),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2459,Z6328,Z2459,Z2459⟩,⟨Z3586,Z7458,Z3586,Z3586⟩⟩,⟨⟨(R (R Z805 u72 72) u79 79),(R Z5004 u109 109),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R u36 Z1822 36),Z5605,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,Z6685,Z2666,Z2666⟩,⟨Z3801,Z7826,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4451,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1076,(R Z5277 u109 109),Z1076,Z1076⟩,⟨Z2083,(R Z5820 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z490,(R Z4797 u124 124),Z490,Z490⟩,⟨(R u28 Z1300 28),(R Z5386 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2251 36),Z6092,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3415,Z7156,Z3415,Z3415⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u28 Z1623 28),(R (R Z5490 u27 27) u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2504 u128 128),Z6420,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3645,Z7559,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5034 u109 109) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1838 36),(R (R Z5628 u109 109) u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2743 u61 61),Z6729,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3835,Z7846,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5047 u117 117),Z864,Z864⟩,⟨Z1871,Z5635,Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6744,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4535,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1081,(R Z5283 u124 124),Z1081,Z1081⟩,⟨(R u121 Z2112 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨(R Z514 u27 27),(R Z4804 u27 27),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5393 u109 109) u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2256 36),Z6116,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3428,Z7165,Z3428,Z3428⟩⟩,⟨⟨(R Z677 u46 46),Z4932,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5501 u27 27) u124 124),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2521 57),Z6440,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3653,Z7566,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5205,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1937,(R (R Z5728 u109 109) u117 117),Z1937,Z1937⟩,⟨(R u63 Z2840 63),Z6789,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z387,(R Z4693 u117 117),Z387,Z387⟩,⟨(R Z1126 u94 94),(R (R Z5313 u27 27) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u122 122),Z5894,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3197 126),Z6942,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z548,Z4828,Z548,Z548⟩,⟨(R u28 (R (R Z1415 u20 20) u27 27) 28),(R (R Z5422 u27 27) u93 93),(R u28 (R (R Z1415 u20 20) u27 27) 28),(R u28 (R (R Z1415 u20 20) u27 27) 28)⟩,⟨Z2306,Z6192,Z2306,Z2306⟩,⟨Z3493,Z7266,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z714 7),(R Z4953 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5544 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6520,Z2613,Z2613⟩,⟨Z3707,Z7685,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4195 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1000 84),(R (R Z5227 u93 93) u109 109),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1974,(R (R Z5766 u109 109) u124 124),Z1974,Z1974⟩,⟨(R Z2904 u64 64),Z6857,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z440,Z4744,Z440,Z440⟩,⟨Z1197,(R (R Z5336 u93 93) u117 117),Z1197,Z1197⟩,⟨Z2217,Z5976,Z2217,Z2217⟩,⟨Z3321,Z7021,Z3321,Z3321⟩⟩,⟨⟨Z577,(R Z4864 u117 117),Z577,Z577⟩,⟨(R u62 Z1507 62),(R Z5454 u27 27),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2404 63),Z6276,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3546,Z7369,Z3546,Z3546⟩⟩,⟨⟨Z777,(R (R Z4975 u93 93) u117 117),Z777,Z777⟩,⟨(R u36 Z1768 36),(R Z5578 u93 93),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2652,Z6644,Z2652,Z2652⟩,⟨Z3754,Z7793,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z247,(R Z4351 u27 27),Z247,Z247⟩,⟨Z1032,Z5261,Z1032,Z1032⟩,⟨(R u36 Z2042 36),(R Z5798 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z479,(R Z4782 u124 124),Z479,Z479⟩,⟨(R u121 Z1265 121),(R Z5371 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z6048,Z2239,Z2239⟩,⟨Z3375,Z7075,Z3375,Z3375⟩⟩,⟨⟨Z615,Z4886,Z615,Z615⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5474 u27 27),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6356,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3596,Z7484,Z3596,Z3596⟩⟩,⟨⟨Z811,Z5014,Z811,Z811⟩,⟨(R u36 Z1827 36),(R Z5613 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u114 Z2693 114),Z6708,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3818,Z7833,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5052 u117 117) u124 124),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1893 u39 39),(R Z5645 u124 124),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6751,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4575 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1090,(R Z5289 u109 109),Z1090,Z1090⟩,⟨(R u121 Z2125 121),Z5844,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6911,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4809 u27 27) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1379,(R Z5399 u117 117),Z1379,Z1379⟩,⟨(R u36 Z2260 36),Z6136,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3447,Z7172,Z3447,Z3447⟩⟩,⟨⟨Z683,(R Z4937 u27 27),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5512 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6460,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7613,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z910 114),(R Z5211 u27 27),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1950 u46 46),Z5735,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6801,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4703 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1135 7),(R Z5318 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u122 122),Z5910,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z3228 63),Z6955,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4834 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1449,(R (R (R Z5427 u27 27) u93 93) u117 117),Z1449,Z1449⟩,⟨(R (R Z2318 u46 46) u61 61),Z6216,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z7274,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4958 u27 27) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1714 36),(R (R Z5551 u93 93) u109 109),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2630,Z6576,Z2630,Z2630⟩,⟨Z3713,Z7729,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5232 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5772 u124 124),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2917,Z6864,Z2917,Z2917⟩⟩,⟨⟨Z456,(R Z4749 u124 124),Z456,Z456⟩,⟨(R Z1205 u20 20),Z5342,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2222,Z5996,Z2222,Z2222⟩,⟨Z3326,Z7028,Z3326,Z3326⟩⟩,⟨⟨Z585,Z4869,Z585,Z585⟩,⟨(R u62 Z1515 62),(R Z5459 u27 27),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2413 63),Z6292,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3564,Z7391,Z3564,Z3564⟩⟩,⟨⟨Z781,Z4981,Z781,Z781⟩,⟨(R u103 Z1803 103),(R (R Z5584 u93 93) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2659,Z6656,Z2659,Z2659⟩,⟨Z3760,Z7808,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4391 u93 93) u109 109),Z269,Z269⟩,⟨Z1046,(R Z5266 u124 124),Z1046,Z1046⟩,⟨(R u36 Z2049 36),Z5808,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2956 121),Z6886,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,Z4789,Z483,Z483⟩,⟨(R u121 Z1277 121),Z5377,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z6068,Z2243,Z2243⟩,⟨Z3384,Z7106,Z3384,Z3384⟩⟩,⟨⟨Z624,(R Z4898 u117 117),Z624,Z624⟩,⟨(R u28 Z1607 28),(R (R Z5479 u27 27) u124 124),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2489,Z6380,Z2489,Z2489⟩,⟨Z3611,Z7534,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z828 1),(R Z5019 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1831 36),Z5618,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2722,Z6715,Z2722,Z2722⟩,⟨Z3826,Z7837,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 (R u84 Z894 84) 114),Z5195,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u103 Z1898 103),(R Z5713 u117 117),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6760,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4607 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1102,Z5295,Z1102,Z1102⟩,⟨(R Z2161 u46 46),(R Z5850 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3059 121),Z6918,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,(R Z4815 u93 93),Z535,Z535⟩,⟨(R Z1390 u92 92),Z5409,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2272,Z6156,Z2272,Z2272⟩,⟨Z3458,Z7198,Z3458,Z3458⟩⟩,⟨⟨(R Z699 u94 94),Z4942,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1678 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u114 Z2596 114),Z6480,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3670,Z7655,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5217 u27 27),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1957,(R Z5747 u117 117),Z1957,Z1957⟩,⟨Z2884,Z6813,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4715 u117 117) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R (R Z5323 u27 27) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z5934,Z2198,Z2198⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6979,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z560 28),Z4852,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1459,(R Z5433 u27 27),Z1459,Z1459⟩,⟨(R u126 Z2388 126),Z6236,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,Z7288,Z3517,Z3517⟩⟩,⟨⟨Z762,(R Z4963 u27 27),Z762,Z762⟩,⟨(R u114 Z1744 114),(R (R Z5559 u93 93) u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2635,Z6596,Z2635,Z2635⟩,⟨Z3719,Z7777,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,Z4295,Z141,Z141⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5239 u109 109),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5783 u117 117),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R Z2928 u128 128),Z6869,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z467,Z4771,Z467,Z467⟩,⟨(R u84 Z1219 84),Z5347,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2228,Z6016,Z2228,Z2228⟩,⟨Z3341,Z7032,Z3341,Z3341⟩⟩,⟨⟨(R Z595 u92 92),(R Z4874 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1520 62),(R Z5464 u27 27),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u103 Z2432 103),Z6308,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3582,Z7440,Z3582,Z3582⟩⟩,⟨⟨Z797,(R Z4987 u117 117),Z797,Z797⟩,⟨(R u36 Z1819 36),Z5601,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2663,Z6680,Z2663,Z2663⟩,⟨Z3787,Z7823,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z292,(R Z4411 u93 93),Z292,Z292⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5273 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u103 Z2064 103),(R Z5814 u124 124),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2960 121),Z6890,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z487,Z4794,Z487,Z487⟩,⟨(R u28 Z1290 28),(R Z5382 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2247 36),Z6081,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3390,Z7147,Z3390,Z3390⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z4922 u27 27),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1614,(R (R Z5485 u27 27) u109 109),Z1614,Z1614⟩,⟨Z2498,Z6404,Z2498,Z2498⟩,⟨Z3619,Z7551,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R Z5027 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1835 36),(R Z5623 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2738,Z6725,Z2738,Z2738⟩,⟨Z3830,Z7843,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R Z5200 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1927,Z5718,Z1927,Z1927⟩,⟨(R u63 Z2827 63),Z6774,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4655,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R Z5305 u124 124),Z1114,Z1114⟩,⟨Z2173,(R (R Z5869 u117 117) u124 124),Z2173,Z2173⟩,⟨(R u28 Z3091 28),Z6932,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4822 u93 93) u117 117),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u28 Z1406 28),(R Z5415 u124 124),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2290 u100 100),Z6176,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3473,Z7260,Z3473,Z3473⟩⟩,⟨⟨(R Z704 u94 94),(R Z4948 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5533 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6500,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3675,Z7681,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R Z5222 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1968,Z5754,Z1968,Z1968⟩,⟨(R Z2899 u64 64),Z6851,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4735,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z5329 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,Z5960,Z2210,Z2210⟩,⟨Z3317,Z7005,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z566 28),Z4859,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1470 u61 61),(R Z5438 u27 27),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2394 126),Z6252,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z7303,Z3524,Z3524⟩⟩,⟨⟨Z771,(R Z4969 u93 93),Z771,Z771⟩,⟨(R u114 Z1757 114),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2642,Z6620,Z2642,Z2642⟩,⟨Z3737,Z7787,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4317 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5244,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R Z5792 u109 109) u117 117),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z2935 57),Z6877,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z473,(R Z4776 u109 109),Z473,Z473⟩,⟨(R (R Z1232 u72 72) u87 87),Z5366,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2235,Z6032,Z2235,Z2235⟩,⟨Z3355,Z7061,Z3355,Z3355⟩⟩,⟨⟨Z599,(R Z4880 u109 109),Z599,Z599⟩,⟨(R u63 Z1562 63),(R (R Z5469 u27 27) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2463,Z6332,Z2463,Z2463⟩,⟨Z3589,Z7460,Z3589,Z3589⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5005,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u36 Z1823 36),(R Z5606 u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2671,Z6688,Z2671,Z2671⟩,⟨Z3803,Z7827,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4453 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1077,Z5278,Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R (R Z5821 u109 109) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6895,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z491,(R (R Z4799 u27 27) u93 93),Z491,Z491⟩,⟨(R u28 Z1302 28),Z5387,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2252,Z6100,Z2252,Z2252⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨(R Z1630 u64 64),(R Z5491 u27 27),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2505 u128 128),Z6424,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3647,Z7560,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),Z5037,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1839 36),(R Z5629 u109 109),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2744 u61 61),Z6731,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3839,Z7847,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z5048,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1876,(R Z5636 u124 124),Z1876,Z1876⟩,⟨(R u62 Z2786 62),Z6746,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4539 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5285 u109 109),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6900,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z515,(R (R Z4805 u27 27) u109 109),Z515,Z515⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5394 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u36 Z2257 36),Z6120,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3443,Z7167,Z3443,Z3443⟩⟩,⟨⟨(R Z678 u46 46),(R Z4933 u117 117),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5503 u27 27) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6444,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3656,Z7574,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3883,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z907,(R Z5206 u124 124),Z907,Z907⟩,⟨(R Z1945 u46 46),(R Z5729 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u63 Z2843 63),Z6791,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4695 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1127 u94 94),(R Z5314 u27 27),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u122 122),Z5898,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3198 126),Z6946,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4829,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R (R Z1416 u20 20) u27 27) 28),(R (R (R Z5423 u27 27) u93 93) u109 109),(R u28 (R (R Z1416 u20 20) u27 27) 28),(R u28 (R (R Z1416 u20 20) u27 27) 28)⟩,⟨Z2310,Z6200,Z2310,Z2310⟩,⟨Z3495,Z7267,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z716 7),(R Z4955 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5546 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6524,Z2619,Z2619⟩,⟨Z3708,Z7701,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4201,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R Z5228 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1975,Z5769,Z1975,Z1975⟩,⟨Z2910,Z6858,Z2910,Z2910⟩⟩,⟨⟨Z450,Z4746,Z450,Z450⟩,⟨Z1198,(R Z5337 u93 93),Z1198,Z1198⟩,⟨Z2219,Z5980,Z2219,Z2219⟩,⟨Z3322,Z7022,Z3322,Z3322⟩⟩,⟨⟨Z579,Z4865,Z579,Z579⟩,⟨(R u62 Z1509 62),(R Z5455 u27 27),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2405,Z6280,Z2405,Z2405⟩,⟨Z3547,Z7373,Z3547,Z3547⟩⟩,⟨⟨Z778,(R Z4976 u93 93),Z778,Z778⟩,⟨(R u36 Z1773 36),(R (R Z5579 u93 93) u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2655,Z6648,Z2655,Z2655⟩,⟨Z3756,Z7798,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4355 u27 27) u117 117),Z261,Z261⟩,⟨Z1038,Z5263,Z1038,Z1038⟩,⟨Z2044,Z5799,Z2044,Z2044⟩,⟨(R (R u57 Z2948 57) u61 61),Z6882,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z480,(R Z4784 u27 27),Z480,Z480⟩,⟨(R u121 Z1270 121),Z5373,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z6052,Z2240,Z2240⟩,⟨Z3376,Z7077,Z3376,Z3376⟩⟩,⟨⟨Z620,(R Z4887 u124 124),Z620,Z620⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5476 u27 27),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6360,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3602,Z7485,Z3602,Z3602⟩⟩,⟨⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1828 36),Z5614,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6712,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,⟨Z3821,Z7834,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z5054 u124 124),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1894 u39 39),(R Z5647 u117 117),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z2812 126),Z6756,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4595,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1098,(R (R Z5290 u109 109) u124 124),Z1098,Z1098⟩,⟨Z2136,(R Z5845 u124 124),Z2136,Z2136⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6912,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z522,(R Z4810 u27 27),Z522,Z522⟩,⟨Z1384,Z5400,Z1384,Z1384⟩,⟨Z2261,Z6144,Z2261,Z2261⟩,⟨Z3451,Z7179,Z3451,Z3451⟩⟩,⟨⟨Z687,(R Z4938 u93 93),Z687,Z687⟩,⟨(R u1 Z1666 1),(R (R Z5513 u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6468,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7628,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3989 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5212 u27 27),Z917,Z917⟩,⟨Z1951,(R Z5736 u124 124),Z1951,Z1951⟩,⟨Z2878,Z6802,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z405 1),(R Z4709 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1137 7),(R (R Z5319 u27 27) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z5918,Z2189,Z2189⟩,⟨(R u63 Z3229 63),Z6974,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u28 Z556 28),Z4835,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1450,(R (R Z5428 u27 27) u93 93),Z1450,Z1450⟩,⟨(R (R Z2319 u46 46) u61 61),Z6220,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R Z4959 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1723 36),(R Z5552 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2631,Z6580,Z2631,Z2631⟩,⟨Z3715,Z7769,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4243,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1009 84),(R (R Z5233 u93 93) u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5779 u117 117),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2923,Z6865,Z2923,Z2923⟩⟩,⟨⟨Z459,Z4768,Z459,Z459⟩,⟨Z1206,Z5343,Z1206,Z1206⟩,⟨Z2223,Z6004,Z2223,Z2223⟩,⟨Z3333,Z7029,Z3333,Z3333⟩⟩,⟨⟨Z587,Z4871,Z587,Z587⟩,⟨(R u62 Z1516 62),(R (R Z5460 u27 27) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2417 63),Z6296,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3566,Z7392,Z3566,Z3566⟩⟩,⟨⟨Z783,(R Z4983 u109 109),Z783,Z783⟩,⟨Z1805,Z5598,Z1805,Z1805⟩,⟨Z2660,Z6664,Z2660,Z2660⟩,⟨Z3762,Z7810,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z270,(R Z4403 u93 93),Z270,Z270⟩,⟨Z1047,Z5268,Z1047,Z1047⟩,⟨(R Z2054 u39 39),(R Z5809 u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4790,Z484,Z484⟩,⟨(R Z1282 u93 93),(R Z5378 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u36 Z2244 36),Z6073,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3385,Z7115,Z3385,Z3385⟩⟩,⟨⟨Z625,(R (R Z4899 u117 117) u124 124),Z625,Z625⟩,⟨Z1609,(R (R Z5481 u27 27) u109 109),Z1609,Z1609⟩,⟨Z2491,Z6384,Z2491,Z2491⟩,⟨Z3613,Z7535,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z830 1),Z5022,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1832 36),Z5620,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2729,Z6716,Z2729,Z2729⟩,⟨Z3827,Z7838,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z897 114),Z5197,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5714,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6762,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4631 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R Z5296 u124 124),Z1103,Z1103⟩,⟨(R Z2162 u46 46),(R Z5863 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3060 121),Z6925,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4818 u93 93) u109 109),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1391 u92 92),(R Z5410 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2275,Z6160,Z2275,Z2275⟩,⟨Z3469,Z7200,Z3469,Z3469⟩⟩,⟨⟨(R Z701 u94 94),(R Z4944 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5518 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2598 114),Z6484,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3671,Z7656,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4031,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z943 u27 27),(R (R Z5218 u27 27) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1961,(R (R Z5748 u117 117) u124 124),Z1961,Z1961⟩,⟨Z2885,Z6824,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),(R Z4721 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R Z5324 u27 27),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z5942,Z2200,Z2200⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6980,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4855 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1461,(R Z5434 u27 27),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z6240,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7289,Z3519,Z3519⟩⟩,⟨⟨Z768,(R (R Z4964 u27 27) u124 124),Z768,Z768⟩,⟨(R u114 Z1746 114),(R (R Z5561 u93 93) u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2636,Z6597,Z2636,Z2636⟩,⟨Z3722,Z7778,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4297 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5240,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R (R Z5784 u117 117) u124 124),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R Z2929 u128 128),Z6874,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z469,Z4773,Z469,Z469⟩,⟨(R u84 Z1221 84),(R Z5348 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩,⟨⟨(R Z596 u92 92),(R Z4876 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1521,(R (R Z5465 u27 27) u109 109),Z1521,Z1521⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6316,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3583,Z7456,Z3583,Z3583⟩⟩,⟨⟨Z800,Z4988,Z800,Z800⟩,⟨(R u36 Z1820 36),Z5603,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2664,Z6681,Z2664,Z2664⟩,⟨Z3789,Z7824,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z293,Z4441,Z293,Z293⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5274,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2070,(R Z5818 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z488,(R Z4795 u117 117),Z488,Z488⟩,⟨(R u28 Z1291 28),Z5383,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,Z6084,Z2248,Z2248⟩,⟨Z3412,Z7148,Z3412,Z3412⟩⟩,⟨⟨Z652,(R Z4923 u93 93),Z652,Z652⟩,⟨(R u28 Z1617 28),(R (R (R Z5486 u27 27) u109 109) u124 124),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2501 u128 128),Z6408,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3620,Z7557,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R Z5029 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1836 36),(R Z5625 u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2740 u61 61),Z6726,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3831,Z7844,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5201,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1928,Z5722,Z1928,Z1928⟩,⟨(R u63 Z2830 63),Z6785,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4659 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,(R Z5307 u117 117),Z1118,Z1118⟩,⟨Z2175,Z5874,Z2175,Z2175⟩,⟨(R Z3092 u64 64),Z6933,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4823 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1407 28),(R (R Z5418 u27 27) u93 93),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6180,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3488,Z7262,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z707 7),Z4949,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6508,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3677,Z7682,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4107 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5224 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1971,(R Z5757 u117 117),Z1971,Z1971⟩,⟨(R Z2900 u64 64),Z6852,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4736 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5332 u93 93) u109 109),Z1182,Z1182⟩,⟨Z2212,Z5964,Z2212,Z2212⟩,⟨Z3318,Z7008,Z3318,Z3318⟩⟩,⟨⟨Z573,(R Z4860 u109 109),Z573,Z573⟩,⟨(R Z1471 u61 61),(R (R Z5439 u27 27) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2396 u109 109),Z6260,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3528,Z7306,Z3528,Z3528⟩⟩,⟨⟨Z773,(R (R Z4971 u93 93) u109 109),Z773,Z773⟩,⟨(R u114 Z1758 114),(R Z5569 u93 93),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2643,Z6628,Z2643,Z2643⟩,⟨Z3738,Z7790,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4319 u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5245 u124 124),Z1023,Z1023⟩,⟨(R u103 Z2024 103),(R Z5793 u109 109),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2939 57),Z6878,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z476,Z4777,Z476,Z476⟩,⟨Z1235,Z5368,Z1235,Z1235⟩,⟨Z2236,Z6036,Z2236,Z2236⟩,⟨Z3357,Z7063,Z3357,Z3357⟩⟩,⟨⟨Z602,(R (R Z4881 u109 109) u124 124),Z602,Z602⟩,⟨(R u63 Z1568 63),(R Z5470 u27 27),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2472,Z6340,Z2472,Z2472⟩,⟨Z3591,Z7470,Z3591,Z3591⟩⟩,⟨⟨(R Z807 u79 79),Z5007,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u36 Z1824 36),Z5608,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2672 36),Z6692,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3805,Z7828,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4455 u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1078,Z5280,Z1078,Z1078⟩,⟨(R u57 Z2089 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6896,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z492,(R Z4800 u27 27),Z492,Z492⟩,⟨Z1313,(R Z5388 u124 124),Z1313,Z1313⟩,⟨(R u36 Z2253 36),Z6104,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3424,Z7160,Z3424,Z3424⟩⟩,⟨⟨Z663,Z4928,Z663,Z663⟩,⟨Z1640,(R (R Z5492 u27 27) u124 124),Z1640,Z1640⟩,⟨(R Z2506 u128 128),Z6428,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3649,Z7561,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R Z5038 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1840 36),(R (R Z5630 u109 109) u124 124),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2772,Z6733,Z2772,Z2772⟩,⟨Z3840,Z7848,Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37485 ok37485)
