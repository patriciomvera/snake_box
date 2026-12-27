import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s38753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 936857579513495620) (lf 90117)) (node (lf 29139809902597) (lf 7822320292945868685340) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736550504451858498) (lf 8486529200181396406336) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 135805324288199) (lf 828755799320117260) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 954868679756480552) (lf 103915460059301) (lf 103915460059301)) (node (lf 129756332400842) (lf 139652204838996) (lf 129756332400842) (lf 129756332400842)) (node (lf 17114718439) (lf 7674737328758622568468) (lf 17114718439) (lf 17114718439))) (node (node (lf 3556941843) (lf 112155286732811) (lf 3556941843) (lf 3556941843)) (node (lf 12550824083) (lf 8043699245025388494892) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109332) (lf 1103500666028621846) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1007675) (lf 7453250302382673575962) (lf 1007675) (lf 1007675))) (node (node (lf 86322065875085) (lf 1138774) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117051) (lf 1026940568519524404) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530023070) (lf 1103490773108179006) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293463) (lf 891802890871013412) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3375445) (lf 8560262136579375169606) (lf 1204359)) (node (lf 10847144907794660253730) (lf 8486457122796149047324) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 4899528773) (lf 8486457146985404858440) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 828744804740546580) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 85770967089180) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 14227767336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 136354072559706) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 720658408315027478) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 900822189115768890) (lf 5838725143) (lf 5838725143)) (node (lf 12013854871) (lf 125355869110316) (lf 12013854871) (lf 12013854871)) (node (lf 66526426882121) (lf 1103486373316771876) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902398014) (lf 7305649331493499338784) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080595991) (lf 1144050654123114616) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 9150449853951027707962) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 1103509466014089296) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 936849888703545382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 7046832169) (lf 136349911810076) (lf 7046832169) (lf 7046832169)) (node (lf 128107668971721) (lf 8043735291414593568844) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 7969714097152671875092) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2214731789) (lf 1144000075715018763) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 837764092583641132) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 792710508485935116) (lf 14027448525) (lf 14027448525)) (node (lf 958549) (lf 6494019608349008805910) (lf 958549) (lf 958549))) (node (node (lf 50029859676187) (lf 1116998270033264704) (lf 50029859676187) (lf 50029859676187)) (node (lf 32439015923739) (lf 900825483422728244) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 1103490771497566246) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105593) (lf 999887084515262496) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104918) (lf 7822194192156302082076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545760) (lf 116560715481146) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139264549) (lf 7305577262904345001996) (lf 57731139264549) (lf 57731139264549)) (node (lf 3522861) (lf 972870983906525226) (lf 3522861) (lf 3522861)))) (node (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 112155286732840) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 136353133035596) (lf 13893198019) (lf 13893198019)) (node (lf 130857051963562) (lf 7969786154746709934100) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1204243) (lf 900814492802809900) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 9371783753541599313964) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1103486372243030036) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 7969930271034297679894) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539944263818) (lf 981896874993221643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 1035940071326974004) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 134701986119728) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 7453250307880231714852) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 1116978477548339228) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128323) (lf 136351925076026) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892455) (lf 693631312992616460) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 118759604551748) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 1044946171204288580) (lf 286731)) (node (lf 88255274378863047984037892) (lf 109961632350236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520195) (lf 139650862661696) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526567) (lf 8560081960708442816524) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 954873077803057192) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756332400780) (lf 1144034160575987798) (lf 129756332400780) (lf 129756332400780)) (node (lf 17114718383) (lf 7674755343157132083220) (lf 17114718383) (lf 17114718383))) (node (node (lf 5704687637) (lf 5771788299) (lf 5704687637) (lf 5704687637)) (node (lf 1387172460461588500) (lf 954857684774584364) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232775720983) (lf 1103473178908606496) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711434936395595868) (lf 855785094605422618) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 103914654638221) (lf 14630469643) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200686117039) (lf 15301640244) (lf 140200686117039) (lf 140200686117039)) (node (lf 17248805073) (lf 134704133701700) (lf 17248805073) (lf 17248805073)) (node (lf 3195163) (lf 8191327236412815376420) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 11745419427) (lf 981870486714236956) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 13422477384) (lf 7047028807) (lf 7047028807)) (node (lf 57731273269289) (lf 7969669061156398088212) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302667) (lf 837755301926486044) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 704552) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 139653278580836) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 8560009908611962896406) (lf 2007267) (lf 2007267))) (node (node (lf 2214780949) (lf 954865384644313146) (lf 2214780949) (lf 2214780949)) (node (lf 16577257623) (lf 136350985551916) (lf 16577257623) (lf 16577257623)) (node (lf 5973385289) (lf 909817292937314340) (lf 5973385289) (lf 5973385289)) (node (lf 141304358756543) (lf 828753601639006240) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375596055) (lf 864776894657396764) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 109963645616186) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 1103509466953613406) (lf 6913024035) (lf 6913024035)) (node (lf 3260711) (lf 1071957877524906022) (lf 3260711) (lf 3260711)))) (node (node (node (lf 90169886736517) (lf 3391845) (lf 90169886736517) (lf 90169886736517)) (node (lf 10994466657705893576714) (lf 864785690750451752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127557845983430) (lf 9371900864724097204300) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040960227) (lf 6493992585651732906004) (lf 16040960227) (lf 16040960227))) (node (node (lf 401425) (lf 109960491499560) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 981879282806980652) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 909804098797781004) (lf 14027432081) (lf 14027432081)) (node (lf 2007253) (lf 891813891356016662) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897477251082) (lf 109960223178824) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104749883086422042) (lf 918844280247222324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 1103503965637296166) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3187075) (lf 8560181050895361425440) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808796176) (lf 8486276978811053899804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 1026922976333447226) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 8191020978444014092300) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260721) (lf 891813893100847152) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1663115) (lf 3359091) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 125351036878888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 14227783764) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 891813891221798932) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422773267) (lf 981879282806915083) (lf 3422773267) (lf 3422773267)) (node (lf 97318457409680) (lf 864785692227010604) (lf 97318457409680) (lf 97318457409680)) (node (lf 51132995624981) (lf 1103500665894404116) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988264583272) (lf 6272613645666841002010) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888236565) (lf 1144026463994478603) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 116554004594740) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1103503966308384816) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 7010555471708161441828) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 837755298369716252) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 109964048269376) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 8559982881516640485388) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309887) (lf 972886383511928902) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 999917870841004100) (lf 548899)) (node (lf 125355869642914) (lf 8043699236229295472668) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 8043699260418551283784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 891789696731480076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 954875276826345512) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 15435874390) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 6272586621870053474326) (lf 1007735) (lf 1007735))) (node (node (lf 85771907383428) (lf 1105972) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819308711) (lf 9150539918246993887276) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038939215151174) (lf 1103490771094913056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 1044919782925172762) (lf 2007277) (lf 2007277))) (node (node (lf 846764701413228684) (lf 15301640203) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325179) (lf 1144040757645852724) (lf 17114325179) (lf 17114325179)) (node (lf 14564335777) (lf 134706147213380) (lf 14564335777) (lf 14564335777)) (node (lf 3326235) (lf 7305703377987562766374) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 8412697168098940895260) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028805) (lf 8486529204579442917448) (lf 7047028805) (lf 7047028805)) (node (lf 66527500509225) (lf 828747003763834900) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433735) (lf 918820090991050763) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 14630469672) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 139654620758136) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 738672806824542230) (lf 2023635) (lf 2023635))) (node (node (lf 5972959255) (lf 1026922976333217803) (lf 5972959255) (lf 5972959255)) (node (lf 1107986675349635222) (lf 918836583665713204) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564368585) (lf 1103512761596231716) (lf 14564368585) (lf 14564368585)) (node (lf 140203773386943) (lf 7305703374689027883040) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819112095) (lf 1026906483658653724) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 8412634134196832010298) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 5903624713299868942348) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 7969885243834116915238) (lf 3162411) (lf 3162411)))) (node (node (node (lf 598021) (lf 3539301) (lf 598021) (lf 598021)) (node (lf 11745468587) (lf 94563771711528) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 8412697194487219961932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 6494001592850987663380) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436219409) (lf 125353654517800) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622121) (lf 7379535393577343860780) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 1103466581033435156) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 936831191234412566) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 13422362635) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221098) (lf 1035937872303685684) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 134702523826218) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 828753601907441700) (lf 3326211) (lf 3326211))) (node (node (lf 106113677893777) (lf 900805692213329948) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 8412697184591615311930) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 6272568601973985820684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 936845484885573680) (lf 3424565) (lf 3424565)))) (node (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 864793387331960872) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132727140421) (lf 9150566961834990714964) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 999900282278887444) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 1144008871808172043) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1103469879702585366) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185273) (lf 7453205266386399789082) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10477894764999764770828) (lf 1026937269984591883) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705567) (lf 1117009263874179124) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913148743045081579550) (lf 134703463465030) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 9150422815860589019164) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 112163071557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 7305631306099873546252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 1044946176573243466) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7969930297422576746566) (lf 1204357)) (node (lf 125355869642884) (lf 9150503880653881835548) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 5903633724897170210836) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 1117004865827602472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 17046683734) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 8781343815899115896854) (lf 1007715) (lf 1007715))) (node (node (lf 954848892909928580) (lf 136348770959412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577405095) (lf 1144008871808516140) (lf 16577405095) (lf 16577405095)) (node (lf 1777753) (lf 1103475378200330276) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8781650062872800903194) (lf 2089087) (lf 2089087))) (node (node (lf 2214846491) (lf 16644104312) (lf 2214846491) (lf 2214846491)) (node (lf 17114325151) (lf 7379562422871689527354) (lf 17114325151) (lf 17114325151)) (node (lf 122060287901856) (lf 1103509465343000646) (lf 122060287901856) (lf 122060287901856)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 9371927859933582409756) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877828) (lf 9150620998433449492552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 828750302298767380) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695919) (lf 1026906483658555403) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 15435874344) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 1103473177566429196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 729109) (lf 918839882200645643) (lf 729109) (lf 729109)) (node (lf 16644571321) (lf 1026922976333217844) (lf 16644571321) (lf 16644571321)) (node (lf 136354006204616) (lf 134702523793446) (lf 136354006204616) (lf 136354006204616)) (node (lf 1153061708313116862) (lf 1044936279357980704) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14966579355) (lf 774704901304713244) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695649) (lf 9371864826031473524794) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 101166478819370) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 1116987273641295912) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 125358016593996) (lf 13893214411) (lf 13893214411)) (node (lf 130857723248842) (lf 6494019607249497178132) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879587985) (lf 327691) (lf 11879587985) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 8412553061706957799468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 1103473178103300116) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 7674737329858134196246) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073901723) (lf 1144024265575612488) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 954875276826345524) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 1103503965905731626) (lf 120410617757850) (lf 120410617757850)) (node (lf 3383707) (lf 7969741127546529169444) (lf 3383707) (lf 3383707))) (node (node (lf 864779649745649808) (lf 981870486713958428) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 125356808634426) (lf 14161633475) (lf 14161633475)) (node (lf 1099008067021611234) (lf 6125012663782550487052) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3359035) (lf 1044939579503476798) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112709673787525) (lf 3506553) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532859376786243596) (lf 1026922976333217832) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323595) (lf 9371972926716181774420) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291535) (lf 936830091722784788) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 105557411659787) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 109962706092076) (lf 1532083) (lf 1532083)) (node (lf 102762974726246480931749908) (lf 134702523662358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445854497302812229816) (lf 8560027925209495666714) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164982626875768844) (lf 1144030862645379156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11732696719070832476190) (lf 126450683002932) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14967070879) (lf 134705745166440) (lf 14967070879) (lf 14967070879)) (node (lf 3326223) (lf 891813892295540772) (lf 3326223) (lf 3326223))) (node (node (lf 29139809902627) (lf 8412580074508629049372) (lf 29139809902627) (lf 29139809902627)) (node (lf 47834058006599) (lf 1116998268757917760) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643239) (lf 738667309266403340) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195205) (lf 1044953873154637912) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 972886377069330500) (lf 286725)) (node (lf 55528894308389) (lf 900805693153017884) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504854519879) (lf 125357211287616) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 135805324288167) (lf 7969759128750899150860) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 12885426216) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362968260748) (lf 9372062998708729348180) (lf 114362968260748) (lf 114362968260748)) (node (lf 16040911055) (lf 7969885233938512265236) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801122323) (lf 116557292929076) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461703204) (lf 112161729380396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 134154714497172) (lf 1103509462121775126) (lf 134154714497172) (lf 134154714497172)) (node (lf 1007725) (lf 8560054946807259938842) (lf 1007725) (lf 1007725))) (node (node (lf 103914386186389) (lf 136348502523990) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575599) (lf 14630469684) (lf 12953575599) (lf 12953575599)) (node (lf 14967054545) (lf 1103496270666399806) (lf 14967054545) (lf 14967054545)) (node (lf 3326231) (lf 1044925280483311652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3391829) (lf 8560262142076933308496) (lf 1335431)) (node (lf 1324114368224616482) (lf 116558702215196) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 57729796874311) (lf 116561655005256) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498665) (lf 675621312529612820) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302673) (lf 85765396856843) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1117009263874179112) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 139652607492186) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 7305631311597431685142) (lf 679987) (lf 679987))) (node (node (lf 1252047977422446610) (lf 900822189384204346) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819161239) (lf 9150611975841031946284) (lf 12819161239) (lf 12819161239)) (node (lf 5973401673) (lf 134701180813348) (lf 5973401673) (lf 5973401673)) (node (lf 115457101795695841518534718) (lf 7969732118148251156512) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4228112411) (lf 774704900767809564) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 7822320309438543102010) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 1103512764549021776) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 972878685722574886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331929636) (lf 9372062967922403770396) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044953874766045382) (lf 8412670172889455689804) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117020816129425608) (lf 8560009907512451268628) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288473613) (lf 94567328481320) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 918828887084269612) (lf 12819226795) (lf 12819226795)) (node (lf 14027448521) (lf 134702523580428) (lf 14027448521) (lf 14027448521)) (node (lf 958517) (lf 792716002353086486) (lf 958517) (lf 958517))) (node (node (lf 50031738724379) (lf 1144019866924613643) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 918839882200645684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 1103492970520854566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 7674737335355692335136) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 774704903586414620) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 9150539925943575281722) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 55531981545509) (lf 7453151215494289850380) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178801) (lf 1044928579018194986) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155211) (lf 3309935) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 116553870114856) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 139651667968076) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 8560081965106489327636) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 918828887084204043) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 7379562415175108132908) (lf 106114751766673) (lf 106114751766673)) (node (lf 981901281160872082) (lf 134700107071508) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023655) (lf 8560262110191096102934) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 1026932871938015243) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 13690830900) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 1103490772168654896) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 7969759141945038684196) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 1144000075715215388) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 139650460008506) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616135) (lf 7305604284502109274124) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211583) (lf 127555697705028) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548875) (lf 3408201) (lf 972891874627551300) (lf 548875)) (node (lf 125905692565667) (lf 9150485866255372320796) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 9372062987713613070400) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 101164465553420) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 1026930672914726952) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 15301640278) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 7969930269934786052116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801187861) (lf 119852807651339) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308723) (lf 8043735273822407524396) (lf 12819308723) (lf 12819308723)) (node (lf 48934106488855) (lf 1103478676466827296) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105589) (lf 891813891624452122) (lf 2105589) (lf 2105589))) (node (node (lf 103914386137229) (lf 14630871130) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117023) (lf 1117018059967332404) (lf 140200686117023) (lf 140200686117023)) (node (lf 14966988961) (lf 134704670638148) (lf 14966988961) (lf 14966988961)) (node (lf 3244315) (lf 8781623046772594769956) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 1026906483659030556) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874309) (lf 1117002666804428872) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 8559964871516177481748) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433739) (lf 864776894657298443) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 136347495612456) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 136354877866086) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 6125057705276382412822) (lf 2007251) (lf 2007251))) (node (node (lf 188437) (lf 954865381221548043) (lf 188437) (lf 188437)) (node (lf 855785096216887446) (lf 139649520484396) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120901717) (lf 1103500666968145956) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388959) (lf 7305658338692754096160) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375858207) (lf 918820090991149084) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 9150485882748046737466) (lf 106115691389089) (lf 106115691389089)) (node (lf 13060754226330580041762) (lf 1103512766159634536) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3309863) (lf 891803990382641190) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833034) (lf 900814488306286632) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 127557846040777) (lf 13690912844) (lf 127557846040777) (lf 127557846040777)) (node (lf 16040960203) (lf 828752501322055700) (lf 16040960203) (lf 16040960203))) (node (node (lf 663569) (lf 116553870016523) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 11543150636) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 1103509461450686476) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 972878684648833046) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 109960491614280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 954873077803057204) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 1103509463195516966) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 7969930276531855818784) (lf 3195139) (lf 3195139))) (node (node (lf 106113677910173) (lf 94568469331996) (lf 106113677910173) (lf 106113677910173)) (node (lf 4765294659) (lf 12482953274) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 8559955859918876213260) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 972878686393663536) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 426024) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1117009263874195540) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941733) (lf 909828289731313684) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 1026915282100977708) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133264076869) (lf 1103503964429336596) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988264583256) (lf 6493974574551758274586) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236557) (lf 116557292945492) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 981901273039798324) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 1103509463866605616) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 792723698934480932) (lf 3293453) (lf 3293453))) (node (node (lf 11476983971) (lf 8043618171436002656284) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 7822338327135587500096) (lf 55531042086981) (lf 55531042086981)) (node (lf 65428391780423) (lf 8781343810401557757964) (lf 65428391780423) (lf 65428391780423)) (node (lf 3350935) (lf 999907981276201030) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518817198302440800260) (lf 3342667) (lf 1044953867785797700) (lf 9518817198302440800260)) (node (lf 1026915284114751620) (lf 8412634117704157593628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 8412634141893413404744) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 909804095509397516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 981896874993221672) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1117019159478976598) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 693636810550755350) (lf 974947) (lf 974947))) (node (node (lf 954848892909928580) (lf 425995) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819308695) (lf 1026915279752052780) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038939215151126) (lf 1103500666699710496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007229) (lf 8191246166121964421146) (lf 2007229) (lf 2007229))) (node (node (lf 846763051944411276) (lf 15301959780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140200551866543) (lf 16643981364) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248755873) (lf 1103496271203270726) (lf 17248755873) (lf 17248755873)) (node (lf 3375389) (lf 7453277330577507614758) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 8486484144393913319452) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 125357748158536) (lf 5973352521) (lf 5973352521)) (node (lf 13282128667113555558440) (lf 6051252713483388846100) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695879) (lf 954848891969896476) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 15301640232) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7969732112650693017622) (lf 2023603) (lf 2023603))) (node (node (lf 729111) (lf 12482723851) (lf 729111) (lf 729111)) (node (lf 1107989974287171734) (lf 954865381221548084) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711885013) (lf 1103475378334548006) (lf 16711885013) (lf 16711885013)) (node (lf 1153061708850118878) (lf 101165807730720) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14966595743) (lf 10469310492) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 8486421110491804434490) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 828759099868315690) (lf 3195179) (lf 3195179)))) (node (node (node (lf 335889) (lf 3359079) (lf 335889) (lf 335889)) (node (lf 102815948431523) (lf 981879282806915112) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175202411205714526218) (lf 119860458373196) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 828753600833699860) (lf 16040878251) (lf 16040878251))) (node (node (lf 10805715085) (lf 126452897726504) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 7527109346167288709164) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1103469879568367636) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 972859988790247446) (lf 8523800679) (lf 8523800679))) (node (node (lf 102814874558611) (lf 13422911560) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 13422362676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060489244874) (lf 134701583466538) (lf 122060489244874) (lf 122060489244874)) (node (lf 3350935) (lf 7010510435711887654948) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 918820090991247388) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 119859250413626) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304034852) (lf 6493929530858903093260) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473717) (lf 972874282441408560) (lf 3473717) (lf 3473717)))) (node (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 918836583665713192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 9371927890719907987540) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1044936278552674324) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 102263641554996) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 7822320301741961707564) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632900) (lf 1103472078725873686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136904835801273) (lf 6272631660065350516762) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478164982626875818004) (lf 14227767307) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11732417495893935505438) (lf 1144030862041055284) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913288357382577569822) (lf 134703731900490) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244303) (lf 8191147092427720228900) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 9371783744745506291740) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214755541699262988326) (lf 7453205258689818394636) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522881) (lf 972891881070067792) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 8191291226307494019142) (lf 1335429)) (node (lf 1368103) (lf 9371864809538799108124) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 954873077937373256) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 6051207677487115059220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 9060024331) (lf 647215) (lf 647215)) (node (lf 8707655931444491223180) (lf 1144026463994478632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 1144050653250650198) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 6051252714582900473878) (lf 1007699) (lf 1007699))) (node (node (lf 116558702747780) (lf 139646432870411) (lf 116558702747780) (lf 116558702747780)) (node (lf 16577405079) (lf 8412697176895033917484) (lf 16577405079) (lf 16577405079)) (node (lf 48934106603593) (lf 1103478676735262756) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826438225983) (lf 6125057710773940551712) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 16643981323) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751483038) (lf 7527136375461634375738) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140752388292768) (lf 1103512763877933126) (lf 140752388292768) (lf 140752388292768)) (node (lf 3522845) (lf 101166210383910) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 8486529180390187106332) (lf 3288670245) (lf 3288670245)) (node (lf 119311039013063) (lf 136352864600136) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835899593) (lf 720657308803399700) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842271574581133446) (lf 10469212171) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 16643981352) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 1103475376589717516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1108019663920054450) (lf 747680006079299606) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 729121) (lf 954868679756480523) (lf 729121) (lf 729121)) (node (lf 1531963) (lf 12482723892) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 101166210834470) (lf 1794139) (lf 1794139)) (node (lf 17249067257) (lf 891800691847757856) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095703) (lf 6862963500321660567580) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 954865381355978810) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859779) (lf 828743704692031500) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 891813892698193962) (lf 3440941) (lf 3440941)))) (node (node (node (lf 106507) (lf 3342697) (lf 106507) (lf 106507)) (node (lf 12550791339) (lf 1144008871808172072) (lf 12550791339) (lf 12550791339)) (node (lf 120410282221763) (lf 9150611993433217990732) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723248810) (lf 828755799856988180) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14027071633) (lf 1138728) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 8486340038001930223660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 1103478675661520916) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7969885235038023893014) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868947) (lf 954875276826345483) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559227) (lf 112155958018100) (lf 12953559227) (lf 12953559227)) (node (lf 6241869909) (lf 1103509463463952426) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1026906483658752028) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 9150611983537613340730) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867797004452) (lf 6272586616372495335436) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391803) (lf 108863999754308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 12482723880) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 126458065109076) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493358686254) (lf 972858889278619668) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161240211) (lf 105562444922932) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 9150485875051465343020) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 134700241289238) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854496202495295672) (lf 828753601236353050) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88521223397525) (lf 1144030862041055243) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 704564) (lf 12953575611) (lf 12953575611)) (node (lf 17114587343) (lf 127555697860712) (lf 17114587343) (lf 17114587343)) (node (lf 3211543) (lf 936849888569327652) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275619) (lf 105563585773596) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 119859653066816) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 7969732107153134878732) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227973) (lf 1044957171689521246) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 999907975236206660) (lf 548869)) (node (lf 55528894341157) (lf 8043681221830785957916) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854511682) (lf 126456722931776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608413863) (lf 8560054939110678544396) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 1116998268757737512) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697804) (lf 14630469718) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911023) (lf 8191246162823429537812) (lf 16040911023) (lf 16040911023))) (node (node (lf 3557007381) (lf 116553870114827) (lf 3557007381) (lf 3557007381)) (node (lf 1387172460461703188) (lf 9150503889449974857772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 134154915848340) (lf 1103509462390210586) (lf 134154915848340) (lf 134154915848340)) (node (lf 1007709) (lf 828759098794573850) (lf 1007709) (lf 1007709))) (node (node (lf 88521223348365) (lf 139646433148939) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 1117012562409111604) (lf 12953575583) (lf 12953575583)) (node (lf 17248805081) (lf 1103509464806129726) (lf 17248805081) (lf 17248805081)) (node (lf 3490073) (lf 8560181053094384680996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 1324114368627277863) (lf 9150539909450900865052) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 5436416071) (lf 9150539933640156676168) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755017) (lf 7305586274501646270484) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 85771235524636) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1144030862041055272) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 126459138850916) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 7674566193072293806102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 918836583665713163) (lf 10671546515) (lf 10671546515)) (node (lf 16577454247) (lf 9371972904725949218860) (lf 16577454247) (lf 16577454247)) (node (lf 8120901719) (lf 1103490771363348516) (lf 8120901719) (lf 8120901719)) (node (lf 141304358953199) (lf 8560027928508030550048) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6375596059) (lf 85765396955164) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 900822185827434554) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 1103509466550960216) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 999900283486847014) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 94561490010152) (lf 1400875) (lf 1400875)) (node (lf 118761216090310) (lf 8486457149184428113996) (lf 118761216090310) (lf 118761216090310)) (node (lf 136355080093896) (lf 6125057704176870785044) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435957261) (lf 3489988619) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 954857684640104492) (lf 16040452267) (lf 16040452267)) (node (lf 14027432137) (lf 1103486371706159116) (lf 14027432137) (lf 14027432137)) (node (lf 2040053) (lf 7969786155846221561878) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 954873081225707592) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 105558888153140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 1103496269055787046) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105537) (lf 7969885240535582031904) (lf 2105537) (lf 2105537))) (node (node (lf 4362346527) (lf 8043555121041219354652) (lf 4362346527) (lf 4362346527)) (node (lf 9445602264933327044768) (lf 9371900854828492554298) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930430971941) (lf 7674512144379207122956) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211569) (lf 7969885246033140170794) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 5771788328) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 9372062994310682837068) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 855785094202769428) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 954857684640038923) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 7527136367765052981292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1103492969312894996) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 6051252716781923729434) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 13690830859) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 1117004865827602484) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1103496269726875696) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 8560054952304818077732) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 7527109337371195686940) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 9372062984415078187066) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 7453178237092054122508) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 909835988728627270) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 999913472794427460) (lf 286739)) (node (lf 125905692565637) (lf 7822338307344378200092) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486173379) (lf 7822338331533634011208) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 891813890684928012) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 13422362664) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1117018059967332438) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 8560226080294565445652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 125351036878859) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606375) (lf 8412670155297269645356) (lf 12416606375) (lf 12416606375)) (node (lf 52232641470535) (lf 134702523744288) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105581) (lf 936849887898239002) (lf 2105581) (lf 2105581))) (node (node (lf 720662262378037388) (lf 1117012563684425818) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325103) (lf 1144039658134208564) (lf 12819325103) (lf 12819325103)) (node (lf 17248805025) (lf 134705073340484) (lf 17248805025) (lf 17248805025)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 10469687324) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 8412697192288196706376) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 6051225691885624573972) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695883) (lf 864776899690758172) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 139646433148968) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 139653412798566) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 6272631657866327261206) (lf 2007219) (lf 2007219))) (node (node (lf 5972877333) (lf 102260353220619) (lf 5972877333) (lf 5972877333)) (node (lf 1107989974287270054) (lf 9372062976718496792620) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8120901705) (lf 1103503965503078436) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 7969741125347505913888) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829787) (lf 954848888546983964) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 7822338323837052616762) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 5534689831825006821388) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 972868784883269670) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 10994520702000933650442) (lf 918828887084204072) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663051) (lf 1117004865827684428) (lf 1663051) (lf 1663051)) (node (lf 16040960171) (lf 7969732111551181389844) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288604689) (lf 9060401192) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1116987273641361452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 1103512759985618956) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 1044936278686892054) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421711769747) (lf 981894675969933323) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 109956934729780) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 1103512761730449446) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 8560262115688654241824) (lf 3252619) (lf 3252619))) (node (node (lf 10805829789) (lf 837755296490618908) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 1116994970223034426) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 8781316788803793485836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 1044936280431722544) (lf 3375413) (lf 3375413)))) (node (node (node (lf 42334217805837) (lf 3473779) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 136347495333928) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921869) (lf 8412697198885266473044) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941709) (lf 936849887495585812) (lf 1941709) (lf 1941709))) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 105564659515436) (lf 105564995960976) (lf 105564995960976)) (node (lf 51133264076821) (lf 1103509461987557396) (lf 51133264076821) (lf 51133264076821)) (node (lf 1693419988130267224) (lf 828750302701420570) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 15944730714125) (lf 116554004594699) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 1026937269984591924) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364418639) (lf 1103512762401538096) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 7305703376888051138596) (lf 3326221) (lf 3326221))) (node (node (lf 12013854883) (lf 8412553052910864777244) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 8412634137495366893632) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 6051252709085342334988) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 1044943977549987910) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1044957166320730180) (lf 1106053)) (node (lf 125355399856260) (lf 8486421093999130017820) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177416278150) (lf 8486421118188385828936) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870068535266394310) (lf 7674755338759085572108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 1026932871938015272) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1144040757645852758) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7305604289999667413014) (lf 974931) (lf 974931))) (node (node (lf 116558702747794) (lf 1138740) (lf 116558702747794) (lf 116558702747794)) (node (lf 16577454265) (lf 11543429164) (lf 16577454265) (lf 16577454265)) (node (lf 103367511405016791359471638) (lf 1103509462792863776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1941693) (lf 8781541976481743814682) (lf 1941693) (lf 1941693))) (node (node (lf 846764701413179532) (lf 1144039658134208523) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 140200551866527) (lf 17046683700) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248690337) (lf 1103500669249847366) (lf 17248690337) (lf 17248690337)) (node (lf 3391773) (lf 7969786164642314584102) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 119857237147676) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 9150611991234194735176) (lf 7047094345) (lf 7047094345)) (node (lf 136904835916005) (lf 6125039689778361270292) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433759) (lf 954848888546885643) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1117018059967332392) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1103464381473275916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 8560027923010472411158) (lf 1859795) (lf 1859795))) (node (node (lf 270357) (lf 12483387450) (lf 270357) (lf 270357)) (node (lf 1107989973884518550) (lf 102260353220660) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136903762026697) (lf 1103478676869480486) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153061708850118846) (lf 891813892027105312) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671579287) (lf 1116978477548240924) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 112162668904506) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 6124985642184786214924) (lf 1892579) (lf 1892579)) (node (lf 3309867) (lf 7969786166841337839658) (lf 3309867) (lf 3309867)))) (node (node (node (lf 598057) (lf 3408231) (lf 598057) (lf 598057)) (node (lf 11611234467) (lf 1026915279751708712) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500821782538) (lf 9371927886321861476428) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040681643) (lf 7969741118750436147220) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456909) (lf 126453166161960) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 7822257251347178405932) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 720657312494387220) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 999881586957123606) (lf 8523800663) (lf 8523800663))) (node (node (lf 120407060603027) (lf 1117002667811340360) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 1117002666804314164) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489244826) (lf 1103490771766001706) (lf 122060489244826) (lf 122060489244826)) (node (lf 3449251) (lf 7305658340891777351716) (lf 3449251) (lf 3449251))) (node (node (lf 12953329821) (lf 954848888547082268) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 9150566947541339553850) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 675616914483101708) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506485) (lf 7674737344151785357360) (lf 3506485) (lf 3506485)))) (node (node (node (lf 86321394720901) (lf 3424633) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532859376786292772) (lf 954865381221548072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947084) (lf 125358553464916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 1071957876316946452) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 102258474123275) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 900814489246040108) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632852) (lf 1103473178237517846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812360920) (lf 6493992588950267789338) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478164982626875817996) (lf 1117009264881107028) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11732696719620923932718) (lf 119852807929908) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 14967070927) (lf 134704134553680) (lf 14967070927) (lf 14967070927)) (node (lf 3260687) (lf 8560081973902582349860) (lf 3260687) (lf 3260687))) (node (node (lf 8338730055520019054755) (lf 7527136358968959959068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1026926274868330560) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 7969714092754625363980) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 999913478834339920) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 8560226107782356140102) (lf 1597573)) (node (lf 56627600613411) (lf 8043735265026314502172) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933166964805) (lf 8043735289215570313288) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 6124994653782087483412) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105864873607178) (lf 774704906874748956) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 8707709976289488486540) (lf 981901273039798312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 125358956118106) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 6493974572352735019030) (lf 1007667) (lf 1007667))) (node (node (lf 1237015) (lf 864793387331960843) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 119858310889516) (lf 12819259559) (lf 12819259559)) (node (lf 66526426882133) (lf 792723702625468452) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529118) (lf 6493992592248802672672) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228128799) (lf 16644137080) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 8412580091001303466042) (lf 1581121) (lf 1581121)) (node (lf 140752388227232) (lf 1103503968053215306) (lf 140752388227232) (lf 140752388227232)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 125354795368476) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 139651399532616) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 7305631310497920057364) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 17046683688) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 765688910721662988) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 991349) (lf 7305658333195195957270) (lf 991349) (lf 991349))) (node (node (lf 1261056276323024916) (lf 12886007872) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 34638576115739) (lf 1116994970222805044) (lf 34638576115739) (lf 34638576115739)) (node (lf 52233044189259) (lf 1103486373450989606) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105599) (lf 936836688792551456) (lf 2105599) (lf 2105599))) (node (node (lf 14966579351) (lf 7379472334386467536924) (lf 14966579351) (lf 14966579351)) (node (lf 7121298999747529801888) (lf 8043735281518988918842) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859747) (lf 7010429357724455305228) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 1044936280029069354) (lf 3457325) (lf 3457325)))) (node (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 12550758563) (lf 102258474123304) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 9371972922318135263308) (lf 13758980291) (lf 13758980291)) (node (lf 130857723052202) (lf 828759098391920660) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14027202705) (lf 94561490010123) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 102266124582956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 792714906532446228) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 8191246163922941165590) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 112155958018059) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 981896874993221684) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 134702523875376) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 6494019616045590200356) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1035913683047710748) (lf 2617548835) (lf 2617548835)) (node (lf 1017928978064261315) (lf 9371972912422530613306) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1099008066820260004) (lf 828747003226963980) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440955) (lf 111063023042628) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 1116994970222805032) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 9371981933915436531796) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584176538181550126) (lf 999880487445495828) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 109960223064116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 7822338316140471222316) (lf 1466515) (lf 1466515)) (node (lf 119311307530389) (lf 1103490770423824406) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040507) (lf 8191102050933888303130) (lf 1040507) (lf 1040507))) (node (node (lf 88521223397517) (lf 125353654517846) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405487) (lf 136347495612468) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114587295) (lf 134706147819630) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 1044936279626416164) (lf 3227927) (lf 3227927))) (node (node (lf 29140078370853) (lf 9150449837458353291292) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512367419458) (lf 9150566950839874437184) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407277777095) (lf 8560027917512914272268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 1071984267011932264) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155659) (lf 3293511) (lf 1044943972181000260) (lf 155659)) (node (lf 55528894275589) (lf 8412616103305648078876) (lf 55528894275589) (lf 55528894275589)) (node (lf 113812943986883) (lf 136352327729216) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526599) (lf 7969786150348663422988) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059277) (lf 918844280247222312) (lf 103915460059277) (lf 103915460059277)) (node (lf 129756131049612) (lf 1117012562409111638) (lf 129756131049612) (lf 129756131049612)) (node (lf 17114718415) (lf 8560181044298291658772) (lf 17114718415) (lf 17114718415))) (node (node (lf 5704491029) (lf 9060401204) (lf 5704491029) (lf 5704491029)) (node (lf 11363716796102272647188) (lf 9371864818334892130348) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775721031) (lf 1103472079396962336) (lf 52232775721031) (lf 52232775721031)) (node (lf 893021) (lf 8781442897289941483546) (lf 893021) (lf 893021))) (node (node (lf 103914654638229) (lf 1026940568519524363) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114341567) (lf 1144034160575987764) (lf 17114341567) (lf 17114341567)) (node (lf 14967054497) (lf 134703462531140) (lf 14967054497) (lf 14967054497)) (node (lf 3522841) (lf 8560226089090658467876) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 1324114368627269666) (lf 9371900838335818137628) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5973286983) (lf 1026930672914841672) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 7674521155976508391444) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 837755296490422283) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 125351037157416) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 136354743648356) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 7969714098252183502870) (lf 2023669) (lf 2023669))) (node (node (lf 86871553228934) (lf 918836587893719098) (lf 86871553228934) (lf 86871553228934)) (node (lf 16577454231) (lf 126455380754476) (lf 16577454231) (lf 16577454231)) (node (lf 66526426865737) (lf 1103492970386636836) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358887647) (lf 6494001599448057430048) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112407) (lf 837755296490520604) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 8486403096093294919738) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913024067) (lf 1103512765085892696) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 1044936279760633894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 837764092583575592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127557309112518) (lf 116561923440716) (lf 127557309112518) (lf 127557309112518)) (node (lf 136355080077512) (lf 6272631656766815633428) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 270353) (lf 9328558120) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 94563771777068) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 1103490769752735756) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007269) (lf 101165136642070) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 954873077803057163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957843482) (lf 12885426228) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 1103500667102363686) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 8191246169420499304480) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 8412490002516081475612) (lf 4362346525) (lf 4362346525)) (node (lf 9445602263833815416992) (lf 981886979388653626) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731139018789) (lf 7969660049559096819724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 101166881472560) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 59926672416811) (lf 119852807651368) (lf 59926672416811) (lf 59926672416811)) (node (lf 8043708269824413548682) (lf 1026937269984608340) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 101165002424340) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 94563771711499) (lf 1812127763) (lf 1812127763)) (node (lf 105564995961004) (lf 7822284272944942678060) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972369477) (lf 1103496267847827476) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466164312) (lf 6125039693076896153626) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 864795044787617948) (lf 1144026463994478644) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1826911) (lf 1103500667773452336) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 828759099465662500) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 7822257242551085383708) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 8043681241621995257920) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 8191048000041778364428) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 936857586492899398) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 1044949469739221060) (lf 548883)) (node (lf 94569074278532) (lf 918820091662532636) (lf 94569074278532) (lf 94569074278532)) (node (lf 927851487757353094) (lf 918844280918343752) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941351) (lf 1044936278015803404) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 1117002666804314152) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 1144039658134208598) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 6125012669280108625942) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117108525670533) (lf 125353654517812) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416606359) (lf 116559775957036) (lf 12416606359) (lf 12416606359)) (node (lf 52232641372183) (lf 134700912377888) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105533) (lf 1044936278955327514) (lf 2105533) (lf 2105533))) (node (node (lf 846764701413228692) (lf 1144034160575987723) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819325087) (lf 15435874356) (lf 12819325087) (lf 12819325087)) (node (lf 17248755921) (lf 134705744511044) (lf 17248755921) (lf 17248755921)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1116978477548617756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 119860189937736) (lf 5973286981) (lf 5973286981)) (node (lf 57731139051561) (lf 6125012668180596998164) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302663) (lf 900805696709787676) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 1026940568519524392) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 9372063008604333998182) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 6493992586751244533782) (lf 2023651) (lf 2023651))) (node (node (lf 270359) (lf 981886979388424203) (lf 270359) (lf 270359)) (node (lf 1107989974287270038) (lf 864793387331960884) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12691900403601495457864) (lf 1103509463061299236) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204310257855) (lf 7305676353091263610912) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805829783) (lf 981870486713860124) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 8043699252721969889338) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876195) (lf 5682263784414951669772) (lf 1876195) (lf 1876195)) (node (lf 3457321) (lf 7674737338654227218470) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 954857684640038952) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 1144026463994560588) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906463915) (lf 8560027921910960783380) (lf 15906463915) (lf 15906463915))) (node (node (lf 5436088337) (lf 119852807553035) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1144008871808237612) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1103464382010146836) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 891795194289618966) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 1026930672914726964) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1103478677137915946) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 864776894657495068) (lf 12953329823) (lf 12953329823)) (node (lf 5570601027) (lf 1144016568389910586) (lf 5570601027) (lf 5570601027)) (node (lf 107598678058756990325784612) (lf 6051207673089068548108) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391797) (lf 891809487940780080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 139646432870440) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 119860995244116) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 972878684514615316) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972254741) (lf 1103512760522489876) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 7305631313796454940698) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129505521685) (lf 981901273039798283) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823350956063) (lf 14227767348) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418591) (lf 16443179076) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162383) (lf 7453277329477995986980) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 102265050841116) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 8486421113790339317824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 6493974566855176880140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 936859785516154954) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1071984262045827140) (lf 1138821)) (node (lf 1026915284114751620) (lf 112160655638556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 112163608428616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 7969903243938975268876) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (node (lf 6936768500368374268044) (lf 13690830888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 16643981398) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7453178242589612261398) (lf 974899) (lf 974899))) (node (node (lf 116558232961156) (lf 136348502523956) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416508055) (lf 1116987273641639980) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038389123694614) (lf 1103473179177041956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753864851644) (lf 8781587012478017601562) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1302559) (lf 15435874315) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1144050653250650164) (lf 17114325167) (lf 17114325167)) (node (lf 140752388292816) (lf 1103503967784779846) (lf 140752388292816) (lf 140752388292816)) (node (lf 3440925) (lf 8560081975002093977638) (lf 3440925) (lf 3440925)))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 9150566931048665137180) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047159881) (lf 126457259802696) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659657) (lf 6493974571253223391252) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695903) (lf 981870486713761803) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1144039658134208552) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1103472078054785036) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6494001593950499291158) (lf 1859763) (lf 1859763))) (node (node (lf 5972959253) (lf 900825487650652224) (lf 5972959253) (lf 5972959253)) (node (lf 16711688377) (lf 981886979388424244) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 101166210785318) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708849987774) (lf 972878685319921696) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12819095707) (lf 1144000075715117084) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695665) (lf 9150503897146556252218) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 8560081977201117233194) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188989886728896516) (lf 3457383) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 12550774955) (lf 11543085096) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500754599946) (lf 8486529206778466173004) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 8560036929110215540756) (lf 15235375275) (lf 15235375275))) (node (node (lf 14026940557) (lf 1105960) (lf 14026940557) (lf 14026940557)) (node (lf 35737416572945) (lf 8043618180232095678508) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 1044917583901917206) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073885339) (lf 1117002668079775816) (lf 120409073885339) (lf 120409073885339)) (node (lf 846779546229620890) (lf 1144024264971190324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060489179290) (lf 1103492970789290026) (lf 122060489179290) (lf 122060489179290)) (node (lf 3514795) (lf 7453232293481722200100) (lf 3514795) (lf 3514795))) (node (node (lf 12953329809) (lf 85767678754844) (lf 12953329809) (lf 12953329809)) (node (lf 15235342531) (lf 9371927876426256826426) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132901) (lf 7969669056758351577100) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522869) (lf 7969885249331675054128) (lf 3522869) (lf 3522869)))) (node (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 981886979388424232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939107644646129676) (lf 9150611997831264501844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 891794094777991188) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 102263909990452) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 8043681230626878980140) (lf 3959840803) (lf 3959840803)) (node (lf 102762974708232082422267924) (lf 1103478675795738646) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445854497302812360888) (lf 738675005847797786) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164980977407000588) (lf 1117009265149542484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11732696719620923834398) (lf 125351037157428) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17114587355) (lf 134704671424600) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 101166076166180) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 7822284264148849655836) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 12885606464) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643271) (lf 6493992581253686394892) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178821) (lf 1044949475108126800) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 8191327255104513048646) (lf 1138823)) (node (lf 1324083581899038754) (lf 8412670146501176623132) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 57729259987013) (lf 8412670170690432434248) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 6493929535256949604372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 774704900767711243) (lf 1187979) (lf 1187979)) (node (lf 8707709974640019669132) (lf 1026937269984591912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 126458467762266) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 828750302432985110) (lf 811091) (lf 811091))) (node (node (lf 5838659603) (lf 864793392365174842) (lf 5838659603) (lf 5838659603)) (node (lf 12819259543) (lf 9371927868729675431980) (lf 12819259543) (lf 12819259543)) (node (lf 5973401685) (lf 134702523777060) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544902529086) (lf 738678304382681120) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375612447) (lf 17046683659) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 105565599039546) (lf 35738356162593) (lf 35738356162593)) (node (lf 140751985574048) (lf 1103509465611436106) (lf 140751985574048) (lf 140751985574048)) (node (lf 3195173) (lf 909828290939273254) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 7046766629) (lf 9371972895929856196636) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906183) (lf 954875276960628812) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080093924) (lf 7674566191972782178324) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 139277) (lf 1116978478823964700) (lf 139277) (lf 139277)) (node (lf 16040468655) (lf 1144050653250650152) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 1103478675124649996) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 7969741119849947774998) (lf 958565) (lf 958565))) (node (node (lf 1269787) (lf 12885426187) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1144016568389681204) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 134701315031078) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067201) (lf 972865486348386336) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 8412670162993851039802) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 666609715228344332) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 891806189405896746) (lf 3506477) (lf 3506477)))) (node (node (node (lf 352267) (lf 3260783) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 105557411659816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 126457528238156) (lf 14698520779) (lf 14698520779)) (node (lf 129757540335786) (lf 7010555462912068419604) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 936845490254913676) (lf 837764092583575563) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11215908654132681310224) (lf 9150422824656682041388) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 134702523645972) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 8560181045397803286550) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 112159514869836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 1026932871938015284) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1103486374122078256) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 828755800930730020) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 10469408796) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 126456320278586) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099008067021611172) (lf 7010456379322219577356) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3506491) (lf 114361557975108) (lf 3506491) (lf 3506491)))) (node (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 918839882200645672) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 136353669906516) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538181550126) (lf 1044916484390289428) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 109960491499572) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 918828887755554860) (lf 12550824099) (lf 12550824099)) (node (lf 134154915848402) (lf 1103496267982045206) (lf 134154915848402) (lf 134154915848402)) (node (lf 1007707) (lf 828755800259641370) (lf 1007707) (lf 1007707))) (node (node (lf 103914654638235) (lf 1106006) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405471) (lf 139646433148980) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699612319) (lf 134702925643838) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277079) (lf 7969849213937586257956) (lf 3277079) (lf 3277079))) (node (node (lf 55528357437477) (lf 7527172387765978988572) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106405347394) (lf 9371927879724791709760) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407277777063) (lf 828753600296828940) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 1044939574134472766) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45fa8d6c7ff0eb546ae030874f231946a6026843d0c0a10523b8c09d101e1dc28d3c3d108ad469615690d8a34703748cf51a19002203e43f880ea33f019c15c80baa33b02743b7887d0eb6015c0019178800b00141fe519b809a0aec05d5199885a12e2892c1a300ba44928cbc0a701720ba28cac4a50b01464e2df8212a32300d4039518f814e0bb28c1c0c9092a460a8c6c48d07a2462e21283fe8ee702743b991898ebe015a3bcc7790139461e05180b505d146163af881ca30709042148802a30302743ba88610fce0dca1bcc09d0eea21843f38378a2ff143c87b517d8ede02725ffc71b073e14fc5ff517b867e0de28bcc219044121ae442886b0d491eae1b483348ed701bc3b587aaa2ef1d7c3e35175873e0b7a8b9c197014602d438d8377073a0bb28b8c71b06ed45be43087e6a2db02d4176516b857a0cb2872c013013a43943a547b590821ed28b4c0eb22cf012c09381bb065945960759163809606f4093515d87560ce2437c04b01d645723fdc86f0ff545861e18338a2bf012c8aec1af024d20263f58808a2b70ea417650f5a1ea02728acc0450506455e0f2820ea2ab1dc404e50e7867e02748738146a2a70ed419c5055813a12f482a876ea2a344dc1d2514f87520cd2890c047224145363728338848f0cfc1235145816a4512897c6bd225d452e0768194a2930b4c1d2514786d60e823edc8850fb5451605182eca26b035489a51438de60ce28a0c0d905d944fe40f87eb0ed944f63da876b90821daa89dc0d922730aec176511780c603541469116a26f21d43f85135851a0ba2899c6e922631c24439888511051ebe43387ae8dd71af4269852b0ab61baa3abc757105144be36686e8a25b224c41bc885106d21d643b88748eef1ddc04e4823910a208a3f6c6c305e60c123ecc7ed0fb144ae0ea83c2a2530bcc18151278c3e40f2878c0d321e1223e448888f2175449607390f6a247129c05d512183c6083a869c0a30152434a88dc6c305e6446a88fc2490f67027487287b28f6321f43d8511d83c217b411347a790de1e9a3afc86f0ebd43de04e90f70245446e18190a50689446644887d8a1ab1b0c18190b90dd11f163d987c505b51d9e43f8766a083435416d47598d4a1c2482088688e431d6439050df8d4a437c4235117808a02223a6c09d0ee61d343d38224a22b017c0f091030492444e3d2911190fe1eca887c1d5078d44360cc816b013a01c487ac76f10fa1d923d1c0c304d60b6a3a9c9c913ba081451d474f901202743a987788e931e8c3d587490e9e1d6c40390f4a2171dcc04e4803813a1dbc3b987490e9a1d6c40190f5a1ea015a884c09d07fe1dcc883c86f100544163d58841100d440e0f08220a20306140ec50ff87a2143c20250fd8ece1f1643f87c4a1f701a487cc4a101751df6437877ca1ef1df4437877285bb02743bb82dd0f971d3c3e550f5800a0ffa879c045041d43c6031818521a543be1018aca8f1b21843c650ed813a1dcc3a687a7043d43ae1d581d8a1c343843d150e990fa1e8a3c4c87f0f111ffe43e87fea1cf1e24872c87f0ee1438e1d6839a82c301940b0477f8efe21843d450e190fa1d6a86fc89110d143763a787aaa1b70af406a82e884331eac04e874f0eed0846108801b043105960328164a1b3078410f416581e6059286bc2d921ab02743e1887d0edd434e0218088a1a3013416381e3045d433e3688b18a19b1b3438f90cba05a1b9a864c01d005e083a3acc88f0eb222064408708a18f01940b2502f8d9a40ba862c4af0b2d13fe36484fea14b42943ec41ef83da07bc35d508d86c64232861c6c50a6a18e437a46eb89ea20a437587578eae21e2860c6c90e2d42fe03e8488a17b050c0b950bb8d9a42a284bd0970fb142e643987cf910a1f3a3aac8750eaa1fc41d050b7859e0e8285ac7492167206425d50b18dae0fec28850af8dba1b143a183370df142b683580308fdb1d643f650ab808a084a854c6fd0e411f463e883a30eaa1fc2853c88f214b22443e650a3860a41b6384906d0fa1428635e86ea904b21dc4124835906a22443c9509f8db21cd23c2c7570f0942760238212a13720ec42187dea133224441a5097912221c284ac1d50b3d20b6448882ca1271e5c848c8770fa1423e03e81d3032142360e8807d0321422e161825ea11319b422f8480a10f1b1c27f50858e761bda841c6c10a36134427941e783ce07941ab508183ca0a0412f507f81de0442828c3d320a11bee3a086faa0fb0d741ab507b8e7e41e61b08716881f013c2075077900a41d6430877e8c0317dc30086baa0e702b40598030a0e31afc2e9906f8e12212c836c877110d41ae0f381e90d7541a602784a9081d419e02786f50db6105a832cb2906ba2f82831c4b30175418607884e2a0bf03ac089505d8d8a1bea82dc6c50db21be282cc0d920af0ed4176505590fa2062829c2bf0d1d414603484a908cd16562ca8716a09f162438b504d8e8a1c5a825c7090742220c44287eea0930d9438b50478d5641161b18716a0871504384883520832244440503f83d6097a81ec6bd0dd217344398849910a212281dc6ff0aba19a481cc275206f1c243de8867111140d635590338cea1c5a818c4c3099602ea817c6e90e3e40b6438902b9122223a814c6bd0da21494375502781f6057a812c4db09ba00c2373c6bd0dcd) (ReplayFast.packedGroup 6 0x2032932c06301a602ea931c019041d423684683630176018c0c852618e2a1202352c5f110a61a9292fc04704294976120925b87a210a492cc3ff235a015a8dbc1ad03a6493283bc1b301b646da443c50f110e41dc09152578d8e085292ac03b019209042188056a4a716d432c518185520e7c8c04fd39fa63f5c2178fce9fa710842138fd2a4a306d4079815ca49f19d4243524d8a9a409a925c0a70b6a476a924c5e30cf5491e15e82e8a48b03b40d6817b02b9490e062803f08e601ca8f9c66b23e549060ae816101f6154a91fc2e901721332919c0d92466440291ec441209948ee06e82e8a47300e402b5237806a05ac03851cd8b7a473291ac6070c1a1aea919d0f1030a010c148811b0d920eca8b6d16d03b10f5e1eb83d50d75439e02f82af21cd1dd602f82af067e1dd2870d0e104410eee15e83a924550ece1dd83b30e2d48c62518410a45f134c2a0522da1c2087a915c0dd05d948a602581bb0175489e0158110a44b0ebc38b5223903e12f2910c66d0cbd487e3438732a43b16bc2ec520d87360d7c906521b857e0b9290cc2bf05d146fe02591bea42f02d40ec5215875a484e15e9140a42306c40ec520f81b21332906c2f906ad482e1d482bd05d948261bf80baa40f0a3c32f81e90b5e0852902c2bd037e46e2831c1bf20c5480e34792018b6a197a8ffc3cb07f947f6337829ea3a306ec02591d0a3f7049c016840ea3db12cc8f651f9895e105a8fbc2a70bca19ea831c2cb20c547d62578414a3e716bc32f51f18b6a18628c2d185097147be257840ea3db1cc48ed517d84d245f28f5c2f3068547a62398070a3cf128c20751e58bfa105a8f1c0d303b147863798646852b15642c04293852a0a4c38b51df8bc21912002c80d0ef21d6c404800500ad47762878122a3b70b2c34751d983ce083a394c7290e2d475e2f08416a377015c87091a4a36b0f2c1ff51ab8cde0a628d3c2cb053712c405d429785361c5414b51998cda1c5a8c8c02b042d462e18a86baa30719bc14e517d807a077c037913d04911f1615287c4a2eb1c243f983a2a24b0694406511b892612ea82dc73b20b5445615282630f8b077c3e28248a21b03ac0935105887e1052826c6f30c890cce021818520990cae19586b3066543fe88283fe8ed7016c3b550cd80b646d2390c6fd0e410306060910ca0cf01848c1502f892a46aa123c05f048d22460659198911b0aa48ba488b80c2469a444c2b32249221e24b90fe910b1bf4817487f8d8a419a43ec04f237521de247918a90db016c8c84867855a4452432c7012235218e023820e90af1bf486645498dfe15222a2c6ff0a89150637f85408b9f1afc2e745d18d7e17420a3c05d028d01ce02d80728493017c124414b80ba052a037c05b00dd114e0308452829301740a4445180c2114222ac06108a901c602d8070860f1b0c18343058d860c12184c6c3061113de36084f689f71b0427d44f98d8213e227ac6c109e90c0e3618302849b017c126445780c2115a374c6bd0dd11c7637e871c86871c041a145478dfe151a2a1c6ff0a850d263808348868f1c041a343458e020d12376c6bd0dd913ce36084f28e3f1bf438f47238dfa1c8a125c05f0495174e35f85d28b971afc2e545cd8d7e1732425c8771095210e442886c902b221440a47b9910a1ee23cac8850f29203643e917c8e8f21f43a347f590fa20323f9c7f50fe51f863fa87e08faf1fd43eb47c18fea1f023cdc7f50f351e1e3fa87869077210c41d4831908620c2414c8431051205e42188168f33210c3cc485390ce215a426c86710991d4644887508fd7224442945ab8fd616aa430c7eb10c9216e3f5885a903f1fac40f47fd8fd61ff2420c84110c5216642088588f4321043d0483f90c220fa3cec8610f391d2e43f874a8ff321fc3fc479f90fe1e7a384c88d0e11220e445870890db220c384486991121c22422c8870e111a9643686a48ea321a435245ab908a16aa009c75100251d2e3a580128e8f1d1c00951d5867e068c1578372a353128c8d451298d8644a2861c6db2185422e033908aa10b1b1484246fb8d8a1bea83fc04720fd4206033908088cf01a4233409180c60242046c063011908be026822e84bf019c12f503f80ce40fa37ac6c50de9104602784108117018c045408980c60222047c063011d049e02581268bb31b1c2ec45df8d8e177a2edc6c70bb5177636385dc8a0b1b2428245018d921402281c6c90a051bde36286f68df31b1437c502780ca409a0afc06502bd0576032815c82c701940b14413809e104a20ac04f082941a61e99068a3a71cf438b51d18596448a8e7c6710e2d47362dd8030a3971a2416647bd90ce1ef2826c0d300c6022c04481d9209a19d41b08298a09b034c031808b0112076433a82932099472615480cd073e0b62819c74506c240ca86cc23105b515a633a848086f315ac2b48378882f013c20b47e981b613321e2c8410fd10ef61e2870f0779204e3f588128ed70a9c06190d904ca1daa8e3c05b018609ac01e806ea38b0a7c8e1c0d505d94706101903ca37f06bc05d47e783c608523d9c0a3014e16023bac7b30499027604e877510c21f9c1bb51bd8eea02728ddc0dd094602ea8dcc0dd236f129405d51b5a1ea01ca8d9c0bb004a049a8d8c2bf05d946be06b8194a16b017c87b476f813a42d43b7517f81c2)) (q (ReplayFast.packedGroup 6 0x5056113877f0245504e0108015022d50461d0940f8fe6226296cc36525b150360ab818ea8171f3c1824e27825e04d47135409816202841765407870224a61ad83c291d707f410188ea91e724a408488f29cc7398c11c8e50a80b4d4c3f65403846a08cc7b353458e264d12a00c74904414ffe17c93fd86ba0d4a9fdc1b5024d4fe61e5841d07f94fde0ee93f5856a08829f9c4ff022d4fc61ff809b04414fbe25c9189a31220729f6c7fb10214fae2588410a7d316d433053e78c0a4c9a9f2c5b50c294f8e160827f05d14f863708734a7bf153486353dd86be1c5a9edc53f0295039e0d080e702454f660d48776a7af0f6c35d53d58a9e41429e9c2ad044d4f460c0811aa79f069c09153cd808e17729e5d2870dd94f1e0c1811aa77f075c264859c945b0d940c8819501da431a34ac73d0d9e1b443658c910d2a32142bb8a2c9303132403f84888d2b1b3c3688c910e7a1a5c36586950d221af49df8369072e0e641c88bcb13024f1c2b387310b6a4f2c9e686630e1222043f0909906861504122844d0cc14f362da86970d2a494c32d844d048a150484d8342a79715742ad8c4b18d24f2633690c0a78f1cf43658a2ca78b4a142ce49818e7a2604516c6810e65260638a8369130225fc2b3857b0e6202ec2da92530cb6113412283430fbe20ec2a48541028615745168c4b278701f49e0c4c909114efe36886cb0d9e32449dec73d0d021cd29ddc12706694b761ad92dc9207240c0828109143d240e4ed810716d922ce48188a1021222ca481c107020a240a8d9c04b23654ee6026822f004e02ea9dbc8731092172a41ac83502e94ed61ad8716a7671b7c39953a98cca4ea283cc74520f14ec636e86410de94ebe29a84fea58f0fa496384f70d3e1a8c2e8936906094b1e413882b109a1f5c96353ad8d420c1a9d5c6950d2e4d5a9a5c6e1070e4d2a9d4c3e70c56172a895c7150e1a44aa9d3c1b125e94e9636686e6a7471c540c8818f00860232966c5af23e64b3432c53a188be121a48cc5ad12314e7e386845909094e761b28675010e0a729cdc66703fe0b4c13c520180d2019c90053658d864d929cccf9b08423e729cbc6db272b1d0c37b50e1a1c2015a9c9c821272320b4289538f80d2018c241538d8ac6041c9ac49198c6e176245fc919021622fa9c5c26b1c014e262368fdea70f07fc2e9538580d201942ab5383a4320f1a9c0c4c50b3d4dfe034806326fb19b4243537b8ac249ba9bcc20522514dde33b871ea6eb21cc3e787eca6e70c149b8c7d710f642829b7c06300ce0a7414b867326814db629884fea6d717349b4c84d0fa54d861b1806300ca4d829b3ce3302d636ca9b2d06d2251243e43988d18f9e44a2463c8c703fa081446848c7918e07fc487536380d201942bb8556a6c307540c8535d80c6009400b806526b94d7e26984f4a6bb045c0c9535b80d201949a7535989a2147c27a535789ea4d5618293538fae20aa9a8c06300ca06429a7c4d90ab14d3600b8027041d4d2e39f8736a69317d435d534786c2018c00b8067004e41ec9a2d257053d4d0e434884d0b95496e24a925aa683005c0138214a67f18b446d53358fae4cd299ec2f321454cee3ab84f4a67302ac04f82e8a5334a644225337a58213ca99ac87b0dd14cce3a783fca6630b040f5822ea65f0aec993532d953e2a441f38a8884e31b0c3e7884304e20c22995c1f103e61aea994c05f054a1dda993c1e3045d4c9606c83b505c94c8e030849710194c861208fa6a63f010c06a827d01194c76369871ea637036498cc1b101754c5e1da82e6a62b0364989c1b301754c46736842d1ccd4c3e2588414a61b0ae4174530b89461332984c2b92611464e1309192a61309ec983c1e504bd4c163158c36a607189430f8c32911f223c438530188da11ac6df52ff9b8e04cc6d6512da25a150a97ec6610cda119a97dc0db01a6371297cc53f08a14bde0238116828f06840738146a5eb019c16180baa5e74144978c66d0cb5038e07180e71b5d4bbe07c90c6a5db1cf439952eb8b6e4ba637186baa5cf0a940ef826304914b9624e85e307fd4b2625492c8a5c70d3c84552e186d209141a842ef8522035404642e785de029417352dfa1221fc296ec37b25b70be41a852d9810e065296bcb9314d618b45c452d58b461732969c7430e2d4b4636686ea823703b40ae41158236006408a52cf89b213fa966c2c521014b2e29992bea5930f4c20852c7860e1a842e852c58d8621a2961c0d701194b064148882a57f136428052bd904621242e5869f09e54aee2b083eb08ed4ae62b58548a56f136428152b586d60d1a959c08702ae064a958c6cd0b5e117c2a986590cee159c38e52af8d6a1762956c7dd21221fb2955c25720f94a7e28e929f09e94aa62d78658a54f07541e052a586d20d4a951c45f0aa54a860ab8554a53f20a494ec87921414a6e41c9299904a13d294bc6cd21414a56161839aa5271b1c8e75291821e140a947c5b30b6200c2946c4d90aa54a2e1ae8716a4d7156c93552898da24284943d13707454a160e981cd01754a0e26b8548a503042c0bb527f8a3a49ba93ec369074549ee12b865aa4f31c2434890a0a4ef22041799119069149d689886e6a4e7095c1a8527185e60d22937d131214149b63978352a4d7134c2a35269900e441c86e910b00120882933c0610932) (q (ReplayFast.packedGroup 6 0x168c30f86e910e6212443587030b9538462f693f48183012c0608e811c22109c2108ed281833a0470880c11d8e10842c8804b026a3a82763ce111d02012c21084251da13b0e2ad84d309e53af638e902d21413aee2a7815e9d470d2c8404e938b1e1c5a740c12b018138963ad90e90449384670880c11d0204ac027804b1c493a06027804b0b2204e40958eda9cfb39f42168431203939f68008435200d39de0c487169c7b10c46c34e118182384407f8ea29c4b50bc76c48318da21444418929c9c4708cc7b64e11826a03026f8c05f03c21d2a6eac1d50671218e2ec83af8d6a140a199d23321e20a2419940c1875e013c026804b0182375421688631d7a3ebc2c8812f1e55218e6ea803b086203041d78e111c4616442c788631be2012c027812f1d9137c62c7804f004200546f88d991d0e1c5ca0981110a6651726f8c58f1be2013c025812f1c4937c63798021002a406ca2f48638162013c0108015004638f479a8f491a22218c38b8f2128ce08cc088944f26e2059c1af8df11e62097c3b58f2e9c4738446ea8431085a03041d78419009e3f9c7408edd203a218c379946290c71bcc011833920f2218a708ce111baa10b420c80b30142013ca3894529c233754218842d01820ebc027804b1c223b7c80e8591025e3d22708c3af08325192039c26b00e5375606083af1cfa1064027804b1fb639dc6c38ecf0352375480080cb092210d480386f31e963ceca3685930e2e388c027804d1f5651847e78235054e38448ef82209c47013c0268fab004607840ee8fbf1f020a144314e11809e01347d582a70f4e4374885932900b63efc708828921e1375602780c1075e012c7678591289525fe2d685d881830ebc027804b084210940609453244a3b1a060c055084a108473e804b0182408476840c188420ebc02585910182388c0978e3a81830ebc2c7859128f2014421484211cfa25fc234849b0832012c76b8ea10de63cf4025804d1d76406c01080150e2e519c088944f26e2060c6ea8ec31d26016c15380c0a8f310642108425016602840259479099a3b42a3cc055204239f2912c12f0b223cca1dbc3b7244951de0ee821ea41f0d7c0af50198fae0c227f9c53f1c613a1673484251cd93a0e213842f1fb5233636890a0875f39f41d78e83009e012c8818e85203210cc76c8fd50a122332741c04b1d0610842138ed31cfa25fc741c04f00963a0c76d842f1d9d3a0e73e8567083202cc050804f026604bc7418d951e8a3fcca388594a0071ba485c8304919b08d44664ff38e1e51b42cd43af875e3fcc21084271cf53fce027804b1c4a04cc7414ed5876a48aa1d7ce7d1daa400c7f983af2811408628788cca0071c4c38787150ace02c42cd83b324553b5676a804f0096400c7f481331d91400e21084271fc13fce0279003084e10947f950039fd210cc7f34ed59cfa3b541db940892ff143c4bf4f3f9e7e400c21b90069e7f10bc21890209dab406c76a4ee1884210a421390129dbb364c2168d869dab159c20c859b0e2e02cc05880a1076a165c907867505d539f673e8ed51dc23b742138421009651b479f812f1da551d63338205061251ce9b485d29dbb10842138d8b1dba440c20c80b301421c5ca38c66d0999440e2138421084a402a770ced5009e3b8480c901f885e10cc8005019809e404680c842d2005401615691029dc33b54025804f200a3b6c770858b025e3d12802c42f1daa3b842c5804f1e763d2e027804b025e3b3a770c04f203e10bc8024edd9dba109421084272022012c2c685891dc23d2a76ecedd009e04cc09794709dbb013c0258edb1dba10cc2c48ed8a8e3407c2c68f44a8df223c897546d804200540c38110a89f028400a944ea8d70ebc91554698db21bd2a33c021002a0d9408854658de619ac323501b8042005480d537181620284174501b8d92045a806c15705f20d4a7a1c55b26bd3b56027804b1daa10b4210900d20363b642c3812f1e854036027804b0b0616447a3cedd025e3d1a7a0d3710fd93cf633886469dab013c0258ed5084a4014767858728953b5676a900d1da2161c0978f3c9dab160c2c88ed5025e3d02a16c69706093a16027804d1f6210cc7d74e7d9cfa013c742942d1d013a160278e7d1d0a160c741842f1ced39f62108427084a012c73e94651d16161c7138e3ea8cb160c73d545fa8be1c5aa31c6470c8a16b42ee546181620284323867305d1517e088945d86c60ce2a2dc5a30b953b860978ee0a8b31f3c1845457884e3fb2a2acec7025e3ccaa29cfe728a310847ef544f83160222a26c6a30d2e1442a25c12f1e753a8e027804b1d4604ac71e54498d9a1c72a23c45f0cb1511633a80870911510e1b590baa8831ac435c8334a87f0d7c1cd543d87a21142a1dc87328731f3c1815437840644a29bad3750dd950d610286670ba550ce3e887eca4b300440019258a10b1b64842540d86be50329c3c667270d50c626890b0a85f10b4767542d809e10942168e76a857012ca0b5429884a10b47ed54278eb61ffc1fe53958dba0cdc9ca5425884a3faaa11c215284319cc38b4f9189a213ca755c50b1d553d567aa823b1f21507e9b483029e5b08d409c8e489d7f01340258ebf025e3cb2a0ec04d009604cc09c8e1ca837013402581331d55506635a84fea82f505c09781351c41505e71c812b1d3d) (ReplayFast.packedGroup 6 0x52ae1f594aaaa87034c04455418d4e1aa430a553f83fa2a7aa33c38128cd54f61018a5aaa7705641ca85550d621cda3f5c7eb10e154e60e1927ca24f168c3679126a16f0da485b5537a6d20c22a9ac6fd0d9a53faa99c6e3066154c62a886baa66f1b0499b552d8d8254b4441551f86be055ca8f552fa5be0c22a58d4b1060d54b64149400aa574d54a005529827e05caa93c1c30749549636c8732aa0f1b3ca835523808a0242a40c35f29014f5e1ec93d6a03340643845521840a0c22a8fc5550d561c5aa8ec4ad0175546e1ad82f906f60d4aa8cd03704ed545e08594b2aa2b011404549f797d615944fb5511909e21443eb88292a220c1aa89c4a10b2d52ce9d594b2aa231a8c27c550f81ae022a85cd0b90dcd54360fb8302aa1713840ad8554aa13080c96a55078c3e1ba2a82c3912a071b8439b5501a60a13e2a7fc6c324dd519ea338736a9fb0be4a7dc38f06a153e683e94f786a206dc0af54f5a0de1732a79c6db0c3553c6a5390a0a9df409427f54ed8ad61502a75c62b16a553a636a856b0e41539e3158a08a9cb0d8496954e38d7a1afc5c55245a48a166aa70c73b263525560608954a9bf518c2ef54dd858606dc1cd47598dae1d62a6dc13f24e15366016801d022d535e01590c6a9ab03fc18254d3898e02eaa68c6c50e821c5a8a8d15121411bae08486eaa99f0ce468f54cd81fe04fc0c954cb81b60642a64c73d2765531e08594bea14b42948f554c58e024cf6361933ca9870dac897909723d55306414884ea97f1fb485c912ea97b1b7c30d5469a8d22252a5dc51d0a4e30a2853d0a70e3d52e628e8b7aa96f06d4079815ea96b07dc2ee54b3a1424c2e43987cf10464c2aa58c6a309e952be0fb943ba8761bb239cc3810e7150be37e942ea85b210c4228873212250b437454ad82160c224bfc63512fd52ae96084f8a953424418454a7a8b221caa52d2df0749528e315946e8edf03443b751c18c5a470294fc4d1253d528608386eaa93f007410a549d8d4e1c5aa4dc1ad0785526617182a08e731cfc39c52d38d8a4b4aa4bd271214a44a2a4ac88f2141524e1b58bca96ff1b445bf549187d2420aa47c61b0c2e18e4207548d898a14dc2cb529f82161b4494f548b898e1222a44c20d0bb951a643a912e99df29040858c7e99d742441824ce199d6338438d8ceea85f210c439912ea7f70dac43248fd818223f29f7c2b905d94f6e43986e689f713ec9a9d3530611251606089448e73195439c5371887a4d1630d863ea6371b6439b530b89ea4c163518304a4ef1c0493b52cd8dfa1b349375131a2621bb295cc0cb27dd497624a925ca56319b495850e78346439a3bac1a30ee93b3e30f8ecea4931c449a248878352221a8bdc2af22f540be24e92489fb7032c8174f3f896e3f6a76fc66f1dbd01ce01e80729dc33b8479f52b38e2a4b32954c1a527b5493630f9304a3d303148f4511d81ba4c2a855c2bd2635427e26b92b8a07f0d7c9594247855e091a446c0cd11193ebe24a888a9ec30ac488e48858d7a2212228c48d08a13aee0dc8eba9de70afc82c4edd81e64fea436c0bf10d93a8e39f93709a5319ac9544cc983723eba65ec5f91db925461618ea2902f1ceca3447c1837249323dfc73b213d11de160903e88eb244c361866300c2016c02f866f0cd623bc4c8820504ee1f0465e847519921c2223accbd0cd62644489942f00b60184331805f0cde23bc10282770f7e205c23b83e712a20fac4b987b7223251f4499909908d201746948f011ec211d40228567012215140ab89889a5332f433589911226016c030866300be19bc477820504ee1edc88c947d12661f04361825d215634a43844cbd8cd62644489805b0cc6017c33788ef040a09dc3e086c30c9e3bcc65e87089de7193c3358991122650bc02d80610cc6017c33788ef040a09dc3df881708ee0f9c4a883eb12e61edc88c947d1266426438a805d08ea159c2a289890a9e3bcca3dc1e7215511d6030805b0cc650bc02f88ef04ee1efc40b8475096e51eaa43c5ed2199521634f8546a907055c2ab548182ae51fe2aa86b906ad51f602e805f24e151ee386945ca8f312cca38c2c5017551b611982351edd519e3598350a8cb081413b47578eae40a2a30c50328bf03fc184545d8a62165aa29c1d50b39513e0ab8faaa89742642a3542f8cda2592a09c2f9065950060849358a7eb14cc37c53df8daa1c729e9c531259d4ede1c08734a6e30e1c9f053038c4607fc33392d4a5fb00ac00c8214a53b119c8f94223a4b2088a919d2fd0cb5489606490cca3bf1ae4198440187961002880c2632391433692c9400a19707849e950bd8e7a1cda08cc047023128462ad85630ac22842810c6d70da21b54657500181ba03642cc4fdb884a39f2543c3eb07d22a1a7dfcc35260630c27d7c0fb27bd3eae26c8554823706e408d4f558abe42f27a5c5b900613d2636690cb0e3911461e6846b08a13cf62fe93ea9c473d5411a8e229e7706bc06991009e5f19b42dd845d0cb13cae7958f2f1372080c4e34f2f83fa07fc4ed4f2b934626c410289a49e4301a40258329064207bc35d83db00613b7e12b82989dbb1abc35486b503de3b6615d822e8f3f1e7c3d24ed78796123c239803f248643343b48121220e0ff2769d07903b13b4633285ca9d9f1b3c2d193b70dd13b1e332903c9d03)))) (q (q (ReplayFast.packedGroup 6 0xdac8524921921e44ba48cc1e10ee916262d7866f0bb219bc2d7865f095a5944b26820d041607dc33b861d0b121a3c48c892092ab1574a744937809602bc1cd832a924319bc1b294d100d2595c4908955126e1194b2e4937994232c45f08c9722521b54b27492180d2596c232965d0182256449b9655124159761b29285006259740aa807b032128b694280bb00f628b2b2ed65d01752ab63688aacacaf19bc1b294d12cad59760a885790062594e27085548b1319bc2d7865f095a1b1c1b287172ca25934b29820d0416534405880b50d0a0b2416586450b12119c0169634ac9f15acb274c958dd244bc64a565bac7e1ba443987cf22522f4cb2ccbcb2cb22f8ab2bd6571725162603484650062055427085550b0a162420b8444acb315aca34565796762e545a3965586d62212b29c087273a117c15f82ed0146074c516565186ca0a7c14c807b23614dee35e851d26f5593e3e687d7205621ec38e86e9196159361b285af0cde095c32d92092c9a055ca3f835505961cc40df920cac9b1b1c2d7866f04ae196c32f84ad2c9e119c1ec964cac9f48242d7866f04ae197c034865b06ca021ca44939d08ba0a7c15f820b05da028406c803102a60642a34d4692891593612b836505f2563497591db06a1482612b92dc86fb0df49044c738cde41e262acc5518e5592e15f8734ac932dec2908b52a6d708149b556478a3a3212635c44d090930ae63585290a3e30aab22cc7f0a3e325ab21c52b0a4a31a2b20c52916a531ae6358523184951cea398302ac7f1b34b1ec6d1193158ee2b58b7aab070814ac156398aba2d8ab1bc1570ab1324e3698c92ac6b049c19c832aac67165c2cf857b250958c61ee95baac4b5894582562f8c4232aa3d5c6d50f5558b6315862d151958ae637855d188d58a63168a82ac270facb0956278aee4a82b12c1ff1531588e594820517255886269855b027e150c9358567089a16640be8482ac3f0b4c7b855e1abc22202b0ed40f0e3d586e407881aac331b6cb0c482f90a620bab0cc7410a6e585e31c86f4ac2b1d0429b9380872b0d7c1ca814f06a5584e1f48c18ac230f9c3179386ac1f0fac1f48c10ac1b11342a3555789a6555aad9c3932b660d42abfc4c9098202ea7a5d57f0b9916de2db8f4a8f5720b481584d70ad6144c854811d0f554a962b592a4ac171a8c2a156098612581e07f8504a54b21cc438883720564a942a154958d9a52529c8d39110e151868489460a7771b8c9dd560582ae546a89fd13f0971580e06884baac031fd43b25545827e5512affc24504e957f6af087ccabf70fac1f48c168ae346f441f8570a25b1b5426b856b225a42a2afcc82326b157de0418194aa7b0814a9e5191808e4642a9ed53d159d52a610294a904ed57d616287beabe74b7c18254d38e761efc259931a897f12fca69429b809e0a6a9a7c157269d57c61028b1cabdf0f5c20b535582124d52af6c18f032257ae0218116a72713449c955e98c76205a816d0a1205a1c7a3b8c77108a5579e36f8734abcb1fbc8a452cd8d7a4b32af1c44d24d5578684c8542aba3006cae8550d85e25432aefc31106a157762d695db8ce21762aecc02b005e138aa95c1092a5556a601795a8aa8b03fc0c7508387ca420a3fbc52b2a891d1e3a387f707e1176e2d685daa4ff1b4493f55d7831e064c069808ca5d31b1c2d692e8a4df49e43eb83030d3a1a5c93755d58ce255b2ae9c2d30741007e032801f2b8157460158116ab5300ac27195a8ab9f56ec1a855cd81b642faae5c1270655572625584ad28cd4abe27f870d255d5716ae28a6aab8f06c40c755c58c4e2e3aae1c6bd226157061a9835500ce56eaadfc06500ce0d52adec0c1129d56ee17f8301006156e60328063032556de0ab835f2b1d428e36190a2ab6b0e041e0527990f649e2ad9c2c50e6956c61ee8030ab5f1c3439a55ad8ca61aeaad5c73f07021cdaad4c6c705fe16cc35d5305a60a150aad3c1d10785569628c8504ab47133c35194d4a823504438f53bb86f60be49dd55a183fa0c0a9efc56b27bd567e2b59448ab3b186430b959b8962103aaccc6711231565e36395958ce24f72a6ad4d50a05564e835820ea87350e44495591827e151aa76c4d729d952a6a5487baab1f0be41c88352ab1b0be41c88350ab17210cac4c7ef0749561e33885dcaa4b09ac18454678e76549239cc35b0e721cfca3355858da253fa675cceb0d221a749b95583a25e560681e88730d4250e2abfc697283d55f60218088aaf7529c376545fa8be4afaabcc6c30f2e1e6c84887090d3a0c12abbd36925a955d626b8540aae71b8c2dc86baaae308141018a58aadf010c06a8088aadb020c2444ceb8d7a33aaab5c6bd24dd322636686d11911325636786d1192949d635e9274aad31adc1a85567aace0c1a675d4ff108a1a5c675556781fe140a9b5d36b0611559617c838d06a1276e5af856513b5558e26c9561808e140a952d0bb027e4a92639cc730aba3122aafc6c505f21b7435d555d8d86210aaadc2052a7d1d563aa86e8aab30be41ac5527859e549aaabc4d718d555563338842949308141018a48aaa7156c2b08c50aaa3156c2b08b5caa9f2104403554d821213d2aa3c7d72a8d552e332933787d64cda62ac55b0ac231523f8c84b0fe1552610192c6a57b0fac95e55478d2e0c0aaa2c1092965) (q (ReplayFast.packedGroup 6 0x3d2abb4c6811d454c562599314aecf1a04a33576588be520abb1c4b30956494a703c1b91c0d3e5e36f86810c2d3d6e7ad823504663dd27adcf5b04763e5abb0c71503215d7e01780270046006c1af95ceaebb078c92f55838d9a199cac15205a8ce48143df53ed879a114c9f683f095832b645608203148d54c6a988356aeb719c42ef575981da03c42aa575780ce0b14b58575585660892b30c6b12cc13c0e02f805d1e05521e24e9486aea70ed48d85751817e015aba7c19d019e1de2ba6c4a308295d2e39f96a70e6d5d262cb80db0b355d1e360856310855d063a085330de9524e5fb9493193138be7178db49c6b47c43474e2f9c5e05ac71a441d883a0f2c0f0849d21fd1f26ba087c915755d1655a8a6d040a2962ba1c1fd03fe2e2aba0d7411566187c55c57418c4e18b465247c9994e188c655479d8c5e329a0e4c1c90f3a1f22765c13b025e3b2a762c13b025e3b12b71c13b2dc55cfe117831903dd5cf605284ccae770d8c0c85739a656097ab9bc1b7069e4902b9ac53b02bd5cce995908aa2ef45dc16c57318dca191ab97c3d1092a0ffab96c0a3016e1332b95c533215d5ca61788344ae4f2b2c3f68adcae4b467c96e572383720572b90c323062e0ef2b8fc05f00ba376ab8ec1291b755c6e02f82a504c6435a3fec7fd0ed95c6633985d8ae2f0d9433794d0ae2b1d042cf571389520f4c20b485b8bca4fdc3d6885b0c655c4693483ff2e1f002c0089178ae1b0afc8c79052adcb19acb72570b893e19faac0c45f0ab1544e2bb8554a12715d4a8985529eab424c7aa4f4bab021a4c7a55581ab021ba2b84c56329655c1e24684baae0b03fc28057038956119a969c66d25a55c062b691bcadff0e141de56fd88ca154ab7dc55f10855be635e8565285d44c635e856522615bde3a085370de95bd62f685e51fd948961539224ade70d7c1a986ad2de319b49ee50f9835a019406d90f8addf06b40ae56ed8cea0b9a871c1b121c5230e0338063052e230a9fcc49b27f14bce1e992f30b6a105ab75c067058202eab74c49507a20ff20f9c25f03e61962b73c0f31d7547760d491dc9c3f04d40978e1eadcb16bc32d56d5adaa1fbab71c12f1d655b860648056adbf1b447a056dd8b6a49ea936c6b30d62055c950835f24d95b6e0ab96d986be0d4ab6bc49d03ba43fab6ac7db2da51ce635887390aa55b4e1798344ada3108480756cf8fb60d12b66c0af00424ed438b836302b95b2e3ed8342ad9341bc76856c7809a012c35b86af06615b1638082f30ea15b0e3e7870105e6568c3a8533ba6761b9ab60c04f009a012c3718f890d6e0cd2939c35d24e55afe93d82572ad149ee337927aab6b1844b3643338e220cca8bdc1a322f5562639f95b4aa4b021c92754538e8a514aa71c67529113b7e1ae8ede80e7030c03953a18cda4e8288ec43d22394c6e39d931a97af1bf45eb54a58d86538a8b9c2b722e53a0635f8e80a30306748c0520784f6481a796c2331e5943fe2f690ff1c2109be137952484e352943f6426f8e0609bc1389588aa4b210c42287ef212254941d255558d7e5552b5ec2e305c202eab5dc55d10895a8e39e96a2a6ab50041799354a6371b6439982cb26355ae608287ecad6f14c42cd4edb825e3b6a346c6df0d1a1cd2b5ac10b0fd9420e2b09082ad6715f42ce56b181b6448ab57cf552d5b424c3f656aba50e1ba29b9c10526e55aa61df9315857e4c52b53c38b071202eab52c73d07121cd415f912aad4715dc2ce55b586b656d2af9d5f32cfd4e96737812b1d95223e44793a4a93301eca4c56a18cb611dc30d569f80c601a4243569da59248c4240543d892e14fca1e569b8d621acc07e401f86be019403380a90156483400f45b18b621762b4cc55b10855a5e35b86af065d324e3668c928c1f183c35d4f8b86c607540ca4f898dc618627bfcf7f1f123e2ab4ac4d909ba431ab49c1ad218d5a460ca819101da4bdab47c1b103195a3601881532b81429e1b590a722515a1e09f9686aaa355445b5855d16b15a2e1799684ad130ce47f64201840244a2b3ec1fd2cf9535e3808b3e97af1bfc3808bd6a717136c2814fb580ca019c1ab4fb38e1e06527afcfb327163d7a7b1d4d704bd381e0df83529c0737ec7da8e0704d23dc26fdcdfb04c609ac7014dfb9bf609947b15687848a4ad2b42c36b06893e2638d8f88aca729cc2b08a74ac630554b29526385720afc32d51e9807e47a2753c1b7218d390601592629c533a9c720812f1c513a9e09581351d4d459e1ec84669f77459c19845898b5e16227dccfb908423eea3e8c7d10605408635c86b72c61324e8108c92ad070b1c1175681895e1042b3fc36b074559f6ae992df22513f562328d289fa33f442108fd4acf705442aa565d8dc659bc35d5403acba500c7a8567985a609ca121c1fd048559de0fe9128aceb0cc4b39c0f70d7559c605280a3073559be17d966e926f01340588936a12f425c376565d847659722c4c5890cb559be17e8030acdb0b24117502d8d9a40b275ec6cd1d7959ae0aa8558acd33f3411a8fa6accf135c2b590b0accb4094018810d0a014e262b394689fbb4e247ee5663810e1212b30c6b9065949de3619276acbf0dac1a1565da8063e3a5ddcbbb0ad62ef2b2dc6dd2ca9595e07780f10d75595617e832caca306c41cd564f848208e47c74959a252) (ReplayFast.packedGroup 6 0x59ce07a9672b05f0364c16c12f1b6160ae6e197131b810a560df87310caa0a52c14d7fb1b69609e21284271b8a160c6e35825833a0aa4406582380be0abc8855821812a0264247848d0922124c6e08dc31b9237340349713262a08dc6dc51a3854e0ab46dc91a31b6d607e119981d9b76606e18b8db4b03300ec6df5817862e36b2c0ac0f3024d604e8b18dacb02336b4c07cedd1b5d60366dc823b01a20aac99882db04c636dac05c3a91b7560268a09807876a36eac02c0cb00ad600e06884bcb003106c6df50d984c64362994d7f51b6a034442e91071082127443b85e126624c9c6db82c7265236f40d397ff9b5a5ff618b8dba90ef5f8443b57fb862236eabfcd0691b815fde3bc91791026004422b57f581a20ad411a97f3884a521abf8c4211b7d5fbe3bb97ed908219ea9bdc5e521c24deabf4c3131b755d566e285e1054e43840b682cf196646742478493092237046e68dc9009e08dc6d880df20c636f40978dad037a5d5483450e18002002487042378bc2013c30885fd1b6a372c153823702da1a1483b8dc5086a5fac6e197e920d15fae030848d23395d56204816d046e181c2f0804f2eaa43a43ad80570066049c07b965cafd317f42c3844aafcf0d7c0ca57e5afc20ffabf1cdbd064636b2817c5e308460aac24797e107fe201c420902eafc30f2c6df57df8bda0f2c24e8404afbb4ab4b6941c9a3920e7c0ce81c886970d2c1b2908aa69317ec9a457db86ca01ec0ca4f6faba64b7cad04f378cce19945834e9f9e6e04cc74f4e19826604e409d8e189ba70d747b74dcf9b9e09a41318dd29b9f373c1328eaeafb35f5c4e0810913715f5e082810715893a26beb8e8908de3712bebc47308d6370a8c4c0cb23124fa2beac48d08d64fb2be9c0cd22295f4625897d08fcf1b1c3f357d1ab6a18440178416acd336ac6cc85ed1a95533e36294ceac9f11ac9f495f39036203c22953e988d65c1a9bdc2b5047246729b3c6c50672337a99fca9f156a1474553529b8962105a84dd09b0bca179c6cd509b9a9a178c6a0507da6624cbc14f400f801e0ff2824d0491efa08cc7d35049847208fc7a84f6fa0fa06dc1a84e63ac9e59a272bc4d325361502716ce631c5a08d472b4f5b81f205727a7cf4f1eb53db633482769ed32bcc2b189bc9ebb19945784a89a6062a22622c5630aca311277ac6d126f53bae268851d09e93b960828cea82db5ecc0b649938a6214120b6c16d132539f6298850082db4cfc0b64e7986720cba717c435086239e2716c239048239426fbc26904ca39220b6c16d015a00a44ce840f2c32105a6f7c35b1f6925de2b0855d12ed37b63379200923f19d482448fba136151a47bc029082d22be034806727d122b635986b70c2922a6901865c914b0bccaf942e58c3a10a473e416d8156027c4ce97d102da0b943a7c2ed26dd0b9646d97d1013e02ac172823f048201a40318059002e019c0138065041e5f4c7b38f6f1dea3db46fb8f5d045e0c5c188849507a210a405f85e11d5e3da41ff81a1055e1d3a0b6c8db047e090436e97d10156027c00b8067004e019430e870f0dee22a40b682e5041e5f4c77a8f5d06220cfc7b4416d8dba187438786f7048208e4054809f00c6009400b806506ca04440ec88f7051622b445788a5038e38dc6f7816d1dd522be30e8241115e005c0128111038e041471b48ad8152027c0ec8017004a0444031806511f622b40828e2f1c6e0c5c70f48f78152027c0ec8017004a044411f806300ca23dc47d88ad020a4d9c71648f7802e0094088823f00c6019447b88a5038e37b4772816d1c6523de30e823f11ee22be02a96f7115d23de00b80250222071c0828e3291531c5411f82410152027c01280172faa5f1c1b2891f11ee04440ec88a9038e041471b828b1c655f5605580272fa6480411757d38156027c00b802705ca083c7a757d18c3a4e527a7c239048208fc7a757cf89ae150abe6c6712d3d5f2e17c8fb4af930d949a857c780ce019417c907c931b36cc2e38dbe92ef26344bb57c580ce01941c89558af87019c03297c186b60d52bb6c6df0b6a5db2bdfc2ed052d26369ad898caf7b14d428257bb8c5a080ca53912e875f0ebcac357b98ab25c8c2a957b786ba09f415e8357036e02eabdac7072ed718b4bb543018b5e00b412b830124f647cc83e84ad02b6119abd9c06700d247caa44c67329115ec612b835d1dbe5ebe14f80d501155eb62d9820b2b0d58761b5961d2cfd5eae1b596d52cfd0a36363828caf4b5e946d057a9895a476abd3c42d1b1d5e962128d98af4719947a557a1819603246b2579fa336185a4dbca3f040626dabcec4ab09661962bcdd2230ec50a361468210af2f1a84181555baab61b1c3649797149d556e36386c92ab55e6636386c50c8d5e5e1018b0caf2b07fc56257938cce5dc2bc8c1d50b35437e86f85caaf1f07741538220af1b10f46c7578b8b464d0abc4c10b14155e1e0df859aaf0b289408489e0917f03fc38986c50d9256e445f8976af071b8c19a57818cde5dfe2da865aaefb095c12e8212ad53080c4905589a6964c5475154d38702534ca7087bf06b61cfcb549588aef716d4340865aaef31b2482457778732049abbac6c92ee70cb419881bb2cea049a08dc5590236154abb8c2051e955dbe35d831d0c355db63408614a6f342449bc576b8406))) (q (ReplayFast.packedGroup 6 0x370c7449706a20b0afc8914603846a36e220ec31725fd0dc66598db506e208cc6dd8db3262e0a2e147828b0b290dc66da8dbb20b20ae46db841d1b7d003e00781ab033e36f46d8980b2425003e21280cb093a0ac402f91bd101a1de483a875b10120dc430185ed1b6a4cbc6d9803900ae60e46d6850f001e4772301c05f056212741b880cb0eee43743bc8809084a200cc248dad30723d846da437181961de4404842501c6178440198491b5a049c17e80f7303e4ba497e8db284970aec17482610cee32f424783f5196612ac3ba8dc3231a20044039111101e2104882860323c236dc1588faf1fb619fc125833b06e205146de8daf19925dba8f0c2bb04c212ac6e1918d10024444882827f2ec54416998822f1b6e076c76ac2b104911dd62f087751b6a0aec17682e906c241f4339863f066e36ea3bac5e1091e032c07185ed1b9a12cc15f91ed1b7a3b548cf80bb1b6e01940f087751b5d3b560258dad1b763bccc16486180be098c82047a9a1ba432a071c0e3220a37142168dbe81c744146e280e309225d4a071d1e11b62038c02e8daf036a291a071d1051b8a032c76a80e31b6a065c3d48dcb0472613c8ce47a9a8d637043d48dcd0bfa36ec430843f209947868828dc501963b540718db5032e06b40d88daf1b7a0174159919d046a36ec3d48db91de6373276ac5e128d637048828dc501c636d40cb80b72fca3b5420892c90792370c6df8061260200ec430910b0ee61fec11c83f11b76372c2df91e0afcb038cc278db49dab1784430946b1b82038c6da8197087e372c6df823900761dcc0308ed4a8d744146e280e31b6a065c05b80b5091e51ac6d681bb036a06bc6de8daf1b620acc02e80cf221646f4406910722de206421284b90f523734bf285e10d1e1c646df8e89308b1954c22584d883647faa35d82d220a371424780e31b6a06b40d981b11b5e37246de80cb0a1e22228b9c49b22e63702882d105309945ce24f84971b9a370c1e98f3ca20b61446d681af1b62031c0da8daf00ba06f46e480e31b6a0acc8b98dcb032e02dc65987a910c237346dd86f3220a370424d880d0f8651ac6dc8235111951ae220972d014602d4a3592190cea3a4ac28c8612e2304bc2c88db0ab6b09ec91d5173a2e6031c6d8859110c145ceada80e31b6a08e40cb91731b82179c2149711309f0accc26d84f1b7945ce0718db5047256d40cb91731b860184c2687a91b9a613c6de82b30e9a1784987584f836206ec992584d88762182c25c6551b6d4dee11c82b526f5606e2da86550c2d56d6ada8dc90936370424b8dc322e745cc43057539b9256d60de81b3264b60b46d64ed5ae26370a3bdc43b2e990b7e15582de81c75ff407141ed8c0a08ba071c0e30f523732071cdad016a07b4ada8dc1025e36c46dd81ad036606c46d780e31b9236f43bd91dc83db07b4523c12f1b5907b60f181eb1b6e07b476a80a31b6206b40d88daf06b236f46dd833f2ea6291a8fec435019612443b94a479b6e36cc6dc829704c6291a3bdc77b0f06444440491fd03b6078c0f58db31b6e091c1308263264a36e28fec22f2b6a17842ff8dc11b96126c21498489dab5ffc05a87a9025e01546e68db11daa06b40d981e3264e038c6e495b50bc237048ee850f09361e0c40484029dab36cc11f823b1b9647f46dc47a98f5221866e392ff027606bc6d847a98f5221846d847a9825e36b46dd981b016e612c3d48dcb025e36b40638197037636f415b81b51b5e01743bb8841037a372438d8ed52e15441621f840f0a72415e1ea85029dab17842f691051b812186c2587a91b9602d40d781ad036606c46d68daf1b9236f482b8dbb1b6a218406480cb1b723b546e24861856e1c6c02e8197016e1de444488610a1e19f46e085e122091ea6c268db1035e4bfc3d48dbab09b04ec6dd87a91b8d612e24f98471b9206f497f47a9b08e1ea46da9057302d611e24e8493093237046e28dc322e710ec83447a98bca08e415a81970f5236b40d78db1018e60dc9bd47a9856a065c0978db1035a06cc0d88daf1b9236f402e82250e9a1ea4064916f22e636e282bc12f1b6236ec05180b5308e032482b58498a1e100ac23c1b11b7a0adc0d98dc90e36127c0d68daf00ba065c8de877922de218433e85e1266261168bd8db6a0af415c6dc51fd814602d42ff921905da4cc41b091fcb087002c6db84050bc24cc28fbc27b05d1469e027816d01764bd415182c7057a36dc6da8db903c2469c11087ad10c247dac20c48b0946371421a80cb097948ce2a59232b07f184494d575f82da5d7cc1ed7fb1b795d7e15482b72ebd60ee15282b12ebf36e46e680dd094e466a111c4290472179c1114329997a123c15d80cb084a0ca4c0c983a865332cc3ad875f0ffe0ffc2f09331045e36dc01581ed06460ca435d8dbd3046065c0d581a31b9236bc2a687c12ebe431ac1dc4250196123cc028edd1b5e0174c1c85e10bfe0ffc6e69107064636f415b81a3221560e6997981f1b6546fe06c91be931b12341e6845290b736cc4c6885ab06f10c46df51a782da179c2f28dc1234e3732c1ac71b2fdf3724098c58b0b0636c40988dc6a82b0b046db805f057636e41648dcd0546034424997ee801b069c003910b21ee1e9c0068226800f001c0049414b0670a8c15d8db503c2039e113877f01cd60c6152826305b5) (q (ReplayFast.packedGroup 6 0x4bc21d843f1b6236ec6e28dcb019660843c583111b691e4620c80531b5a026c01081a725fe04bc21d843f1b6236fc6e28dcb304200ec06583711b7209043c7c8d90ee51e2e11c90e10e990dc60298dad013600b43c582bb057a0ae46da8dbd1b6e069c02f83712216032c6e2840f08764bfa3bfc77f21951e2e0298dad00420094071872bb05e02ea319c0250042038c05d80531b5a00ac65981a9033606846e48db11b5e46dc07c860b045d0dc63d391d7219502563c783c50f6a1e2c3d381e1048e087c16991d480a702540298dcd059236d41b882c51b6e0afc6dc823523490dc604a80531b9a0b246da80f31b5e0b2c6de82c51b6e0cfc0f0809b107d014e42f809501e636bc02e80f701ea026c65986331b720ae415d8db71b6a1cac3d280530bc2401411c8dcb06e218046e04371893a455406580c71b8a36c41b885911b8d014e39587a5012a18cc6dc82bb1b6a03cc6d782b91b6e078442f805d01361e448aa885b1b82014c708485b812a02e401684168e5703cc6d780950c6636e415e8dbd057236dc19f82bb1b6a078404d872a8c67607411a863290b360643b946338192026c01680190056222c249849d0f2237146e085e123ce602420c8dbf1b96495442d87610f96216416d91930c65222e064885f01e636bc02e809b012a02e4016888b1b8217b43a6488b882e103c2f084192339217e04a80b9014a03cc6d780f701ea026c0168021004a024c04c81a50332068c6e48db11b7a418c85582c71b9a36e46da823510be3704c13948690bf038c65991a71b96180420b46139b861784b8943bb877636ea04ac0952fd236f22b9c48b096212cc2568dc11b92184c6e1409581e636bc02e809b0346025418d8573091612c425984ad0ef237046e48dc31026184e29f888a8ae7025418d80f31b5e068cbfe8db500ba03dc07a809b01c632cc2b985e1246a4d246e08dcb0472217c6db86130caa37246e1849b0a7e5fda42fc09b03c20cfc802883f8f4a1cae888824c8c27194c32a86bb0ab21caa2b9c095063603cc6d797fd1b6a03dc07a802d0ae6184c42f8dc28c2700b404a86132536370418d80f31b5e017404d81a32ffa36d407a80f70ae61de440983d101c632cc22b853b0e561aec329883e8e571cac2c04613812a0c6c0798daf00ba026c0d197fd1b6a00b407a80f70ae61de44098dc91232370c29f845707a2184a48ccdaf10bf195441fc9191b6d15ce2b98dc90936184e94d8dc08ae732cc94d8dc10ae612546e145738d1e194439586ba8637008401280e3017a032c05d84a71b8902560798daf03465ff46da809b004200940718dcd063602f406580bb1b8a128c2528dc11b9217b438d809510be5c2a04ac0cb1b8a12946e484a11b8614fc04a883f0ae50c6e6e6861301e636bc02e809b03465ff46da87910ef2204c3bb8841005a0c6c6e490e30bda17946e08dcb2e2660246e18dc50a7e6102871c71b01365c2a18dc791005a47e46e08dbb2ffa36d42f680f31b5e017404d81a30eee437407b80f5003232cc18d90cb044e1d3435d8db703ba08d46d98db90b5e5df49844791893a1264c1546138dc603dc07a8cb30b6a1aea305c60b0c261aea14ad2fb3059026e3c88dcd21c6370414a809b01c200940718cb305fa4a542f085ff0d021a0c3078dcb01ee13846d685811b92477444387831b86202432a98491b6e108cad68dc4a52b0a5415191a3805608ba3c8c2b70f2236f2871c295307a0a5401682b7307e37323c8d7fb0529183e304860e852b36d41568db7056636f494a834f21c60ad46e680e30f223724398829509c216023c8cdb5055a36dc15a8dcd0caa370c1598dbd252a0d3c6d7833b0042468c6e2809b01c214fc954879110264c0422a52959b6a0a9c6dc80e3004a0a8c87182b31b7a00848558db101760ab46db82b51b9a00ac659908b05c64a5417e872d01ee291a871cdb5055a36dc1538db9056636f415a8dcd0546038c659983b309e438c1cd82fd1b620ea43299675064e5c746d6584f856a37342568dc30966372401091a31b8a0ab46db82b31b7a038419d834f1b5e14fc9548791102661062288dbeb0770ad43438dcca3470ad46e680e3094e468aad6d83b055a36d2396c72d2b5960460d583131b79448e0d481a5302115c60278491019632cc40688191122448c234806907a612a4828853b082e15c42fb801930731384b2e45718196038c2b88509303f049c6d655f3892612dc6e18e8922460f34af9580f805e105cb89980f1b855f8e0d481ab2fc5603e245980e8443179415a823904421eb440f9840b01f36fc98083cd2be62242c04c43d23cd5f9631f87c91b95039e15a850f0bda039aba9c5ff264d5d3e24982b722155c1e6de95b5834e36b40d1980ea8d7038c09353178bda0ffa909c13b1b61478615c95b49e4308d4b70432980d212ac8f08dcd242636c46e08dbf083212dc0718cb3088e0ca42f085ed1b6a4cbc15d919b197a0124998822f005600bcc1792331e4236b2194c3cb091e0ffc09788091b7636b41948edd1b6a0c4c6d782b51b7a0174ba75213896e161c22251e19b8236fc20c84b7057e111c8f098091b61478665991e1025e36b40259163003200b407b85f52cb9478601d83cb091e032c32a91ed1b6e36f402f819d055e1dcc8aa812f1b5a60e48b18db501c237c2891c0cb096e) (ReplayFast.packedGroup 6 0xc6c0298dad002236d407e809b044a37042f68422812b08946e080111b6a17b40038dc9001a03f418d80531b5a026c0108025046a02540cd8db120ee5fd46e2400d863600446da82251b82014c6d6809b024608646e685ed001a36f415e82c31b7236dc11a90050f5a2024bef8dbe82470c6c0088db5044a37040298dad01c2024c0648db9057e0ae40918dcd1b6e1e042f687a884330c6c0298dad0136038416582c51b7a36dc0d390b481cf08648654011800e372416e82c11b6e017c04d82bb1b7203240298dad058e36f40d38779102600443bb83c50172038c0738db1073e069c2c0871906ed00460088daf044a370429d854f1f5e370a073c0531b5a001c6e482251b82039c28585871b8d039e16e82bb1b7203240298dad058e36f40d382c11b6e017c04d80e685bb0c6c16e82251b82014c6d680e1084a468c2f08403100a41d49e7983c8637001c6e482251b82014c6d6850b1b8e04bc41f42dd800e37240298dad004200946e29077305903f6010802501c602f406580bb094a3712003c0071b6a03f416380531b5a06a41128dc10a1e00446d780fb01f2026c0708cb305ba43dc02f80611b6e370c32b83250d750b7601582dc81fb001c6da802b01fa03246dc82bb05bb0b742f0822e81fb36f407e82251b8203840298dad0352143c0088daf01f2026c87b82271b9a0cbc370871b130903f61128dc101c2014c6d691dd0f0620243be80071b6a06a4287809b01fa43dcc11984281fb00446d780fb196603246dc82bb2e7e178416e400781fa36e41128dc1063637342f6845700a636b40d4850f0136038416e800721ed115e1128dc100a636b407082b91b6e1dfc8ee4423801a36f46dd83a922810c6e07e8db900a636b40d482251b82143c04d80e1057e0c6c11390f6865317b411a809481fb03240298dad035208946e0850f013608d404a85ed1b9a03f4113c05f00c236dc32a8dc281fb014c6d6809b035208948bf8dc081cf038487b4095a4d25c3c2024011804a00446dc80950042038c06482270176014c1128dc11b5a039c247829481cf017407e8db500a636b40d080111b72032407385e1013608d43a64011802237340298dad0042009407182bf06361cac113c0111b9a014c6d681a100ba08946e0809b091612b425984a70ef2370c6e48dc510120f44287980107f9039e6dc8095044a37040298dad0042009407186091b72039c6de80c9002237340298dad034201741128dc10136038487b850f029747b46e440e7812a03240088dcd01fa36d40298dad034201741128dc10136008401280e301ce45543bb888910be203c1e2850f0a1636dc6e48dc70ae602ec32a8dc307a2115c29d87b30e32161c1bb839f1b61039e1128dc100a636b4010802501c6182204ac0c90022373407e8db500a636b40d082251b82026c07080e301720b2c1628dbd1b6e0cfc04a885f0296126c29d8dc90d121602008c0e71b72032400840e7844e08946e080fd1b6a17b40298dad057236dc0f0983301ce142c0088dc91b8e032c2c18dc4802308946e0849d00a636b40d0809b00ba1de4404877721ba03f46da85ed00221d32113c2251b82127407e8db50bda014c6d681a100ba026c16e87770ef21d3486e88090023089c008805507fd0b761128dc100a636b40708021004a038c05e80cb0176371425284a11b92221c6e140fd805603f416e80c91db236e216ec2dd06520b0416382bb1b6e36f442f8db8865303f48d142dd844a37040298dad00420094071849d091e37346e282c92d6260b207ed7fb00a604fcb4d80fd019603246e28db9057648ac17e832f076a031c6d840fd8bc236f407e8dcb0bf217fc1128dc11b9a1274029813f2d3636b40d0805d0136038401680190042009401580e319661ddc3bc90f7078a2024287850b1b92371c21182dd1b7246e46e282fd2cba0cbc81286f3231a14e41948dc285bb014c6d685e11b7a03f46e585ff1b9a08946e0849d0342026c02e8777078a108c420802b10be36dc42d833b04be098433f82251b8212740298dad0342017404d836b05b9216e1128dc100a636b402e81a101c2026c87b850b1b8e143c42d8dc890bf08946e080531b5a01740d080e1013643dc2858dc70a1e372419f885ba30220fe2c38db08847068416094151b6e3714c1a917a81fb36f409f82251b82014c6d68021004a038c30e80fd0592108c304c48b091e0a5405d442380a6089409f861d01fa0b2418d86090bc236b40d0805d1b82026c070802d0032008401280e319661ddc3bc91bd078a202483a91dd1b9212cc05d829508460ffc1e88dc3308a1c64c1c858081fb5a6c45686150d6a03f23c8c4a31b8918ce07c80fb0c1508960298dad013600b4112848b095e12a42518dc91b8637140d4806101961de440f8633082610649f48dbe8c6708942578dc900a636b424581a90946371406580e1013612a46e1806121ee14246e38779103e102c6dd86331b961bcc29c878b89ba140a319c435097908960168225081d000e001805686e308d479080038006087a112c41900a636b401680e319661e446de878b012602640cd81a106e236c46d78db901f203ec3198db5046a105c11292351b8a4bec6e6843d234e372a112c09b005a105c2f0822524461eb2319c2c70c651e2e3c88dbd0832014c6d6809b005a008420b85e125fe))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc1048dc5001e48648d884ad1b8646344048763044a00e46d9828f0445003e2458dc1013a08246e280cb084a1d2492c80b9196637347088db50432370c2558dc9001e36dc9f182ed04470edc6dd42198916370404e82091b8a109406592590e9237347088db500a6372c226824b09690826029809d091602e405980ad1b96038c00691b9094237341748dc91b866064130922b043236d41048db323c2219c6db4209a7ee1e7c104421987a248ac1118405100a45bc1138dad025e0862113d7e3044e0c8c15b8dbc84130f4413093f703ba5b5c3d28209083244442df86471daa539413f8db6844b1094c024131910e36f204ec1311b6a17840298dcb013a46c46e685ed1b820894964829b1b8a447492782e68537014c6e5809d236237340988db50bda37042f0822504f74b246e18dbf096e126401d842d1d124fb42df8640844b10640298dcb013a46c46e6843d1b7e1784b8995f31b8902760988db50bc2014c6e5809d24320ba46e680b90bda37046df82250c82104496483c91b8609ec6e2911d0ce2121a13dc499019610b4b27422580a6372c21f82219b8e04ec10c409d826236d42f080531b96038c17082251b8a02741108dc1009e09ec6db805f055a0a6c6e484af11ee02ea14dcdbf087e371c20c91230ae109ee027800501c609ec8cf8049080e603c8394221813a106402981311b6a0b841128dc5019609846e5800501c617b424787751b9a37241108db70caa09ec6e18db3046600e402b875b0ffe0f14b7442219b92032c02f82ad03c2602c6de81ab223d027602981311b6a0b841128dc504c217846e586450c8216fc04e8dc10bda10943ba8dcd044236cc13d980b29c2414c25691f2844308cc0ee8039300a08243d08760813b014c2f081311b6a08946e280e325920884257809d0962373204ecdc91b86123403080cb073a0ad4c058dbd0e3606ac04e4221809e088405d42258bc2372c071800d1b9a17b46e084a310fa10f4110c029082104c62f080531b960aec99793310262371491582e906c20a7c33986412fca110485741318bc2014c6e593311b6e038c0988dcd05764ee41108dc1001e1dd46e441318576486417683610cde41f2029c16d00a6178444581311b6a1df49978a471b6600e41108dc10bc610a46e68057095a12cc3ad8dc31b921ffcb7482239b76143cc0b422185761de43c8413180a605b407185e50bce37346e082bf0535014e029804d1b6a08e44698dbb00a604c4058915a82631874b60405380a608e46da80fd9b760aec30490591b61014e1118dcd01c6014c0988db480a708841118dcd02da038c8cd848b081a370476c8dc509421294baf8dc31b920f44029880522de018421482bb2fc6200c06380fd1b620c8c11291409db310a46df8813007620243b19804881b122c002840d1db200cc11590729db30aec0b680e310fa371421a80cb12335e6cc02422182da038c1108db50efa0aec9978db3148e24646e0887d0ef23712523d7fd01f907be0f7822e923310a401c848b24b6015c6e1875b09561ffc6e498492ffd08861118dcd01c604c6110919f1b6e04c480290e90eb660dcc0c805684430ad40b680e30172122c09888ad1b8221f425784a91b8a37246e184352fd608840d281ab03c236bc6de8db7069e4c240ee8db2915b10a4866422382da038c15f82230175222e11c823f1b6a4cbc6d9422381c605b40038dc5095a370c2588dc1231a201c86e848b01960afc11188899b6a5ff46d68dbb20b260b2443c3ad1b6121866dc8db310bf0ae48fb485b8556442a420c2e904c23b5241fd1631b91204e247841b23691eb62f0867a8f0737046da82a70196122cbfa8dcd095a12cc6e18dc900c2600489180038eee203486e875b00051e066e684b31b92032c24581e303d636cc6db82a52fc621823bfcdb9019208bc0f181eb1b6636dc11e91148ef34cbc6d980390ef212a46e181ed1b9610d411f91891b7d07b6c0781ec8ef31de407193b88efb038c8cd877981b21cae6d886099b760c5c5234603854e0dc63af87a706e115ce25b8235054e03242f097eb21c2370c40697550926372c2fe8dcc8847371c15580c9084e10746da8235290d100e2d785dc85bb00e415580c9290e015c6da875b009a1ec416e431b9b6e0674c1142dd81c60aac97394871b6e5bac6da400d85ba36e46e58dbb0636100c6da8235054e032421185e10bfa37040068457afe24332006c005001a3724c1698128847372c6dd831b1b6248f409d8dc688070c5c99243c58a1e607a1bbc2c90bfe4ee218dc5911b8e00140718519024e4bfa16ecdcb094e32cc06e82bf05ba13346dd80dd24560edc33a82e885bb11046e38dbb1de6484a113c323245608966de839d22e10866c038db0826303f4091c00528d503f60638db1019637142c892fe813719bc1504095a18e36ba029c42925c900460cf9322801b126c6e0843d22e5001e06e9104800b014c6d682251b82001424d848f1b9204c46e2400580a636b4010802501c6001c6e4800d012a373425980bb052a00140918db0800b08946e080111b6a60040128021012a37340038dc9262a36e410c92250bc2014c6d6809b0636003407e8227000a069c8f68dbc843302546e680111b6a001c6e48021004a048c6d893150c05048e0298a46812b014c6d6982d001a001c6e480951b72) (ReplayFast.packedGroup 6 0x128c04c800f00a636d415382350192038c20c843d0c0621646e587c710ba17948d382df0cfa0dbc6de409d80063704b89805301c6000c6e0804f21f6003c1678dcd013a0b34073843d0dc6606a073c0032ff102760018dc107a6128c04c800f00a636d411a80e3234e60246e5409982464bfc0918dad0132372424897111b890266c238dcd024636b404c80031b82003c0648dbf013a371421d982d046e4c3a04ec03b0132000c6e0800f00a636d411a848d085a60146e1875b0ae65c4a001c00501c6000c04c809c8007000c6e2800f0192014c6da82a7046a039c22b409d824e0272073c5ed0bce00346e6409d8006371400780531b6a0a9c11a80c91b5a02742f080e71b9a0034456849b2fdd039e00780531b6a36b40018dc5054e08d40649487093a0ca4213850f1b8e160c6e4409d801e014c6da82a7046a032404e8dcd0bda12744cb874c813b000c6e2800f00a636d41538235001a179c8338dc30caa36dc80290e90eb6039a001c3f5001e014c6da82a7046a032407197f50f0610942478dcd219a178404e8db700ce0b1405d804b1b5a052c44d80028297069c0a58dbc813b014c6da800f046a0a9c24780c9084a43342f097f51b9a0fd43c18005013a36f41658219029636b491480651b5e069441f414b8352052a10cc0531b6a078402f848f001e0a9c11a80c921d902760298db503c2017c247800f054e08d406495b521d9014e00780c900a60a8c16482c11b9a36dc04e8dc50926089c6e08425041236cc99487ad001e014c1648dcd013a37141138dc1205e372c10c8dbb209a1072113c219013a371402982c91b9a089c302827a844f0864007809d1b8a372c1208435151908660078dbb0192014c15182c91b9a0b046db82c71b7a106404e8dc50926017c18b8dad034e415204ec05305923734007809d043209046e58dbb087a11042118dc084330a8c1608db7058e36f410c82270f8622346dd8db10b221072113c05f01922034c1281ab044336c42c58dc884330b246e682c71b7a127424f8dc11b9210f46e58dbf24aa1d843e5888d0b1636c2104c0390476015c3b081ed8f9660c2098c75f01cd0276007809d1b9609046df84311519039e92a8dbe813b02748d48dc0813b014c1648dcd001e18246d88dbb0b22108a029c04d001e032407180531b8a43ec6e1806101ce370404e849507a2090411d800d1b6636ec6e6932706220c5c15585e11b7a36b40d3910b220e5fc41ff40e780a6371402680e3094602ec014816d1b96181421e9230813b014c6e2804d001e038c04e8dc9094a02ec0b6800d1b9a039c20c82dd1b6622bc99340e7b04e232204ec0531b8a02742138dc70b221caa04ec49500c2014c6e2804d001e032404e800d1b9a0aacbf188030ee6178401c93271b65027600780e302da02ec2538dcd0bc60aac891906680a7013400782cf01c6014c6e5816d01761dfc6e58435001e090404e8dc108162a3204ec00f205e1a0c6e64053801e014c6e0848f013a17842ff8dcd0556039c098823b1b664ca433d4131b0320892073c75b0ffe21da04ec0531b82003c16780e3264e36cc01c823b044a1d843e5980d045e1e049dc40538c0a07b2007cdb900a6372c00781311b8a02746da82bb0c0a1de204ec1311b8a36e4007804f01c6086404e8493091a37346e182bf00d202ea04ec221041236dc156805f026237140658db9013a039a110cdbb1b72482cb834219841236dc0f082ad1b7604c46e280cb1b72003c05c848b095e12c46e48dcd043260440d48dac8433017c3bb87b510810826104823310c108260988dc5019636e4007804f013a038c6dd8219233e082424584af095212c46d98dc91b8637340ee806127ee0ad486e822722f108666dd81311b8a032c6dc800f009e02740298dcb01c636dc02f82ad200a1e9c86e8221043202ec24584af0eee3724113d81127b236b210cc06904322352110cdb700be032c15f82bd1b9a36f4b83974e843317dc2fe86608413217c6dc41319b72038c0298dcb001e128c1048db50262013c8cf8db703c200346e6809d05ce098486587a522223b52104c2bb0c0a4ee2098c0531b96003c251800d1b9a038c027919f1b6e4474234809d041211e46e18dbf09320f34229824b1021003e04e80531b9637040078131001a373410c8221099a5f84234849d041211e46e18dbf0842114c8d083fe844311041104223a066133210cc2271b8236fc2108dc100a604c46df83cb001a373424e809d07fe086488383bb04460bb46de8db10572031c18d4223826232cc11982e7051636ca10cc49d21fe5b5c0f08db323c236da098c00f1b8202740718dc50432370c14d8db700ce467c8cd8db504fe012c6d681311fb60acc11141318336069c098429b9b8202746e282191b86463440390dd0536432c6da429b848a086400780531b96038c65e83770cc1089e89c8db4843337046e2848f0196003c0718069233636d410c827f1b6e0bb48d882bd1b9a36f4b83822684ff038ca04919e8433003c0718069233636d46e0809d04323734c25848f019636ec1d48dbd2e0e608c125c7a72195086624780cb056a08641198db31b760ed41d48db11b7a067442f8db7044f608c3d38f608447602c6de421981965fca007c0b9001e0ba405c8219051e36cc1198888843302e417682099966088a007c09d1b82)) (q (ReplayFast.packedGroup 6 0xd1436487110a9a217416581bf0e62217c1cd8363032a03b425987b30a9e480c08b92f7003652649714723abf6308c1f38c46868b153442e82cb037e1cc442f839b06c6065407680ff027e01941b484b30cee159c1bd8cc91d4e153c3a291ed0e2e1b8c331866d24961aec178831f063a0c2c17d83c701ba5af4335859f0a3221dc30e85fd10ce1c8c1a28b2b18c632a45ca8c8117c62af40ff83eb10b50d1642b8b2917260d1455d4723842203fcb0c88790e4629ac52b8ab30f4a1f0a391c72315f22b2c5909549161d1c8e1a28b5316c62e241f381ff1fba37e21a2c1fd060e1f3481591190e460d1436a8bca90f330f45958c6319522e541f394748f8708143e148778a3208449ca88790a6221dc8248abb2c5a2aca43cd4a50422412455d8a9715422af436685610e4121de8248abb1e922af2433c10f2b6115368f6839b06c6065480d839b0e8a0b2c0df873110be0d8c05096cd0cde4e0c16581bf0e62217c43384b30b021534185934890cf47b4027804d0e620b2c25986e31c690e6e16581bf0e62217c259839b02ae1602430c48908cd217e0c8973b287d217639881bf059612cc83192f500ca5cec906485b85e651ca11bc5af049619c420193a1008a0a0c11b468b8dbe15ec345873290b3187c36790d4877f1cfc1e083bf262a1cd2420d0bb11261f6c41b960b06891eb60ae81630372154a3d2c7a50f5a2a5241fc06b1b9e3ab41358ec0900b01ac1328f5e90070f5c20747c7814a485a3e1cf1f025e3ac23dacb4f16920fac5a547ada65a1e941f28a8a8f4b2a1c996408f81a6023a3d0c74527691e7e82884450f2312842334785892e4be23c1c225091e509a3c0c1910086063a3bfc047008a064a34cc8450d32172a3bec35d04ae0c04b2694f88ef319bca72477581da057a3b9c0432a1d18ae07681ad02bd18a606986258086022a310c6210c522aca04ec09d0ee618ac3128ca48ee758bc65345798af259ea3a6c66d288d1d2635390328e5700bc12f82c51e5d15c6101857106111ca62de824a8cfb19f411d82331e4d19f678e82351e3519ee01580190425184e337825706ba0a7a304c8490f9e4eb42e6460384060bcc86a45f9aa364b741bd80f326620cd22fbc3eb1da1179e34c903c868709141a145e3838e4f2a2b9c365031d15c69b485ce896b1bb409e878510f1126634a8c8889173f647de833f1e1d11e633a82970caa121222bd559241e0d4222ac5631409108e016801d0221107620e81070212277a20eca23020a2dba208c069009a0b24a8e440d80d212ac98940e781ce38246fe82631c09101e5208105172510162628488878b314c3328c9c877706e486343b785f24bba1bbd3a5026604e4710436f8d621ae41974329acda196a18dc74506c64a9a16fc6dd05bb3b7419742db8cea1332166cecb1d3d0a6e334806d0aca546214ac4d725490a2e335921c850b0334820427f8a3a09ee26883eb0ac213ca126c66f04ae197a125c45f244108de04480d72111089e06b80888443020c243421f86be430210cc6752cc5052e24881ab10190516165931882630454a0b4123819a216a07ec3630785039e0738fb704d23dd2073c26b04ca3d92071c1b72d1d02767df924d1875026634784ad0cbd003e031835f001d025606a827d2619014e23d808e801f020cb46400988b2001633692528007048c6d6982d000603646dc8005055236f41539828800b048c6d68003305e001400784b700060284c1080de800b00246da97fb0009002602980091b6607749168053024636b4001812f1b62026497d400980a6048c6d68003025e36c497d80090eb60262004c005024636b46dd812f1b620eac0298003017a32cc8748009101a06840d4821f234a36bc6e481db1b6e4b8c4a8834f050a1ca4b3840098012087a029c1231b5a000c11a8094800b36f40028db51b7e048c6d6800300a60256c178db880a7025402e8daf00c2370c02f8db7024636b40018295085a02743ff80530ec6207cc0140538006029400692550476372c9988db327ce014a04ec42d0006029c659875b103249546e593311b7617e4371830d0d76580c2a8846922cd02560918dad034e000c05e80a5101a442c3ad9107001e03f46dc8dbf001a495411d8dcb1b664f9c99380539b821784409400f824636b414a8002800b048c6d68dbd034e000c05e812f1b624bec06c8db9046a36fc01d800d085a1dcc3ad800921d2087a001c0031b82025400284af22463722002c0031b82003c0298db5046a02540918dad034e36f4071804f25ea36dc15380c9000a1d6c3b090e90f96401416d90d90bc209846d990c9082d00160028dc5001e014c6da8235013300346df4095800a371404c80031b82003c0298db5054e08d40648dbf007610b43b990e100c2184a006c03b085a6012002c09900063704027800f00a636d415380c901c6128c002800d02da02ec1628db700be0254098910a812b00140018dc1009e128c071800d02da02ec1659706800b039c0018dc1044202746e180031b82128c071804f01ce08640a592f51b6e014c6da81e10132003c1538235000a40143d29111101e093419d84cd08d2115429d81450129086604e8dc300c208640018dc101ce08862f0974c8433026400780531b6a0a9c11a80c90e99052e6de81ab033a0882073c09d1b8601846e680031b82) (q (ReplayFast.packedGroup 6 0xdc472e80cb0922106425c881d10321d7c0cb8453001a399a229c0d90196013c11c8e731e7a39d415a926706ee203473581af00be12a48cf8e5a832f065c0d481a51c426054718437181961064153845306e22072229c491019f106425d40259cda124420c8e69004a397411a8e6700764ae2012c0cb0922106425c881d10362064883880f019e143c710915f004a03cc718805d034a203415182b5237e39d4256943d1cd5033e20c91ff1ccd00467388e6d0922106471c80cf0972207440d875f101e1d9c00882ad056a396c73a8e651cd2195473583d108a5399615a8e75056639941538e5d055a396c20c804f096242cc718834f1d124c2406a8e4b000608cc7de50b3855a396c03382b31cca0a9c72e82a31c7242cc91480d5246e000a859ce39025e3882008ce6d1ce2124420c8e39019e12e440c881d220e067c008880d1cd6002c8598e75262e39a4903937b1ce5481e21f813b1cdd42ce02f86551cb5004624680cf002242ca79ecf3d242e397279ec5fd0962414c90c8403243610fc79e92c9005e0074903820ea43717f42589053243216fc733905b0c8a106421e8e6d00765c4cbea8e6aa433190431f843f20b5485e90b82351ca53d6e0db834d1eb5485e1648241047639ccba98e4aa353168c10191a8921f243c37352138702483e1ad8350a41b458c19a520baa7a29bc567c1ff04062b3a500c5650ac22802503cc130aca281a390c5650e411dbe249876e9bef37dc001518bacde462a8fbc5750aad478639a93150e6d477e39f838101f9477612b96e498731acc35b86169607199c3328b02951f2d545d58c39151e080ca1b86232aed475e0fb9128a3ab0d9452051bd8dc215dc85e51b788be00128dac4dd022146a631185cea34f13fc35a9586a34b04fc8c051a384aa16f40fa51a18dea146488f4b378dfe1c0459b50fd8212447a85cd0b90fd91e8e03990fd0f45467635e942ca3370e948a887ef0d2e502a8c9c68124a50d0e3ed834290830dac42046278d9e189c374518d86d644da11ec23d228d0d0e387868127c20d0cbc0518986ca28228c0d6d5074545fe2568466a2f3018c14b50c58e1e128c8625137874644dc8975173845e4cc415d8296a2e32ed43328bd893e727cc184516f8932400a8adc59b035e448a87fc143021643fa89cc68524a544ce0a195fd0fd921060a1855f108127ce59f89f302162f120b9c55f02e61e5c3c9909121324c12891d74903b2166a7aac7ed038e3d5288fd4051e85306e2b1810b2af2306a88ed785020e04145b85115a9d62e4a882d02b2639390e721812b1d51221e35b8886a207158c085933c9dd3071c4524e919dd204bc7484cbd997a4a5a87fd6ad183543de5e089ef02162cea157c2b3055e3e32876c1f727f5438e0b4967ea1c32d1c5ca90dd86d6525286cc5af0e2a1762866ca3d171231d4a8b8ca6a16b1adc3598617063a1cd2856c4d70ad6144283ec6d11851291e2da8a469b7319946dc4db181b636c22fcc2fd0bf1395e2ad8e56a0eb0d8cad350678c5a5aa282ac4932c05413625492f2a07b0d8ca4c50378ce21222817c5632501407e11a9320a02311ac4c64fdd8e8a5e427edc48f30993efe06e921a9f2f16d47cb4fbd806a5d42283c50727f1324e38c8c92803f00a400f4fb78e825232345c73d0d1518a60c286288c5705ec3154faf80b65c7a0b2c1b502c93e469b886469eeb1b0493f4ed788363b5a7b2c35f2d193d8e17e96749ec31b0c9374f5f8d7a49e27a4c6db291d3a063678e809e4f199ca324f1f8cce52a278dc0c924b9007e00b801e985722b4615457f8afe54ea779c2fb2ae53b663a293be9dab01e4a454ed18cb2197c25894709d831af43618b849d63011c8564eada59e045224bc49708d61144b0d88908eef069c3bb4e9f869e028c0528ea71ec603b4bed4e89836e4bd271ac6b123bd3846881901f20213826a148fe69b5f14cc3a085968b6f043c08685b68e8f19c426284808c3f168c30f851d1b5d16a62d185a90e8d38162df863e877f1cfc1df4df9887e3cf26e8c61f0cce49d26d7cdaf1f21373e31c93969b9b4cc41a847f1a6061fc48a44dcb845607d2390c6bf0e41372636a836b228e503c8544dc78a6614026e2c533024e03ac07b85009b874e443734dc18abe050caf04dbf8cea5de26dec4d326be55142a14dbb8b5a561a6dcc561257936de35e942e9b6b19d4945411f8242047c8724db38d8e50826d8c4a7028936bea6085ca8eaf158c08387571dd536b60e39029197b44dcb3f4cb3872e4f82644d749099a165a0f4c1e90baa497a60fc8491046173438393589837042c2b1817289e313c47674b2baa0e21ccb618870911717349b4888a88b7116c2434a8b80da159481b8278950f07f40ff8b88948f1a0492986610cde11da47bc6e1065a5ddc19848d586be055caeb48d38d7e1b0460f48c98cbe1964457c2c50d1d22b629685250a56306a44dc05f223d20fe41f8dcf1ba1223612e81f491170bcc1834889aa6e4b52443c32f06620b1c0f7487d9e5204bc75c46fb8a661bea43cc6c125310efe1df873690ef1af4899486787020efcad544038cd6100a42fc2030f850d0e1b483428ffb00fc1f787fd00e11f0e36188690e1221343eb87c290bb199c10288490f9e1f0ebcb85cc8f4b168434993770cb5153612586b52b010e6e4879296868b) (ReplayFast.packedGroup 6 0x22ce37e88b31879450e8a1834f2b01450e336845f049619742da91eca27b4a8cbb286b5221f117c12597370aad425e61296131869410e006921b2dfa00c280dc5770d6a1abc2a9865111f93e4ea41951f0c9e5202719c9750d7523ae36c8533129d22ce47588b31c3715dc39e950492eb00348e6494f801a15dc9b18f3d11f9245e32a88fc92235e2461248fd8aee4bb2479c3930d121cd2476c58728cd23ae37f8c2e8e731ce4ad548d78d024eca45ec5770e7a166a459c70117512286b498194913b190440b467d8dfe410a123c1ad02f60762118c18501e3044408a80f109fd077e1a78160807b00f413481df00de44f4123413781b24fba027d673024d00562da866f0cc211dca79400d802a003419b88fd002a14cc29b804e81670f2c1f740b181fe400a057c4d110f1005600a88d6814319946de404d8e8a0d8c887404b82123d02011c5671fb9005600a95bc804319bc32d4015801a23b402580b101420ba43a28021002a245c45e810903aa03f44ba8387015d005601080ff116603fc0268023002a083c05880a105d23d3c30e800d0e8a0d8c0ea80fd031e19f4488823106d20dec09f81370a6223cc84b96d28043008c00a820f01620284174800d0e8a008444e81d501fa0e1c057811711422442057c00d016602bc2988fdd259e1602450c04d001a075433e83630e8a028400a8f8b129e063c7c9808d11d619c4b66489d804600541078021113a044445081fd129d012e0068e1b0e8a01340258e330cde41e435686a720360cd41d583a90cfa3e4e026804b1c3e04bc11a8cf48463013433e804b1d8a5b8c7148231283938ce0068361002a008c92b94229c3700343a28e1b1c663d5e1b08e518cde1c5a719c0b10142013400a802305d2083ca014e1b809a012c35686a7066123b64768e51001a3d5c00a802102ce044402591431f26253c70d83b5025e38ca8a1c10512213e4e00a800d0042059c08880a1009a3e4c045867520f208cc66c4f938cde00341b0804d009641e415086ad0d4e453a75fc6c71d7d39467288f5791da008c00a9257001a085475fc67320f139460b3927f009a00340258021002a0cac1d68111282d388637f887691db02c405082e902ce008400a8023041e0444476894f1167264c45948ed922207f4476494f809a391411a8e48929339441198e48928b51b47ab823b1f25241e36491d291fb003400a804b06ee00844a782cc818314dc857404f928a03044a4804f0096008400a811711fa50ac1bb81090b0e241a4a7c1d502210036006894f2286497c71088d7046a50249444e219c42235c058804d1d7e3d648a0823b1f29388646b80b11c42497c8a09289046a08eca0d525f804656f400a8215129e4a540064e21ab7a253c00680232532497c7105299a812235c026813b0cf9497e92f92958c760ce2944c8d7009a4a240998f7104663e52944c04d00963ade75782331d6d253e00680c1129e013c19c8537089140361af900ca50f0da4b6d527d8a76119a765c4d109ed3a5e030805d1d2d38d633997789c43012c70c4dbd8dfe5aea4ccc365010e19d4150498386ca19cca6849798e7a579a4b5c6650b465b2249ec55b1b7924de28e9288801b56f449b893d009e012c010801512d6139408b8377282e16442c3800d122e260c08489079c4239a42878e70801b012c00a802109ca045c1bb94170b0e14640268907021252cc72985610019241e02580150042139408b941703860134483496b927a01340258021002a26644bc8117282e070c93e896a92f326644bc95bd127a14c4025837701fe3b2c026804b1c6a241e483927d865640a41b492869c6b01340108e35060a0bc447b4e35809a012c3e787ef24f92666ade893712ea14c4026804b1c6925e649b8999127a25e402595bd0a62013471ace3509fd25e6026804b0042005408b897906ee505c36685190386428443d87f324fb49f419549378182253c025804d1c6a5b1caaf8937250314dc82d527f809a500a93cc5b524ef1a04a5e45a98e9a1ad495145a78b4e16a2937c525252d49a635c921b24cf09741ab501d85f24aaa433c35b070256fc4334f3f9e7e5b4480e525d9ece1bcc7b848638ce2218a92dc63b0a6a4abc37a44fb8e0e13ea843c6b10a6a421a3cec14324ed18c63ce962d186618c4559479d98761e7455d524f8a9e493a6f2c05b00c2379292cc6bb0a97152c2559166a49f0edc926c457218d492e5218a370ad628ba91ec143225948de28e8c8097fb0d741a84bf997f2302c2b58bfca46b0b4c5945231a04a140a8bdc3cb2213127488447e3834645ec19f87e30f120522916c73d0d19488e35d921b89c2137c0184633881218cc01852198cea101290bc5810e7a1cd250cca0d1432283c5088f74a40f300cb148c06897b124c25e51858c760a2a892c59f0366165a859c5af2272232279ec73d217a166c6d885969d1304642ee4e75a3f21112732c24d095a49ea72ec045042912ee25d8be89cb714949ba4e39880e2f846038b931dd232c2718cbd91806510c65444bb987630f45a994c317510ab637e870117c907860f082ad049112a65a98c3b175204ac9ba44538cde16f412a865a86e30d7412b9182804b1b0c2b1810b203100460339478801b00447388e6d001a00920cbc05d2249003624884190196065c21f8e731cce08e48c2800c832f)))) (q (q (ReplayFast.packedGroup 6 0x418a5a5c00d237102ee00680ba969300348184031801a00c257dc00d20491c8e611872317d1245e3da8db506951c8e48b827f0e761b1400a8c331412158c5a9810b0e4636d457c8c29040a282e9a994008e47245c00a827f18661c8c6148a0916a6042c39d9505022a071c28f8e7b0b0e38ea500c1c70749245e00a835f04fe5344488c3912b1a19343df48d385ba563a441c97524f5115612b958c8697199460b427f802a30cc48b827f08aa0d743da8883069630a2441c5631ed2282c4e894e72f251ed63338af886970d74459834b14162d5457d820500491156336873d0e2e1aac2278455185230ec5a9929f1411113e2bb92a286971b4428e88b329fe445493a427f922e113c619873d002a0d2c3da8519185209fc1ae8b4884ff1cf41a5857711ae245c227827e8697245c2278c33002a234c4598c2909a22d2c1ae8a010696220c84b8b551052244427c434b89a21474227834b182d245e006873d002a0d7c48b96f10d5a1a9c7da83952b6655fc29c8b4d801a1cf4b194917802a0d7c5a6857724da055ca41891728fd2d36614801506be2d2e5a58c33002a09fc34096dd1692147461d4b4994021344459834b183256145a4434b91664cda13fcc3311a622cc04e863d0e46363c8e986630cde0d2c44190711052081413f4b4b8ab615846084a47a0d2186a500c6671eb9113e2b1856113fd09fe57d8af104fe2bd200ac01518450e2e0e381052865005600a844f148e28049b1838a95e7117c2ab4a01889e1b6400a8577217a0da4523873b0d8a2ea45f48c291402282448f8af916a659f45464a018ac62802544d2410aad291e5d48c23182e15846148a01a6aa2d4a44ec00d016e5cb49e2444f889e30ea3cec00d010e4b64a22952521f2064a227c0150aee4d2c00a857718460054227879c904f0e8412282cf2739113e227800d0e7a2fa44a986e111fa42f41b482cb073255fcb5181c32796235c04e47b58aee1ed23cec79d18451ed64a78c890d62424a3cecc3311a622cc60b8c3b25121584422882504fe30a21c5c00d0db215dc98d94e11db20e2cba5957f2b9247dca2992408e5b36e49ed467f86ca021ca928193089a564230fc5b52d4111562ad8454802b308c33f861f002a1cb4619475986c64b4a396cc2f17521cb457c855b16a60bcc0848205060e1f54414940118511cb6362872786c219d48e9467f9846187c36c873b0cfe18745d48c2f16a604248d0467f8c3e00545d4867f185e156c6198af916a6199c10288b30f8519fe617873b0d8a247c5f48b531412071c87f461f984630ec5d48c2f16a614ac87e444f8a3a30a21a0c675010e0a7a19ec6cf05e643542e48e8083e31a0461b4015982e308c6178c3307d64a2400a833d06821b6436297670b6a33240dc92ef0d7500560f886ab0d621ad435c833d0e76113c30f97670d02464c523801507ae12bc7a4461f982e308c619833d11a619fc617433d867a191cbb68f9720a2291a19ecc17013a4a2419e8c1d184a3084367855d0e4d113e35891670a96487a19ec561013a4a244698c3307d622ccbc58c3683e307c4828833d2b92119c1ed861f089e305a30fc6c50db21aec34094f3063a1efa227cc23185e4a2461983eb068330dc44e85191d86209c426945b0c462a3219ecc1703e2414419e86472ed90cf6617855d013a4a24459872d0aba4a2461d8c3718661c8c30f8c2883e307c419e8c1706821cec2278c2f25120d04469855d186619fc5798c21116621a44268a888cff157494483eb1166227428c92c11d8517de32090848bd71a1ca33444f8d8a19bc32f87170b420d9460b8c2f14024a244698c231166134c5d48c3716a630a41798758867b07c460b8341067a30ba1a0c5b50d02198219ec55d2512234c459809d0c7a30cc396855d0e3222cc26983eb1f861ed47889009089e0cf419f83411ffe1cc433090170b4216ec15890df2d02401c2f5867f2e5d0cf61f58bab174e187c5d241f1848a07c419e86c50e761b643df94e126561a24326856704be1c5c1b28c17185e280494488d314121e7445984d31b822ea219ec1f1169622cc2fb833d182230646068af118263054367855b1ba21474607433d83e230bc19e8b4b8dbe1a04ad79192867b157494488d31166027431e8c33067a1cb66128c210d9e21da19ec4d307d63ffc19e8f108cff553c33f433d91662ea461d8c37067a1b3c2d190de8bef305c2fb8c2f0cde464c122872c8bef305c617866f23264624944863d013a234c619855d0cde464c45985f7184a30843678727916621da2fbc55d0cde0fac6c787b50e2e1c9c32c85a120de17da0f8c24503e2305c617928916991e765d1879d16952d362b28ba90f3a2d4a396d2890aca234c1a5872d0f3a2e8a396d2890aca22cc269810b2956027461a8c310d9e1cb20f8c2c303e21c4433786e12e711ed680a90090a7e3c42396cc27186a147499d434b96aa2d2c5a887b5169e187c5a641f185860d2c12f81f303e21cc4340872d0d8a30b21a5c255252a1b1439d834aa52b4a5435486590e621a04616c09d0c7a367c6828da91b1e14fc616960f18394a5612a873d06954a263328c3286971c5c1a58a08a4ff095cab4824ca4bf195c1ab51cda79a140a1aac4d90d920d7c0ab934f239a193c1aa51ed8122011420151cd801a0d7c0ab963727ba11942c687812b81) (q (ReplayFast.packedGroup 6 0x5436c873b0c820be41c8950527c215f42ff8dc506690d2e00a819b067a245c39e834b168230cc5478c3b16a630a461781050a4a157c675434b8e7a15fc2bb9122867b2fa448b833d033600545f38953175228245a98c2f06ee071c08281430ace05ca19ec91706790d0e1799002867b066c00a86c911662f9c4a98ba9186630ec34a8a09185230bc26b8c110cc60d2c8e98b5318420bcc3da86e9067a21cc1a18c36984b3cf43994c218c3a027422ac68b08a930462af86bd1b8221dc2b3809d29921b7c79e4be78e7a136495f95130aee49125ccc55f0aca304248bc0150a66245a547c6630f6a0d748604917968230cc5478519002a1b24459873d18761a5448b956b0abe15946178c1709b2113a4ffc55d13fd05be9ba816f27952d060cd8a08951f005429985190c6230cc5d48c3b0dda21cc3e78b53286e2a3222ac6811e5e103cbb642ef814e02dc0ec419b83360bbc00a873f0d925bc40cd82ef08aa07548ef83812f86425a525c14f1b7111560cd82ef07025f0c1b180150d921cfc38b8455149607540ca810d021e13f44ba86e107025f0c39f95ab0e6a1aec340864b23ea3092525c1d5211a477a524d6e31e4604cc74d4957a48e0f024a5c9750cc10bbe0cd8363002a1b2439f87170cda0bba491c2bf078523fe75390c70afa42f2463c6e12d49228645081928e730e1c07e42ef8336005422a86e105dd1c8e863973a85df0d8c364873f0e2e0754391810d021e231c39c857d05de431c27e973b2586167a177c7390afa4d844ba83630e7e1c5c0ea86bb25de0e1c17748c78aee23f4325928c85df5cec177912a8e730754a2990bd25863a9cb9d4723a6c20d8c364873f0e2e5a9439c857b0e451ce6399889d0d0e1ce2391c57d0e45115600a819b0e7e0d8c36484550e2d12a62bd857d071228b222ad361070e4d2c895857b0afa36e20cdc19b002a115439d821f06be244222ac19b002a11546198c3b0f6a1b24459873d09521a54b7888c7185123ae22f934e88ab066c1af8454918f30bc60b85250aba55aa397c0ff068114f617c83912b1e3b7473c44a989b2589a0cdcbe903360054299905b11d630cc39d84a90af615f46e2895316a64ec42458a8d0a7a2e8c1018af904220b9cb7182d31e3914f61b28a2d2f9241649b744a98a66254c1bb448b872e48b21bbc6d91e7a519a1a0d2d92a4e26620fac365068107ce8e28298833718c400a873d03ea03fc0f9819b095215f408693e106ee0b24b1a4377802a12a40fa80ff03e6066c32385770afa043486381270af628b419c832b1fb211dc1bb848b17310dde5d18f39073e0b9c7e641f382da248c4ab894b1cb623fa0cdc631095215f42bd8577072e28b405d8ba30e6200540fa810d218e043c39e864703361ad427e859f183a035c8b3976103e6197a0cdc57d0af60e5c05d80bd174615dc51687310e5e431c00a81270d925ccc7818377063a0c2c61c8c191e723e9c7668ffd23ea0f240cd82b52dea44247f64377802a1b2471941f589520054619837703ea1ed429e816d118d14f631886470e7a0ddc9f08015095207d42bd8c33067208441738fd91efa3f3429e839f1e72161c5d185010592598229eca49168107d62be85770af61cf41b2853d2b72140c358873505920b140fa4377895215f42bd80150e5e0ce41cb86470c62292c0e9858723660dda525c6c91e72140c35a804f11c304bc76641f58d920d9428186b50d72136cb4a818f0326161c149808103ea3082463c95711fe5dc44704723ab72140c5d19695031d14f61b295b9145912a639e950309520d9429e818b0c8e18c419c821105ce3f347078f7d047609ac525453d89520d943238631067208447be853d118e238229ec73d0dc21ccc1cb86470c620ce47398f3d0a3214f45d181351e7114f61b4873d0d16129c04e859d03864052254c0150e7a1b2438b87230c8e18c429e86e112a61cf43998339021a049c7668f3d0a3212a229ec631002a1cf432383391ff61b2438b87230cc60da461988b32b721b841cb87330e723cf434584ad094e1464547928d1fe21674ae181c30a7a4f2c5f3501597d24f2c61d4739a02a2e8c8d780ba8e4702a405a80b7036e06c444e901508fe5d8213fc1b72b8d005600a8723070209fcbe18337202d09fe13f8c228bf31ce4370951b269617e42be815ea12f1cfc7ee90770b3e15ecb9e509383ae167a846c73f012a035490982e90d6623ca83bcfdd169a15f45a547398aee1ce2838c6d110ed00360069268a0df00349184011801a0042831c00d244518ce0068632a063003490d4867801a219a79ec00d1e793ac60068eb0a04b00348f05021801a462a768c00d1da1405e00694d28b6f00342db4db1801a36c21dfc00d077d1036006840ca02b00349e2400f801a003a804c00d21f5001e0068006828b00340a25007801a5eda7ffc00d2cb93f0e006928e9f6b0034b924f69801a56227b2c00d2e953d7600692049e230034a774e81801a5d5a6e8c00d2b9d36e600696bc986b0034b534c31801a43e2616c00d2629309e0068f64984b0034810437d801a0df2610c00d2cc93076006957e98330034b374a2d801a28b225fc00d097d305600695ba98270034ae04c0f801a4e9a606c00d233d2eae00692f4974f00348554ba5801a49925d1c00d25092d56006908c96a3003483b4b4f801a) (ReplayFast.packedGroup 6 0xf7e1ef85a50b952d762af8b5ca5db3f8c7f6841b1fed4b968348480a5bf0da49e54f5b8d723d6ca8952d39746063a79ec083009117060b6861d0b62170479e8030a52b07547c580ed2e75486e6068350a383156c90d4dc181da045a628c4d70ad63702622d2950aca314250cca11143215942af8c409527157c5494a21944231148e05115a22a27542b089d2a22b158c2b28b5894331c14508911514314b060858eeaa57f3dd45bd49b19362159454a52bd8aca28f295cc52516f549b69368c470aca288a91bc159246e155c35c8e06a46f05642ac4bcfa46e2f3a902d5531886157463651af977e15845d84f5f9ebe46bc50f4a21988a2882624cc5d0ac231e2513cc49144e158450d4c498ac6159462449f793ee158c2b089f49ebf158c2b08a1298af48142b18f5e947728ec2b28c56a40f481c14c411b82364afa957c67521814aa69538a170aba28d2953c5650abe314a7adc5771eb54a963d9859c9eb73d6c85e4fe7886a10a47f3529f88523fa294cd6cb11254a56518855d142531462af8c50a51f1b3438f52898d8e19c48e95285822a000a937cec3170549b62b18561142d0ede76e83b7066949a62b0855d161549961b28db296f31b443678b78a48f4a6c8fc8732a48b5b948f9868708cd43de87b8308a4831b84906934aa47b36e40eb836107852da63688b68a46301140238194a45b02d4027522383fa2c3a791cb3b172a3c8c5a3521f97e219a457650458e8a411290dc56118a53bd677a8b62a40b2a442b289ac9ebf15844d54b91aad64b345c8423d847a187414545c18032481430e85b10d8e05b42ec86b50d5e1702194d33106512e467af86970d9e1f5c1818b90a4271c045e25207aa2a0a72902c61d0bbd47de37083990afa1cda633c5250a56319a8f0c0ff1f1147161b594e8a383158450a4f899f1240328dcc02f003a084a8d7c5651885468600c808ca33f59dc557518b8f020234b9d518988ce00bc12f513383960f0208dc4d9023544ae35a8552a22b157450e5109a20e608a87ec6e3065a0cbc1168125236543ee36484d90d75182e3648afb1ffd102620484e30c1543e61cb80baa1570e341c780ba93d327a42b589eaa127136c27f4c258532397414e45c58ac21fda2e0ceb10a0516dea5c852516d113de2b187f6867b128c401423d8dca1f2411e8f410c5a1b940b6861d0dc618c4554833d0a4a13dc55085310b822af494b85b727a62ac22e0c7450d16122c9a5857d0a2b2d2484980ba89ef08f43168aa90dca4b5c29284f6867b08f43728631240e4b5c3168aa9205221cc3e788710a4a3d0437284f706722a84298833d14f614544d98c250b8a157c558451585f214c4554902910f61fcc438882d0a4a1b8c7a0816d0c3a4f4c1af8ab10a2a08b42db8abd0d1617022dbc871105a40acacf90ad0cee0fd4a0c86148a2b1b8c0b6861d2eea0cc428a85b71dba063a420c56b108142362b594429e831a54b1f45c1974642aa19ec6bd1e820cf42e0451583860e8c1b485152f0621bc28044f789a2042436888cd10e6208c27b85c729e13fc6b1895ec9f1354e4a0645c1a2521704b624ee5a69612cc75145c5820a3b942e294f09d5b0aa48204a8b89ae36b211ec6e5047a1f223abc669151508f63ab823d2ed232a26d6c55f226508f63ab8c8b047a1b943188525147a36b464e855f09ae15ac9378873106e150c09f81432a362f626d6ca3d17123094082970918e91d5e64586e3047a28f46019029038e21ec3f983a306d24ef411e8c8b0dca18c451e8c03195236b45ec82f90eae31d42928531184a32742af8c0315664a5c14a835d16420b9c1088a872c3d39e62af923c8a2b1b8c26786b50d723e2419a83f5023a1452718c5630ab628c2612c5311d5a4afa49bd12925be451a11ec6e5047a1f221cdc73d184908f60b6823d09161a2c5d18c8b0da21b8c3728631215642342988c9d18ea1bac5c4423d99161b4437186e50c3a32a4318823d171214948148ff110e231d441685311fba159c75e867727a6327485683f527c908f655986e519521b443718525205221c4815882d047a327426b856b292a38c4289836905f2047473c423d980640a443d87f30a4a32a411e835f201a055c1b494950ace513ca858c752bda070c49b423d980632a45ec8b89047a0e6a86fc6eb00962abcb028a78a1571cf45a6859b212f15f45a4508d8aee5a8c85e8399169140b62ba84630aa5405e17c835f2b1e0e4480acedd06693ff61158f889fe3012c3758bd92c0a327279ec10d20dd3c8e1b5902c9e0754a49fe4ed59daa3062753c38501753a6e1ae96be97330da43d24a05937a159457849ff973227fc5024e0fa3822a32142c2ab050933ae23286589873021c0c8404b8a56012a610c567027e3eaa608c74503aa03f25f3c2450f492d062b08db68047008ca374b2b8d061a1405d4a47948e494a445c6bf2685219e81387750a0520d608290b88f6b1b24822433d899e5c120f8c5a30d9e1af4595419b906a151a00ac33d0f6a1b640cd8953186628245a98015020a0cdc1c38ea3272a219c1df861d17520d8457c82051116168c0f847b5867a066c3da8a090abe30bc547c5772695245e07f95a48f6b30cc00a819b1876282448b8b52802b0cf43da83610029245e772834b8a4a30a200ac33d0e7e005433190c0867b245c1a58817067a))) (q (ReplayFast.packedGroup 6 0x53ce2538480a9e31134a7354ef8bfa41446944ceb80f602045958ceaa9cf19dc69454e59fba1104a2954d3a662577a4d4c56513513b0e2938ec28e5b14ac3964b0395a615944dd4a5596062952a65c6cd0dfa44bc43b887314aa55543328a4ca9930fac5894a5594aa19a454a5463a8c62b72a5ec07b299552ce1728447002948d691a8aba918702a4033809f015602b49dc88c29b871b446e154ab897e1222461c16d00c6230a3a7c09f01561d3aa54c06700c6027c05597be9187039c7a788c2a94b4c5c93054998d025b92a4ac0450111523ebd99480a2270e6487c43978b0630741cb90bc83c3444c0f0548d936a2a640368a58948f16d452349bd937e270c84189bca46b48d460351cb8726096c8e5548b88b202eaa43cdd302bd520e3bf95d6a9031a2434380baa8ff311c3348b0ea8c719a45da468da8c62aca1c4c73f07121a32a3cc24528e711348f9531989b2406c98c4fd38c6e3f4aa38c1ff276151b65a4859ea8d71994623496b87d625aaa32c6651769518e3328a96a8b7295c3348a96a8af3c9475ac12f1d69514637f870115ad511e22f92b2a4b350a45945193898a1e427e8c6df0cde16d446b925923253f3e7e78fd09fdb30742424fe39fda10847f1543f85ca00529edd3db0b2d50f632f86590d124c1aa19c6e1065e458c39b542f8a66416aa16c1b10e6d50ae32d865d0b76119a0b0c161036e06e439b54298cd23182a0ad2ab0302184a74ed2f30086184a70fce1f1c6e04ac74e422580720892723cdf71c8d4e0e9c183529e6f3cdca0a472b92ea1cac0184ceb9e9a019c4ba8ceb00614f6e3d993daa8134d6ca0454278d264ec2a12c5a30be14da625988c8a21f4da42b1855b14692c2e88785630abe2c2aa11d317090150860a18546a83b2f643338adca83709142a65301976a15845e0510f9382156c4e2444f8aee406c227910f2601506633691d295db2bb43338c02a82b31743348b24a8174b248fa928ca81325d487d54058ace19dc2d453f980864eca9fbc5612a954fbe2bc80baa7db16d497884770c2d4fa6b219644a7cf19b46fa53e589ba058a41fc12b107d4f762c193dca7c7021401853dd8b22070460e500fa01e2ca29edd12503b2167a839c5bd20e50bae93182eaa18b431420a51398b6a44e4983865ea7b3199c4e5507392ea41cc0338f4c9e6b4e1481885549e673cd479953cf98fe156c65053cd82ae137c2328558a77f4efc65353cb8b761cae39593aca78b0294053868ea0e725d43298649015641ca621cc430cca199c57e53bf8cca31829ded7af0531310e5868669188528de51b8c710abe28927e3c66d24423f1c32c53b3898a19b424446f98e821be279ac4211e694ec635f94f4a0e716ec7a690730d1d4eb622e9220895712ac32e48e191c23ce29d3c70117b9408e5818b210cd23162807c667194d390e33680989c5711748f944359c8604d40978e2a886710cc21b84349f9f10b42128fce886710d42178433201d37d624092c905c9375e6eb812f1be910d621a842d0862408a9d2c23305694e5ea2b8ff892975cb44a553918ad619f29c1cedd06554dee834930f1a51414e27f97cd15f53f867d181331d713a0e7418fe0a02741a4704494b899a129c80480ad1295402e7ce84251f41026604c865a9fa741a42fe8d289f93118432c4fc7858a097a7cacf4d20a602642dd90729e9b196c32e806912e93b8e7a6812f1dc510d6809843520153d667ac8233046a3dc27accf9504763d627d8c611261d3dee7bc84251ef53eb67e484211f8d3cfe7d684211f610b961728f3e9f03146421784271fa608ec7c05377894a166a91fc0dd247d3f7e7ef8435085a3f8a976cc97194215ac6584fe79fce4bb2704ce09285251429b8c67121813fa68fa930f28cd3f867f48fe0946f158c2ad8a369feb50947fa4fe988423fa2198d68306613f7e7fb84311fbd4da6637855f14454d96370894ea3834704b15535f821e4ada3f5c7eb0dd116663d98598a6a727042b28afca69f44948f1533d8a4a323a991cba30f012d76991856516b94cee99d85650aba271299dc9bf0abe2c025b5cb6b0aca15744f54b6b975e157c4f24a0f8da212642af855d141d27665b589d90ab627525b5c5630abe2daa718c6e111f931b67188c6d0abe287a99bca3d028632725abc01516ad438eb4590e30fd94cbe2629444a65b5c4c24046998dd221cc43a88490d311a7e34f84f8a6570ebcbd6820d20dd19fe07f867ea65331e428e8c8e94331c1c50c53258ac2318a991c9d30aba2762990c9df0abe2e0a98cc6df1eb61aea98bd71308894c5633894632eb54c4e376887b0fe645240fe81352af54c360fb80ff075d4c263228ff8a60b11043234fc3821e04347e15303875e561c087810d2f9a3f0a980c6b121794bfe3e38ba4913b02d444e52fb87f63fb297cc6c32d89244638a8910897b034425e50ad8daa42b22f3c6910bcd0f6625583d89eb71acc7ad50958e8a42520efc1b703bd49fe1ae927ea3ef1cf48fb4de580ba3792137c6c304dd0b7e19b82de8d331afc34c46038c5a180a3b7c2ab0edd401e03190069daf031476b4783884a1e0a90ec6712439179e38185e6900b0b3c4025233819a60921ecc3d92465072606681c8a5eb10d4bd352f38cde5ec215ac2b5290d489611a92249ba31c049b245898cde16222d2d5bf1ba1) (q (ReplayFast.packedGroup 6 0x424505435586aa513a77cc73d2d6522362de888c8f3b0d943ce4aa78cd62a9a6e5c5b91b950f6635a83d89d3f16ec9d64e9da10e496a74dc2fd21f918ce0328632813f027c91e419b8abe066a5bfc38724812bd6370901695a34d8483b4231808608c2557d38520852ab68a1913c954f02e485943bf9d3e077a104c0c904110ede06a900682c33eac9e392b68047008cbb480231d462a9c15f8ee5047a05841b183b70cde0efc7b481cb174a019c14f43bfaf9254721dbc023154e3a8c15f8387047a0584370836305d24ce48c380d5077e2ab439183870dc20d8c17c951b29a60eda556ca8f00452a9e0118ea30d02008c201823d02c20e1c39f90751d4603f40e586e50c7e230ca404a9d8e460a448224161804605841b0866f2a3a019c00b93bc94e704146d645f98cca2d8a1c0d79314ad0586011838702c2100c8de9023070217e4539979326762944a28907094e7008c0b08387237a17e420190232ed517e6201902316ba284c5398a650da217e2539c1ff159526c6565897983fe284a2fccb5d1c42299a0b0c403204617e40b08a7913621c0443b86d1154d05862fc840300462e24372873f070e1b848de868d02c218fc5ec8b21266e07f477c45f980460e061c085f90d1b1a044bc4023847a008a304caad10ed008e34680230c121cb4bb58abc949b5dac54d472d8cca318a346c023080632a2011c023140e100c304872d15ea1a3455786cd004629345688a9d009629ca54ed12f10e6080cac64a4d98e61aac337903d225e21d443986fd15a629341708b0715392936639866f225e21cc3ed836118220a641b48a4d048a47ac53a4af798b236dc2b08c7495eb1cb455786090046100c3378c73207a1aac57b82e1160e481457a4b07a6c240b49f74af798e619bc89788730fb60d84608829906d229341228af68e5b2abc3968022953b1af4bb58dbd15391cb69b08c730d5a1aa43964ad38ac22c1a346c66515a61a325b9c25725e63a7400c801d256e2d7c35b948725552d7e1268e6508cd2bde8f58a78955f008c503860908062bdc557841d2f752c1e332955c95ef100c7af8af58fee31d2569d06717692abe3468aae95a32eb48338a90955f5dac62b8db6952b0fac5b9472d8cde40f476f86131cca401c39646098c122e5252dcb7f10ed292e31f84468c13100c37292d70c111cb612b927f2f823a6c2568a4a8c13008c3048b63140e1b343964a4d8dca01346088369062251bcab4856729ca191a51dc66f04ae49ec6e98b2b0131281e3648c728e5b1cb45b7460988062e22011c403004618245038f37047a5e4cbb58a5a9427179ca138876940f18245ca49b9af262c1a304c0230806281c509823d2b0644bc43989b9204628ec526906704062b4c304837b25ba03fc60880951f1528ee1b1823d2b06295cac1912f10e62124bda9067040618242e980ff07ce4adc4c9850315ee2bd456886b9052926e6ac18a3b149a408c4dc4a3bab06199451d96f9134528ee33295831371284e0118a0716c629ac565823d225e21cc42488750d7a58445a98531259e545a503c23d225e21cc37e80230806281cac18a1314aa5612509c23d2b06408cabb4a07940e08f4ac4912f10e621249c34a07847a1b34561872d1589276e3328c432f76042c4df4023880632a42018a071642276c8118b890806284c11e912f10e61f3c43a874503aa28ec29896b7004642541b484a509962acc6089677230e3ed45ec4a3b83aa0d8c11e84030dca1af451d8a951b7a2abcb028a790fda03fc0c78edd0c8e10d251dc6471475284e11e912f10e61f3c5af94ca93b72c84371823d225e21cc3e786cd0dfa284c81188771362276c62295a105e23ad62da90fa9427284ca654a07847a100c5908a07080644bc43987cf0dca18fc5c48ab3147707541b181fd06123c9407f818f1dba3ad2503c403164246bc11e912f10e61f3c36686fd140e408c43b85311362276c62281fd28bd281e2018b21235e08f436686fd0dca190c81188771362276c51d8a07188a07f4a058f8507f6322a8d7c23d225e21cc3e784032996284c5afd0231b6e4814b0291af2cee2d7c2b08b6c942744bc43987cf0d9a1bf47af8877188619a45af8a1303fa52b2ac6c1090c11562652a86fd225e21cca6595852b0629aaac2ca4d148a293c2b0955ca9972a5454f856129953de62108f78a70f4e1c5b783eb16c555fe1f58b6eaaef5dac6db8ac50ac22b0aab9d7b5222926e6bb58db71372159456155699a5e08cc6a5555385960f0a9add35b09b23ffa934d26915fa156c580554f86be5632aa5c1fd1ecd552643791630b35405617c901506a554f62ba846325194dde9bb859eaa770ce47fc55358cd2314a58ccbb516c6438c50b49c393862b1c57f8b190aca54d258fc6ff163d3f0e35a8fc30a05221e35a8886aa73006408788a0a3434684391518b83aa0d8c8c55325a64a3202a94c505021e3c426e5c2fb1b95549e0738a56a52b59548b1832a8e47075494a8722aa3f08a404c551d8e8a0e1c7518ee523ee48f4a405519ae5a0572537cdb714dd53be39f87b4a4ef16bca779276aa2f4c2c5c18dbd16c549be9378b6eaa2b570c985cacb0cd22d8a83dc10b27564c2c3734b758ce61b1c83d49d796ea050c4eb550f96de3d0c5c15507883a000a1a5c52d069553fe0828ac2a9f306e405d54f59192) (ReplayFast.packedGroup 6 0x2d74838424996c65e4c4dc86e114262bfc3688b0083e3100c2748403142e3c9411e82490dd221cc3e781f084931a5463141f1ad7245c208fc23d225e21c4416887310921b3438c816f0162008c12481f106862dcc1db84f12f263d2c5b088e3040e07ec28c853113862bc4a7f83df038e178c9b9919b096a0db4064811f0ada0fe4a2644f1847a2b0c897887b0fe6071c8a48a60876f2d0cbc98ae4868708f4058816f076e07c611e802313a60d0cbc98b7303e109260b78403049213a65b99022849302c40b78249047a0ede897887b0fe621cc3ed87cf00462c645a18b9b05a30414a5f42498cce08f401181f116e60d0a0b7c0b1047a008c124911513ee5e4c7b4866f05ee0b4451383b70abe158c6208bad237a4d941b4851902dd0ede383823d13ca28345088e3126ca1a0428c8a1509e24dd217bc2f905ed0b46897887b0fe621cc3ed87cf05a2158c8718bac85a344bc438902b0d9a1c1435e89e5141a0bcca5f82d709d21d42124c0b1047a100c12482d105f20bdc8118343076e5e4c7af810b15f90ede3168a6086873ed44e942f78c264bcc95592731dbe0edc00c81b702be39942ba846322550b4611e82d10d260bdc1a18f5f02162eb438088770da230fa1a1cb5916621c047ba8b5a85ef27944e98a0d0e023d7c27795c285a308f450b8f25188e2ed4631869502160d0a124c0b1047a008c20186cd1b6e44bc333887b0fe6092417c82d105ee172c52a89db1585172e93990b71dbd172608583090b92540217bcbeb1686042cbdd8a7e85a3008c4fa89bf24e63b7c1b482cf0ea9092611e912f10f61fcc43987db0f9e36dc33380b1004607c458c8beb1686531c5cd41f1a25e21ec3f988730f9e27d44f289d3228e59fca619067225203343e240b1849207c405886e114264aa2142c0ff132502c60f884030cca08f434983e7002a092405886c92f8a0e4437082f923ee1cf485e85310af61a3447995ef16921112124c0b103e209242b2855d0ac2386c50e4249849208f433297932ed602c40f8839105f21a4c1f59273149d092688a8665047a55fc34941f181620be4332823d03e215942ae8249050a5e4c1688ecf05f22dcc4e289c90dc63ad2168c23d2f2615742b283e716e627149e98a04850b1594332823d13c62d7489784d910e621241428ecf0b9627742d086e321f50a161f3936d13a10926ab98c5683e302c411e840303e2092411e866516e63d7c07f92b72f2636dc58f8a80849319946db869307ce2d5c52d86ff27a62e1a0f8c23d139e08f43328db72ed61a4c1f58aa482c3041472d40b18cca0584bb580b103e215942ae8c570dc2284c4d741f18cca0584bb5823d0d263d7c1f580ff03e20a143808248850b08f47af80ff256e5dac48b86ff14ed0926ad295c283e308f47af8105135902c60b0823d0cca26a47a581fb2ed61d4c13082850aca15742b0824905a207c405882f7147228cca61836b048a221433b97808c1316d47ff42f78cca5dac16885650cde08f420192cf0a321bb44398871109240ac2e589b705af530c1b58be6816315941f382f305ae27fc50780b113250b5e26c92cf256e4db428c80ff2dbe280a168c565134d092651389e7116a1b34a61836b231a1d54152824928de22140669111093e067c8aa42858cca5dac11e8db71ebe03fc14292b717ae1822142c665047a1a4c1f58db7154905863a9866f04c226a411e828505a20b5c0b0957285af08f44d4875304c20a14168866f0cca100c35e869307d60f9c00a82d705ee1c0443b87092b861a5c36887e10a324b3c5bc977b048a275c1a442f7934608f443b86d116690b5e599870116d221da168c665139a273c4d8856516ba228c4f184d9225e0dac8c6887310f651bc44287db0fe6159c24f819f228e155416b82d1027e4554b4292b522220bdc12449b18e0236dc52d42858ea619bc4d4823d050a29c44d8816196ba47dc483857702c126c64d48753050a08f45388a5d0e02199435e88770e12570c34b87e10a324b3c5bc86812f0209141a489a50286299a4d1d3d3166d0a161308665047a27344d185651146278c897836b231a21eca3788850fe6127c0cf8285228d268e332823d14dd1d4e332823d0ea65dac4d186e1137626c45ae8a13a0363d6c87d49b18cca5dac4d849bb8cca55cc509869303fe0fac56249a38cca5dac52f89e3159e159450947538cca08f42018a6b2f263d2c4d189bb0d922a5438081f115c2159499d93190ea52b8633289179ebe245cae14a95847a5e4c332840316061a4c7af83e701fe264c00a49bb847a5e4c3328f690d260fac52749a3847a1994bc989bb0e022a042b289a295035e4c6db90cf10ed26ee4dd96f915c129c633291150d260fac5314a5f8cca5be44ef49cf8cca44546db8a950d2527364e696f9167d26a601189a90cca08f4bb589cf165e159438088770da22d124d4ca81004629c4380823d13521994ae1851914be581c7af4a81804627dc332823d0d260fac54049798cca0fac349462d8c5a2b0c7c289788d330914b2f46938d7a1a64349869126852c06bc9933b1c422c02803c3e710b53ed6bc989be9e4b17e45c44b61a59e3c9241aca3f267a20d45ee49dd96c215944ee4f858cce19945614f69a6a615842b189be9ebf4674348869d20053cde102806d1bf93c968978db710e64cec42e8b5c9417)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x308c3378c3d05ae281c5f448598cca383a3cecc33002a30f45a990cf15f208f489581f712422164a2c8ba905e203fc939838d0f3944ae0438015187a1b346198b530c262ea43018a8ca223208c3e797470b93158c2e4510586b643ba87ec1f7004543e643988d183ee2342877c2f929a64052868c3691525433e11e9582a19b0414a978a00a0734b8481c50b7847a36da72dce5b18053fb658e82d31561122e7f68a8c88231a2c8fb848b01750a1e29886c90e7a13fc262859f0a0a46649d986b90b2e44949fc9261030e0d9c0698293050e2bec1ec8411234542ce3f987d70fc2438a843c20d041600c283bc6dd06712a165428a7d06d62afa307c2c92e7e0c343074e0588361da43fd91070796204c1f885e11c09413e3868488961b2c34a9f8b6c93eb018c03484848d331a8434c87a493770d7c336845f13765d9491b86ab0d6a413c4fa4aa7a3e62a9c98350718e8a4a4a80cc6c3203140f681e961b08a1415e2fe930e86534cc4a8f8328a0871b842c0503d891a11ac4484f2d869a4bba75bc29329053aae75b8e23047608d47554e29836206cca704e1d82723cb40998e1c9c3338647145017961e0b4c5f9501387ae491a75bce230a163ada801c4450b2e12bcaf74fffa9c21efc2be94809f8b094414f428f851e0b9a7e0cfc508423f027f6d14915f1291e3408a469e1b02e48c74ea5a7ae119a310cea50c4218bc6524ea58c422ae215ec2bd0f7d387e70f82410869383671f812b1d491be636e86f89c1738342108e0a9e173c342128f0a9fd7127c24e8fea9f9f39a42108e669f6b47d498787329d93515409784211d913de67bc8f769f2b129ca334f85854a45f279ec10f1e793dd6253868e9ec74cd41844ac58d622b127afc4fd08893b0e7ce849b1f493ad611e88848def18d437b4e5b95660b4c59045b38b6637dc9b6425384a6372a09bc29f026e0a8272cd6832cda1efa710d3312d060d422d9c6730b66082c2ee4df78d6a522457d4df5a0363d6c8314caf8ac64b02649c4c50a6251748928ae10b01315e9728fce98831b743a086f697d71b845f54c3fa3ea5c4c20983d50aa5304eb89974d09012fae4a783972d452d5e36e8b5697cf4a6438f4bd78cd641125d6c1f708052e6e2d780989733117cbdc4b8789b21b24ab195928e9b16bc3a64b738b5e2dcc36e8b3108052de60f1832896e71b74362802b06523d8a16ec2f905ba0d4a0f7c1ef045d2dae51f8b6b171907beaec81ee96d7042c63c4b69a4c63e5252fc6e314bd2d8609f835d2b1d174ea8885d296bb2afc3118cae96af1d049fa4b458d02187a5a1c2032f292cfe03f80de966b0b4c5654b33966643bc52b4b3383fe08145354b319f764344993832f016a049a597c6b909fd2c7e3338a569633000c6fb826b1cb12c0e2119056960300ac17d943285bf0be41bd82df2a352bfe211938a95fb1c3438a83c695e3324c8544ae18cda1164260848095a3020c9d04acf86c60e148994ac58d6a1ae4bb94ac3814a19b4227807d08be3fb2557c6bf0ac225aa556c45d2a492a063338a80952b1bf49094a9385f249ca540c205276129fe022822694ef16d49e5959c94e331941f58c82942b1b8450a4a6f85f20e44939429585f20a52533c45f21124e847e3801b044d298622f8fc694bf45a4a9948d385f20d7c1c888d294bb2cac9784a5b8cea0a3c0584a5584aa275a527c06700c60a721cbd1f70dc20e5a526c0812a7128e60e796fe9457021490c4a2784563eea50ec3e907ce2faa50ac3912825284e0339178942313fc8da8504941f0d7c336956d0f8a19b4502c45d0901280e3e787db135527fe595800893ef404c24049f58cda121432c922100fa00424f2d3690cb1278e22e8c1293bb117401849db810e19b40fa899904a248ac24449d7ac622aba263c4c7217d185e30d843f0c2d274e336845929e5274631e8df4939f043cafb49cd95f638ca4e4c9af1d6127162209444938706fc0db8ff0937f3cbc978825d006126ee22f9636937319b4978865904b6522a4dbc45f02a2155a4d8c0eb2bd912a625482e115a126be017949e895307549b08fdd182222f48ef84a893571fb4aa296d2935307dc1b487a50b9900360ab92a10f0200323e2c7c5184d269e26c8b069347462c8d090c6922f110427f48f38422008a08dc45f0235223e3339470911b277c2b18b6e90af215ca02888e908f07dc2e548358c26172c0428c148f8b09742d247558cce2b2a3a9c3610e8a40d49b64705810a4e82349c45f049a49fc35a8aac8c5b136427cc74d254619dc9c444f184ae2e62274c3e91d850bde96a9105108d02c620180b118b2100c05892bd080602c411e82f71b6e13a427c86d110ee1bfc38084f1171a2e0470d8b3889f308f45bb84f1820a3d7a274c23d1b6e28ac51f86d110ee1bfc3808a311c3627b225ac2ff11190bde20184b505ee408a25ac40301622f6411e80b1080628f47928f4105e6041480143df991e1b4441a43b790e621ec3e787db0fe6438a1b6c6e518ce43321a1c6fd274d092617c85ca83e31cf40b7d1f70dc2520439993e10af643e208fc3eb09f102c608f816f016208f40f8834316e609221a1c0b102de047c0f8823d06865dac4d5836d0dc2284c1db87011526245a1dbcb6b122e1bfc5d7436d816205bc08f81f1149a0d0e11e8b3116ce1c043708a1316b6) (ReplayFast.packedGroup 6 0x121604a80dd09090b5e9048049001e0b5c10880230cda1e82204d4d903290b5e371837b06b634a414585ff202901263a28048811f043c57d4049809216d437192dd04b6097417c8def2412546c1bd835b05be122c3d9861d051618c416b86bb276a03ec813864d2776185431984090816043c04742d785be482400787b30c3a0a2c96b82d704220d6c1bd951b0916012417c8def25ba1c4468f925316562164076862b2776341c18b812f19e521663648cd7223a41d40e8809503290b5eab882d68f670d6c1bd951b2412122c00780490b6a1b8c96e825d05f237bc16f87b3296e057c3ba9027066a006401686bb0c161c4488e92530bfe33b23d9c37b24120124bb492dd04b61ebe60881d505d20374952408f8176074403a8194801f0124bb492dd04b60be46f792092a360dec1ad82df0c9e195400782e90e8a1c5c24583c30d8e02ec315840d042227fc0118c11011d056616b97432ae22b32007d2dd2ed2193c02485b50dc6097417c8def2a360dec1ad80a3014e056438586bb27ae459c813800f0f8a07440ca89cf20c1056696e951b06f60d6c38b86c90f5e1ecc0ac47af814e0d6c83a81d1012a03740ca94d910c1056605380a302be00b476c8466811f1b1c10886c9223a023a024d7690b6a1b8c96e82f92412546c1bd82df2c0a43ec0ad804908be195475d855125d21aec10880b1223a0454047ccd719c2482c16b40498dc6546c0ac82f91bde4b7412e90312c0a1f0435585b521f6096c904837b06b61d1408a8717233219ac10887af011e01223d7c3c305d203742ce4159aa36056437182f90b6a43ecb0292dd04b637bc904837b06b60b7c2a992e90d761c44385821124a65d8c595811509e20f0c04a8b4b090a02c488e8cd719ca339c00182d708da5892278c1150e2203647408ba5090a02c488e8cd719b6000c11d948c8917461ca4d42d7956a5d0c591424386c61b1c39f91ce801b090c61d823d048630ec5a982d7175200340fb91290fae21ec83e86e8801b003461e840300290b5e2458a0906be003461e80150d8e19ac8e9400d891628241218c3b05ae00345f48b53048630ec89788730f9e21d42458a090d7a1b1c20181f722522ea42788c17208a198c6de9605185d13c60068be916a6090c61d912f10e61f3c20181f722522ea436386710f4100361218c3b225e21c48158873106e1ebc0068369091628241b58ba905f25b6409f900d185e090c61d8c2909ae567c25dc6770e3634a42268548801b1ebc2458a09073a090c61d871912a62214a3791370cee159c0e196e5048a12ec1af800d09e11ebe1218c3b09160b5c504448b96a6059c1218c3b091602c40fb87af020a0d2cabd46f78e12551c43b448b848630ec24586f68f5f090c11e8c3a8917090c61d823d091630cc1218c3b080607dc3d785190a0a30a407f86d11ec51ebe1218c3b091630cc20181f7020a55ea37bc23d048630ec61185630ded1e7685287ec8def22b483d45a9847a24840fb95868b4b16bca7186c706ba1a4c12b927b049a38ac2d28c152f524aac6e990270c11122e1218c3b0b7e005411e8c3d225e21c4815848b251e42ec33b85670b5213c6617856b1851122e45982430b7e005461d8c3d047a44bc439911118465e4c57c8369140e2a4c3ce424384861ebc5f442438486282424586f718662d4c08281c7151a0e8c101952e84871b143a084f12de2090c5d444f189e21bdc6198c170cca122c35f8c3d1852216429992cf12aa30ba42ccc290dee30cc60b88b31846134428f93f68f5f090c16f8ba889170da41218ba915260be427882df17d22d4c3d78c290dee30cc54682030d7e30f44a98af904220b9c169848b14120d7c806814f06a230bc122856b20763dcc60b9195141d1ebe17c93ff2db22824245c105038e122a3cecbe906d62ea237bcb530d8a090c5d487410f5e308c42c879d185222cc36e82f90dee54b43318b7290b315842b18c172b2a28223d7c79d16ad122e5468af9091607f4a97479d89e20cdc5f48a8d16a630f43ce8af905a607f449b8ba90f5e0d7c8668a088f5f19aca68479d8ce61b143a0824325162ea22f4c3a3281e4c72278cb5304862ea436c873b002a54141c882f9151a159c8fb8e1b185230bc2788c232e82371431a83351cb24cc4015845689e3135c28f855b2a9a282c41081fd21322be45b08542848730a42788c232e56090a278cb5302120bcc18287d510521f3488c84f1187a147c9aa938d223e15845048c2f182e17a43ac8be88bd30bccb45965f027e506a278cb53002a2a343a081090fda1f5441484f10a32447c6148c2f271a2a3c8de8a0917d20da4932967d15f113c608486dd129e30bc88f851f1851090e5f48c290e821b744a997410a6618745a984f1187a00544a791f7073618d46178dc50ace30dc7f484d70dae090c5398a088487005417986c3151a2fa44a988b324ca0b9c57c82d32b423b143e987cd0f5e1d440f8824303a617a479844f196a62a341b5967d07162be4b8b8a0885af005461e8c3316a61b3411e86e910e60b5c61b85a30f3a216460b42d7802a08f461e86cd0dd221cc6198b53219e2be44a985b505ae305c043912b03ee2484a2c8ba901fe2a4c7328371174e4b6216bcc33002a30f48678af90cde08f436686e910e240ac439885905ae2ea42788a9285af30cc459801515a6)) (q (ReplayFast.packedGroup 6 0x37e47ce83cb091e0ffc0598fdb07e21b5c2d39425183e2152063c0351e5234e409c812b1f463ae40638f9d087e03d48af802d01ee180420940c787960fc42df92fd22bd00f624984911f5230b47d24035838604d409d887d1ca63e8c0758b731f4a00d401e81271dba297c05b8efb2e2610547cd8f9f087614fc24b8fa0807b00d40e1813b1f462dcc7d281351ca621f407580c71f3a00f477d825f01d204542728fab1f364e6401d83cb0222108c0218dff02d60f343fe84731f3e11a43c88fa081d306ecb6c8167016e3bec7d280eb018e070c7cd9399007623dcb30832d2cf61b2c36e80e929b257ac29c8dff2ec210141e684671f3d03a67ce83cb0076059c0dd8f99016e02d477d8ec31f4a067c06381c309ca03a46ff81910f1a0f343fe836502923e7c234918881d313940b381bb1f3202d47ce819f018e0c7c286814903920f2c01d81bb1f3202dc02e819f018e07941bc83ff01d21d7402b940304fa461a074c1e51ea2076c01783cb1f3201740e18d371a761fe43a580b307e603a423485c30b8e119c98f86a51f3e3e3c1de8bfe86f3200488387f9221602cc1548469263e3e3a18fc5311851097e0e18b60807b070c76e887c806b070c09d8fa316e63e9409a8e5310fa031c69c86b90d661adc1bc8dff006a0c7c17c82fb1f323e6c5a5803d1f3a3b0c9168c33006a3e940cf80c702d60f347cf8f99006a3e943f1825f02933e34157814884bf016c12f865504c23ea403782b721e900f60758d39024e3b740548efb02d60f347cf83d32e2641a475886171ea2195401e8f8c96973e6c01a8419273210b48348fa123ce3b747cf84231df6059c1e647e39f361e367cc803500b611b48ff8801220e1d9c885806f055209841748f8e86f3070c5b981351ca621f40638b4b036a3bec02e81bb1f3202d402180631f4a067c07582f905f6306408883c902ce3cd40e48f8d055e0cfc0a48bc70a7e3e7c1e98f9d1d864e649994149867e01741bc833f00ba05243f1878d2e0107267cc825f04c209f41418f8f2806072207ac0f522bd2e66239913f23d12d2e43e80f5024d11b62368fa301463f8409c8b4a88db11b45cc85871e512dce5b98f289753111c0064b9983862e62112d403044a3d42236cfa5184611b47cf8bd71f1e03645d44bd785560a945f48fa888db2f5c7d0849108da206c4078c16985f407c7de4c1797ae3e848088f9a88db305c5eb8fa1017a12e42368dff01aa600c7c74c2397ae3e847d28491184637fc06a80d31f1e30bc5eb8fa1092202f440c8197186621f2617cc1717ae600c7d04c2397ae3e847d28491182e02f402d8c2f1d7206a44068c22985f2f5c7d08fa5092202f4617819718673b7477d4c2f982e2f5c7d080bd1847206425c84731f35305e5eb8fa1085a3e6a5f4c6551f192f5e06d8ba99e522e660518b6096e721f409a91651ca52d8643e8135169744347294b2399da1c5a58cd0c91c82138a57cc6e1241a53824f2c1fd10e621ec3e789e487730ee40c74ad388be2a9a556c193048a536a546c15720391cbe17986ed26ea50ec397887a84e31fb43e6911905e60d940fa8999048a0b3c1a48271027e070c61c4a73a06259ac0184a63847a51ba52ac1c3140528260aa84e12b0127fe3378365054246ac0408a5493cb0c243f98135229126d636d86f4935b26b40828a628a37146ca1849539756004490b48b3a91e1a3a433c36511665ecc36383652332219c043867323a616542c4939f04a22e8a433c36510ce22ce96c8c3901da100cbd98aad210d219e33986c7076607440e5939d04a2549480494448b4b59342d24861ad6a1f3484c911924d651e49384859827e4ffa41fd263240d209e19c8ac48e5f07dc3f9872e8fcb1f9407f87ed0f9a1f3c88c87ef104e47aa3f2c08706ca4b640c981c323491ece26c8b988f5f070c4d547a786d6021c3d387ef0f9e1f6c3f694cd2da51e9eb3f914703860b3c61c8999027e43b225fc4bf28890c1e18395110faa174434fc8290d3d1e163638bd68eeb0914a39854689f7042427d92c68cff48045954633a192100a315c5ff05924c9a2e9c10b0ba513c67558f58891714dc1bb448589a6156c4668873104620dc33f8eea881b153cb8143cd879a11bc3c2960100e10e9e9618dc103290dee41f8b191c8d0dd600d922686e71d141d3859c8567001c259859c809327942a9400f801e19ac36387a0801f012411e800f24120b7c31f8211004619b41598d2f0f410ace02492090422008c33682df001e18fc3d08049004608f41ad92dd04ba0be40078e2106f61a9c6c28d4b066a0acc1b987e50f4e55a4a3b4373847a0dec6c286a90d5619b496e825b2a360cec1ce837306ea06ac0ce871909f236a468a94b713ca07442064049801e482416f80490d8e1f2431f82d7842234bc0acc1592e89012602487a0812348c4107404986f6003c1ad92dd04ba0be47108049220a1b84358951b1dba096c6f7920905be1c34335864f0cda0b5c108863f0f92122c04885530aea02ec0eb83c3012a12140ac94568123084431f87c902be1dd400c8091090a056472788670839121610889b5156a29645368f3715310b5e1bd96050f5d01261bd835b05f24e0a007d2dd04b60be46f792092a360dec1ad82df001e012416b87110d921c2c3639253091608443418b2b004612141e1907509e1) (q (ReplayFast.packedGroup 6 0x1e457f837880f324541218b891e822dec18f9321170608f41e6964902821b9c5c78873106e0f4403c808508221d5412f8b9487a319b448a937d091211342649575082215ac5ca43cd8a624fe4282414184862e242d1831f17062dec26b8f410dfe08f435e814086f3090c5c4831f17062dec26b8f410dfe08f435e8379171e168c1de814196a659241fd86e710e621c4435882d289a42b42b38b95269605045a34379922a090c5c48c191e8219b418f8b830b6a182c1158379077b14c450843798dc62dec11e9649148e1b9c5ca87ab10e1090e1218b95047a0de495c8f410dce21c48158873106e24547e1958710ce2dec3c28b47077a0d7c4758b8309ae15acacf946f0cee0da425d8f2f0f8a04fc3bf43bd972a2cec569908d1705090e3388379278624547e195db0dca1cf4121821f050e1044322429590e240ac8468b3b06be0a521bcc23717061bfc9908f41047a4ae41bc927487334acc59d844d28410de611b8b83080608f4383866313be1b241bc8b7b1e821d149da84d70dd2466459d88732566050c41b960c86f32d1c0a08b951e822dec38386e910e240ac4398837046e2e0c2b584d72b3e53c42a0433f827e0da49ff431f863e198c26c86c90eaa1a4c08d92a3167614642b3857720f2438218fc25f172a05045478b4684bf0c7c94b92cd10e24c8481584d904be4ac45c4425f867e14c4a75831f259a4c8426c825f0b6a13e219fc31f259a4b3c990431f863e4c8485b431f8a324b3a12fcb8f0d9e4a5c9668871264240ac26c845f251a4f4c958856716a62e24a51836904bd0b562ad84d1104620dc9ac8541083a1134930893c8573071c4ef414193be071c37081412642253c2bb823d0a324b7c85e4141a5722dec34a89df0e7a11a448990a122a221cc43d88370fe60e8c1b482a90e6e159c2bb8b830dfe135caba956b0a8620c424a83d10cc6050c0a090c116760d7456582d50ee10abe59a8a6a854708f45c9429d808603b40c0811085130e4417c845684fb16b43359499260e177212fc23d08be19b4951958109f2159c76e86b70d5e16d438e83350cee4cc432e4113a32e044a112c365010e2ab40fa41db8d9e1fac2f841c981020a720d4c3692029068e1b58eb483434b5442887d706061a743e1418994ca07fc563417b842205ec5908b89067206820bdc1a30312084459981a902f6072432383391ef9072656597b5039221cca2c80ff13261fdc58741c98dd21b4458a417b8312068c0d48b3304220b9c0e48b47166a05ea0e4c18903465e4a0d4c38114d5068e11e818883430b9c72d954b156506261739235042205640bdc3391ecd052e1658399017505265d181218aee23f416590bc82271cfc1748c352c9503d639f873881cb1cfc9db40b38e2a1c344ab8afc812f12c425384428127029415f979e80e311fc16d92c2807b123c239841b00e100de216800c806b00d479480b3006e3e8401a85911e5100de01b803d006a3ca409080f508da00dc01a8f29024207640728093012e1d141ce8d39007a044c7ce82611da60a4c1488f8f280645dc112412182263e7401a8f29035e3ae40d98fa50a1e00dc25b900b1fc204ac729831f0229039601b803d006a3ca40e780e501eb43c4aa18e53003204ac0938eb881cb34e423680351e5200f401b81cf01961d141ce81131f3a123c1498ed31ea20a241488f8f28065c6c7c640379f3600f401a8f2902fa3bec0c28e5302723e8c2c38fa50b2600dc08984b720163e7409080e501ea3e7a072c0351e5200f469c81890e2e032c0c28e5302fa3bec072816702263e74247847d0c9e3adc7c6940321ce48547cc41218196123c48c4113807a12dc01a8f290226394c0a490690241052601e80351e52044c72990f10086061431481491e761d4c82f4149807a00d479481131ca618a4878867504c206147cd803b019611b469c8eb91fc2161c21f8fa51f4e12440d48ed3035a06c477d8f9900ba05247c78e631d59052688b827d20920abc8fe4121a1e215a431441139f3610b406580351e5204ac75c915f1dba00b477d811323f25c4c94d8fa51f3e3ea429f846b08a2586c88d4113806a3ca40958eb9035e04e47d18f9b22be044c21f8fa7047a00f4031846d08163a6c5d38e6318822aea089cedd1df641a48fd8f9f095e3e9407ac53f207900f601e8f9a81d34d044e440c780aa0032059cfa31fc204e44378e5280e3031489f8070807b10b46ff8473096e00d479480b3007a02ac90a80c7228100f601a8f29007a11cc074826124861db440f889081d300d479492151f3200f4062805b08da03a40b391e90eca1fd4174918705460ae4406814b034e068c7d290111d723bec7cf80f3249d03a601a8f29242a3e6401e8473018a016c23688911036206440782e9054620340a581a703463e948088eb91df65b9c7cf40c79f32019403380692f863bec7c68483067e249a059cdff1f1e031c3fd8f8f1bfe02cc063c4730ed2204440e886d20aa09947d48f8d0caa26347cf40b39f1e11cc01f805b006a3ca4883875f1f7a30bc92a94030476031c729804701d202cc7ce886f1d723f8421f80f50ede415c7d440f5824230a2059ce53006a3ca41e5848f07fe02cc7ed83f10dae13942d1811310de307c0bd8eb910aa3bec0d0876f284903a6729802d01c203ac0768eb91fc23bec0d0876f1f52) (ReplayFast.packedGroup 6 0x4adc14e95808847060cac0441ba4c6470a078c9930a62011c07844158ce625fa209c53911790fce369941087e34cc4aac43d38aca0f463348844879b43248ab929c8733050c430438986fe24a21becadf165a0dac5774379a4162adc59281fd17190d561be920e868f05647be431f8ac641ea180c7130d75093e12784be85ab2cacb6e42b9a7265002151d5db2f9a3f0a14dd11d250909e629892cf192501c60c8878101ae01c2121c551204d01e613c8695028219ac03c8b6f04862e0c2ad86ff0d8e245429594a12ad6277c8e9836526160a569e181f084fb0e2413e427984f20a6c5ca86cd167601e45b782431706156c37f81410d8e19ac2d7829506d62d1c11e878510ee0a8c985844d15c23f1c46495d91de50a565ca81410cd60a6c56586c7047a3ad4897867710f634a43f9844d0546411414a8b4685372e541218b8302820ae4694867705350ae62268b9504f22cec0a086c7054631cc2c48b47048a0d942018283047a44bc8c6887303861f6c0c8813f25690a8e5ca86cd04f22cec1218b8300f22dbc4ef814324d620e443a827b847a1ba213cc243170605042d7827924f619dc13d8b95053708f4b1d946884f729bc13cc1410cd61b1c13c835f23a601e45b794b904f20d7c0a0866b0d8e2e5438b9045168e16bc03c8b6f04862e0c2ad8915252e4b34439887b2616208c41b87f32a1e03fc20193c304f6070c2c9859507461204aea962106d2278a13dc35f2462063c09f8153029e49ac4df867f089a53d213cc07916de52e411e86ed10f61fcc13c827b168d0a56ae98a6a84f72b2c15c914914d509e60a0824300f22dbc5c1855b0dfe1b1c3a2835b239e5452121c1410d8e19ac13c907916f605749858243172a1bf403c8ef516dd09e61218b950dfa01e45b7815d16c6158413c930b257d09e61218b9502820574201891502de2cec13c8b4700f22dbc2b394b921b909e65bd8243172a2d1c48a814102ba100c0b78b3b0416083481886cd00f22dbc28e90a11e4621cc33b85550fb65a1cb7242438282100c36389150e7a090c105820d24ca1b846fa42438e7a15dc46b869500f22dbc0ae8b630ac24c2c1218b3b0e02571443b4243959605740a0866b0aee16bc03c8b63080656dca8589df2a463a24036950682df16bc126820b041a0c04232803082bb05043a685af04960b1448a815d089e2fac3438ba282bb05bc22f815d02821d3433b8f23137608da0b7c1410b5e19c436387a1208a41e4533415d828201e45b785270e8e00320a0c24302ba05045a38b8916f601e45b7851d119a21cc411827b16c608f448a89bb1676097c5ca873d23ee2b0c0b7425f86d6215a121cb7b00f22dbc28e88cd10e6208c9c689de82bb2e245bd807916de14744668873104609ec5b18b832a1e1bfc2ad95551596121420e414197122dec03c8b6f0a3a2334439882304f62d8c11e874502822e540ae8b5329220fa4383888d1d9e49bc5c785b50cda411c27c415d82822e545bd807916de14745c488cd10e6208c13d8b63047a1ee4262938d13be4cbc0ea94530eaa2b2c2b3946f05aa0da45c18c11059e2ccc13c806b274105065bd807916de14745c488cd10e6208c13d8b6326962a3c2b38b832a1e13a400684c5083a075416a4079a57201e45b1891502822e0c12184032ac608f412f8b950dfa0a541b4829b02ba3eac2b394690cee3f54b7281e500620a8c5a3836b167647741aa930b063d0a8e5038e408537558c26c86c90b5a4ba49ad92b705f2108c59d836b168e1d1493290c882bb0a5412f8b950dfa08f403c8243080605045c18b630d7a0a6c33b8ebd0ace0a8c105930b02ba513c18fd13113bd057635e807916c605045c182430806097c5ca8295053619dc151802b2a7a1a3c05a866b1e4605743a287b4854705045c1825f048619ac26c85af009211945ca8ebd0ace1bf403c84032ac607dc5b189150062275ca8589df1e4615945c88a0726150a6e69486fd2ac607dc48a854f08ca5b9412281e50062275ca8589df16760a6c1b58acb140e2d1a14ac25f172a4a5c43987db02822e0c12184032ac6245475a8a630cee159c9468fab027e1194b72824503ca00c4a8583471675097e11e81411706136480d9513237a1b8470d86ed027e0da487d8b3b10e60bc4b674243971205045c184d9047a090c5a386ed10e621243ed825f172a406ca8991bd0dc2386c09f836921f65ca459d425f82822e0c26c807916c6097c2d086a10b462e3c37190fb05f22cec86e8c212d09097e9d4936d0019090e03c86c9004631cc108414180f22d8c37f855d02822e5436682431e4a55aa121c07902822e545b1855d252e090c3c28b47052a2dea121c141172a4a5c43a853b00f21af41218a072a2d090e4ef8141172a4a5c43d87f310ea01e429d86bd168e545c0e38cbd0746434459d414180f22d8c2ae86ff0d921cf434a8b7b09ae05044ef80b1214255ac439866326163c9441b91d325160e620a0c73d0d2a14ec03c86bd214221d40a08b8924ca545a0a0c07916c61af42fc8dbc80f31b9412180790cda050439e94ef1b7e05ea0a0cb95122a01e4372866d0d924114151825f17064ae48978871105a40ac1218b4716f60504846856b098a2ceca378369141d097e26c8a090c5a4a444ba414196f62d4c5a386e5211a567cb338b3b0cee2e3cb6e817a80f3)))) (q (q (ReplayFast.packedGroup 6 0xc241f387d3001a213486192d5157109b629987410d9205c454188db2a525bc40158a7b0cda14149e1954901fe07c4b7188a51579014636e97410a661d040b882e702ce236c31d8635001a2ae4554826d0a460fec84995290ce2469cb4e801b0056078c28294d122ae3f5caa48f3f030e062c7e080510ed6375a136d7410c6a2ae4299863b001a2aa429183fb04da09bc6d791f51c2109be3f484a7094234a2136c5330e82166c2cf91f52e5a3d146e28eda82e305c41c08abb04de1464535826d15423d0411e86e710e61f6c0078a7b2172243c07f81f700460ebc112864a84df0e0455d817114d609b4550823d155214943648f410a0a4b3c27f80ff0d621ae485c904504de29ea1c0d0af0a662a841368a6a84df3f7484a84a503aa0d8c3a28e070b0212a4b52923b280d05c631b817084db09bc13687450c5a2aec1c08ab30d8e19ac3c293b51366440c53d462d8c9a2a5c3ac89b30ac618b2326c5610c5b0b7c3168a7a870309bc46d823d070254743268abd16822a5a1c0c23d0701193611e874511b60d847ab951d206a1aa455e84f91b6e156c558426f8e0e09bc5598b1f0ef2281c55d87f7154109be33187450d8e3afc9da871728b616bc1378ab1288e561a137c6630e8a1b1c9da8a7b208a193455e89b304de0e6455d972b1541193675f86630d8e4114a2d85af13661d149da8a7b0e0e2a3c5588aa90286135cac381f7287a44a42d4c44d28961f32137cebf28b616bc2d4426d8dfa1bfc55e8a8f156105ce0b889b3038e1d041368aa10a66193453d867f259e26cc558855f0c9a29ec17c8abd0dfa0e7455493db0ad605cc09f826f071e4654891426fa7fa0d6452b824504de05e478f87972af22acc848945b061207dc8d3467f8a66236c36c80d3102e0ddc55885670afa0be41c881731b8a1efc09f83350bfe4cc41ac464d914a5abc326426d9366071c1368a7b114a43fc326cabd01a62ac2136c9b30c9a1fbc2b1826d14162aa2326c9b310464e34554426d9366071c1d283a306d22aa42b1938d2a560cc441582f104da1e6c7818a5682e326cc55d8a6b020a19fc550823d0c9a2a0c0e38abb02e221cc89786e90d2a2af20b8ca83136629ac55d87950f9e0c2418281f70d2e02c437496ab08d221ec3f983a505521e8c0bc81710abe04fc55884d92b0119fe4d98a6b09ee2aea326c9b315762aa42928f410e8a08f43738a6b10e6041485c87cf104629ec184938d06b607dc5508023255e4a4c325cb33156518de4d9972b05be2a8453d8a6b0ac618b69aa8aa88bb718d42ed462183ee243a300c36b0d3105be17c816f0ef917de35e86f68b872eb489445a7847a44ba2d0d2fd02bd16660a188fb256915fe8558a928aef0bc435d4551a9025b9213ec6810dbe039413e453d8b5e19ac00e9489248a100c983943d0a3b02e4233444f82de100a13cc4c526da14c413c904f09b255f48788598886b3a342168e7e882742ac90d43a79e1a451406e922b181a5592198d52b0d3a54b20a4ce6d0de63a2a090ccb106d6301a088c41d1f9d034e06985770e7a235a069c5770242538406988bd0a6e1b6436296a30222406c0a4804f074e005420986f30661104e09080d3117a14dc2bb96a329c20524088901b0bee0e9e36286d9009e19aca6890d90de6505a198c621086905260db8af32e59048606996a3022222f49b191f70dc204845a492b70a7104462bb80d3117a5a8cbac8149089e044408a85312a323eaa088c1490222136408a4111a03605247ad81110d8a1b6435d41118e7a38c42bb85530c96052406996a3089e1dcc9b1857f000e0dc43448b49151e406cbac8413022247340bd41498e7a052435886a70db2544c0c1949d151e1cf43358e5102f5052606996a30aee4d8c09088fd0292154ca89857903062d24964864b23a65344363809d0c7a00540eccd990842363a0a4c0d32d4623f425381210aee1cf439b8167117a5d649b186ab0d7213648098149030606dc0c087171692307400380bb017a19ac3269183002a14e41d392f700660cc47d68e0b1ef2201403787650f624b9c7dc41498d721cf4355901309b21ad406996a311fa15dc39b9759117a2a3c2ab86550c96474c1b2818b1f7e052405184cb009e4bdc29c8403002a0764198c3110de618847a7952683b33b2479941498242034cb5185770aae402426c86b50e7a1cdcbac92f72bd6270cbb083650bba23f454780d32d46129c9b18577136e1334245817a81a715dc39e950523ee4d8c37081d902923d6c8de8121174a2e9c069851d151e14f492896ef00560cc229ec5770e7a54148fb8a891eb646f471886e1151e544c32886ab09c2013c19c83311f762cc40f5829706ce1c5c335863e86630ce419841d98d0e38c2062c0c51731034e71886e126c6034c343814881a714749b285911c6215dc39e950523ee2a3c0ec8a8901b2034c29e86550c96460c38b86c702f514f639e8f5b0dc24d943899013203643ec22385388a3b1b8409093650b2246f471885770e7a54148fb8a8f26c61b1429b8fe920361a1c0a48ba7174a3d6c54486bb0caa192c27094d10a3a1764a1f451d8de63eec993829706cd13a6704800c897705f497f44b78dc20d7429e449784de05e2242c00f0672285223ed55f07220be4a2080f715f111b639f940688d718dc14544518c6a26d2221d3a109b2) (q (ReplayFast.packedGroup 6 0x5e4c2a6486196e2147c5be485787063a9a055c06700d202ac05688a8907f389c7064831805e19bc2de88309067019c32d483184aa196a10ad56104292066181854c902301a44ee465b8cb645fc32f480f92422eba406cb3316411ec677181330f61201638490a30fae0bcc1848a7d03fa2b7a3fec5a30c46223a3fdc9032fb207fc37641cb839603f23faccdf0e2d1fae0f18e5c895f12bc8f747e38d8a1b6480944af895e47e431c887e8f8307f41018b208f6304ec75447a38406188c44443078ac2080c33283eb060d1e462da85fd20a219620cbc19703122dda0cbc203032d025e04b88ae8f1b4bf497b4733840654da2b4c0c700a112e6581840e89232e9c81241efa0ee5d020cbc1fd162504a63708993098a1064234873d01a61e3435681290e6e1ccc7db859d0a5a485418582cb0f9218fc7878fcd1fee3fec0f780d1092200d425c82a7032e2062094c78d098a15ec094873d0b3e112c31f9281061a1e5c35686b7009e4c5c24184810ad211145d2821123f20074aa196a52dda1e447ac80508f2338740284129898a1e5c3c686ad0d6e013c29b85870f9218fc094833906161c9c88293cb26fe19b476a81f08f1b1e443c684c50e2a14dca1147918e7a1e3438990130c7e1314a59478d8f1a5062094cecd1e7204a4739478d8f1a131439e87910af61f2431f87370b3a45746bc4791898a1c444fa878d0f221e5c3d187110e7a1f2431f8b231af20ce40eb87ab826a34523d1c73d01761f2431f8d7906724d2c1c38ea30b0e248a3cbc73d0afa50b477c4791898a18fc225478d8d8a50623b8c051083a1dc23b9c0db1c3114be7ac8e2309e214bc41987ff2dd225123b8c949047608d472242bd857e0af23b4cf4f00a11d96750812b1c751d7e7d68235006913ee1f484fa82d35b4c0b487ec897716bc0108b9b278a20fa0bec4bb02fa0bba3a9c5a315011d3636d9616884714dc3a0863b0dea41dc82e411b8a661b143a0919925961364211811a8e734f2426294a48e1f0d94728469f8d2e09ea2d2c5630216080c18485710d3e1f5223eca6f0b490fc6387835f2a0a0e44aaf847d0f820fc2386c20300a11bde1b093708ddb26b4083810913491b9e48183e707d228340828b588d67500c028426d8a661b641cd857d0af61d0413680a503e11a9629b95e88d3338d433992f70bb904de38681371f651a3e43988d108051a0e1d7817a889f5ecc22744bb835a12ea1aacdef06a907261b281c88cff19bc7e2464d86ca293208fc561023d09be357826e8c970d94a5e46378d9241e204fc745013d18b606988fe80a7035c02941198ab648ba077c0ef023116e62dc8ffc8b8b5f34995454d80f22e4a296c1b71e59002634180088a5719bc67545219c72290228ac6bf12d512a63a28514870310649f3436f81d65522196d69f29550b7637f8c50815302a444e426f8d52221a12fd2771f2d05ce18694d282e316d4839409f8146027a028ca6b007e26cc0b88a83020a05ca01fc171150601441378abd05ba2a8401f8abb0df22aa428c86d509a2097c410902b105a0cb4558856b2152144c1b4836b023a0dbcb4b955f14f50cb612f8821205600fc55d826f157a2aa436a8741065a29ec80683692152159c7c9432d84be20ac3eb82dd15420cb43f68a6a84bf00fc55d805104de2af416e8aa10df214dc0068aa921062a5c2548a6a807f09bc55e82dd15420cb49688ab1047a14ac01f825f152d0cb60848a6a807f1714535403d807e00f216ec32d001a0e0455d826f157a01440b88a830a5a4a5c438902b105a1484558852d155215acb33908d14c62ae453d83690dc60d7c16e452180a229ac1c08abb047a0cb4006852d259e153429086471fbe16442c188e11dba3eaa2a6caa9001a2ae43228c3f25f5148626c823d25d2100c17894ae865b0e0455d8531065a4b3c558438180a22d5a196caa904de2af426b856b00a205c4541853104de2af4292823d14c62cbc86e8dc306d229ec08e832f06560d7c3718dcc84df236c39e826f065a0e0455085310b3e132c0f8438180a20cb49408abb14d61a5406986eb15610cb60698ab10e7a00341968abb0d2a29ac1c08aa10ab6149c850887315521f3c411949121062acc54b93152b2e07dc8948a7a870305c41968abb0d2a1af400680d315621cf45548521214221cc43a87cf0702198c6de8a970cea19c40bd438194d6087cbbc8a7b0b8605ea196c0d31562014436c942f1542156c5548a6b26aa234c53d426f80a2236c0e681d304de0cb482d85872902519a196c00d03861cf40b88a8315761a5429690a110f61fcc1d18369065a161ca81432d9576003429688db082208f4984426f83a6070c0698ab10e7a01440b88a8311b62aa49408abb0d2a40a4535887b0dd61fcc1d18aa106d214c43708b0108222cbc9f0966d065909b65d1946c80a30144550826d14d609bc55d8381157a12a608487410d8a05c454196f114f60bcc3f688a506d61f343ea81c32fba44644149615027e597c00682450a5215347a18ab0870304243a086c501a62aa4558851f223e5bc453d425f82e22a0c12f89bb14f509b65358051154209b454b856128b60cc4554426f82e24532028c05104db5c5c0b8833880a305c452b8a6b06721d0436e97410c3a0144559821116662c7c1368a9704de03fc9658ab10dfe15743e1426fa8ea) (ReplayFast.packedGroup 6 0x232a23dc9910f7211c402d805f08ea3c9c9cd88c488eb238c46e806100ba20dc93588e90fb61e5402d947d205e237c4dd889e82df21ec3f9847b0bca05bc23a8403132111d6030805d106e49ac3ed87cf0f721e54238805b03ee152447488dd28fa40bc18488df23c2227a0b7c06100ba20dc2f2926b08d21f6c0b78003080602c44c38a8d08e905be234864f106e1f6c238805900ba017c486811b0d8e16bc106820b02de40c447a92b512360d2437085768c9f1794030805d106e49ac23487db0f2a016ca3e902f0c9e261c23a8a8d1171193e02c816f1265179623487db0f7201644b8840303ee1524472890528fa05bc495454980b6017c7b6447b902a11ec33288750bca000c11e881508f6199443d87f30fb611c402e805b00be4ad449585491b6e159445a8a8d1f12239407f8f1f12091526001866510ea1af42a445e580061af44bd80d30a9336f44b745458aba151a280c0b52c6911c6238800309db169c13d8695133d11c6238893e897751f4482447b80c2016c33292ba83371f6c3ca805d00b651f40cd4475921a51f4498440d906e1f6c02e8061023611d4a3e840c88eb20dc3ed892b28fa046a238c00f126621cc3ed947d00f2000a206d26b125d046e02e806102350f6e12b847d0975066e81788a682372414935890a80071de449f811b000623ba08dc11b122605f60fe805082ef1f648a3411b9226046c0bac2d300a1046e0bb805b00be09cc3dd9091020f041418440038236000c083817d02ea066c45b855b1169066e2af856312dd05f6485855f114505d602c899b03361b6408385330736159c39d811b0d8a000c0ba817d1b6a4aa20bec8a70abe24ba0bac99b00060174030947d0fba1f7c07f883b1b8e133c2a48105116d041e4cd819b0e761b6408d86c50006016402e806108ea041c299928b0736159c0ba883d0a8a22dc485892f020a1f720bac19b08ea266c39d86c52516000c3bc805d00b61e6c3f0817d07b651f40ba88a287b7017402d88a702eb071c0ba410780ba01840838793213244641ed819b0236242ca3e8a6f125d041e001810711750f6e935854709ae25b2083c10712e5066e1ed800311821de44a1811b131e0174030805b130a135c0e3819a87b710341ed411b8236034c4cf4177800622ea08dc66f13361b14001877900ba016c20688ab0e824a2c48e88f928fa1f7c3cc902f12764b2c08d80ff127215940bb440d8cde266c206835d29a11036499836b1226000c1c588ba87b71de449f40038006266a199c5311e210b5636e90ee839b3c6477e85ed1e25060e23d92c28303017402f8faf1dfe2e941898e9082ff0c2c3df417d923a51f447c403f82e20932008c07b0102021c546814f02a6095c76f82d5106205c45b44003ae2e1de43a0805d00b6017c01f85370a02004423a817f2e2a44940e981810a6e5c543a085970e2a586428280032bae007473a400380b605f4001818327aa11120c1c06100b6385c70a8e1309da11c44ad417f8022140401f84cb02fe07340c18993002211d401f850102fe244c0e189650ac201642c5848b0e2a017444e893b12f65eac495418380ba016c02f8181848e0ccc6ed864f1bc905fe26585370e82166c9d1817f0302060c2a7840d07b6152c076955f0775060e030805b1c2e04ec6f9417f8a6e132c9d18715032a4b0c00c87410b3606e40938e188023140401f96190a6e1d04a68801102fe166c2f281830372605470c45e58e8214dc2cd835f2c3217940c592c30032458c70c45e5932e017402d805f1bb6379423b86551bb237ac2f685e51bc610f46f4417f89860164a6887410d8a017402d805f0b1639dc0bf8ba30916379c6ed8de5058619546ef8deb0e36267a008d4d106be265c3a086c500ba016c02f97150b2e44940e98e7702fe376c6f2801108ee37ac3dbcdd90bda5c4c6f145018cda1d0401f853727021b1473b8404807f244c44788d129a211d43a086c5007e14043db88af00ba016c2b0855d11ca25c44a3896f040a0f9c0ab8ef728f637823dbc74125262242280d4d10e821b1428087b725264b3c4b2855d13111ede4c887410d8a0174030805b00be3c9cb7887b7259e4264425895d12c2427c48889689097016c02f8f270f76212c2ae894d2c22233a280d6f111c64b3c2ae88e8807f223c46894d108ea1d0445e88cd007e1402468c35f11a20d7c46688d30a03016402e806111ce237ca3e87dd0fbe03fc41d92cb0a0223a43589283213e159c1cd88f091a70d7c01fc93300ba017ca4b81fd007d223e299888f06be2344466890491a3244c08487dd1265223e299874129a211d4489888f119a22f62b081090fba237c49292931179233602e805f11ca24aca4b81fd119522f602d805f02123c7c3ee8930911f534423a85330e821b144478587113a1584457d6f112c92276a6884750e8219b44ad855d1f2625ba447c91308ea2274472866d12b615744b7888f0cd625c244ec91308ea016c02f85612332238c084866b1e3e258a448c9730ac22592447c05d00b6017c1028f1f292e03fca06892a820f158c02e805b020e05da3eed2ad28f91de64cd82df1266244ca3e82f30fba42443bc88ef2b422362326c6b509ba136426d883116be193401848898b7e221e372817a90ff0d944ff923113ad21f6337817a902319b424084890106204243bc6e5047a))) (q (ReplayFast.packedGroup 6 0x8f413b421b84e619c45c1800d1316566464f823d0d9e1ba443987cf0436131c2d7840316f2002c17581f723960c0c05d82f10729086e5c18a352b32327c367823d0dd221cc3e7840303ee0c2410d80ff132631ba139c273110e100c0fb839105f22c746298bfb0cd212648fb827b10e61ee47208fed2bfe115a13bcb83163a5e4c64e42738dca12da134c6e910e61f3c89489eb04362ef2132c0a5014e28b2112c2250fb20d02124c387272a0cdc31c8220844f16bc1f842218e761b6439b8b011cb24a5210dc10b0612126499a421986be53420edc1db04d209ac6a741db9a32099468d41cdabda04520d7c1af1d0106468c892f6830308f488e415dab0e18fa08dce11088a003207ec4a529f102a61b1837f029e0e240c781912de64c7cbe040898112003c5f040898236514c0ea836301fa03fc0ca818f01ae0754044833b28a6073405481812d2a05720e6d45303aa02a408d80892e59060619d872327a2431c015801926c241bc08dc11b0a99057681684cc81533f74a2981d506c61d1426285390a9a05740ca80ff0151057623f87b4823731fc084811b01522f8208dcc7f192e3f7428c81d506c6046c65093cf1e86209441c934b2a364bb409f97ce8237055c7f840fd8a9a02a63f687d510521f3488c8fdd28a6046c05481d50112514c1b1899d06d20e141c196d323d6307409f8245031e06443c0810d01ae252a054c6c906c61d1419d919928a61d140ea80fd01ba0224364923f01520b844d38a9c8237325c63f853926b213142b08c60814333a40998cce81131d14b5b40618c46542202fc0ff044901765b289e100da2b3202dc375008e0ce475f820e800713142c7853309fa19c43638e93243a011c36386450baa000c02d837520fe083c9a482812f01016e02397cd0d8e36fc08691571d6217ecb724003805a2bfc34c90c88003000c000887309d9016634a827a80030164000800300b629bc2d3805d04f5016e00087db000609ec368890928fa24b202cc05900b623bc48982051321016e02c87b900b6017c03082770cce264202cc7b9080607dc02c406180021f3c00188dd0d3e0c0a02ec6d113090166238805b00be09cc477400192261f6ca3e8933023620dc3e787b900ba018402d805f0492000402c81f706120c0c07f86a3256e02242a4827702ba2582044c05d00c2238c2a288e880b300041248003023621d441b87cf0f721af402d805f080602c4ad1805904323c9c47180a111d101661af8059256e055c9e6810f021a305493380308003046c3e78471000207dc18480ff06061a8c12487b900b6017c95b8089030223a4b3c88ce830320dc3dc805d00c2016c02f85470e0e157c13b889e8113140c35a8505271619b41af80890d923a4cab6408980160d7c33680590f8a4f0c855400b8cda11644e986588003046c12487cf0002100cad1808908be3cf441b87b900ba018402d805f001502263e795a30cda20dc3dc805d00c2016c02f822126fa010c95b800b81123c9c474800b113d022602e8061130e22e4005c55f0a8d000602c87cf0236103433686c9000200bc01684db21263cbc22e85bb07ba2734240860d0876304a000c0590f9e046c2068249089e060412e906f00b210340c0825d00622bec02e806101fe043407680eb061256040ed90f1044e0224ab790d3014e0004778812f1d2d000607580ed0d92002c000805d0caa195cb2b86e320865c4c4cb8319039a0d6410d8f171d323c54783850f04761e0a18cc47100ba0c641928eed1e120e7c782435980ba3a3c0978ee6843717b4777812f1d29076e02c825d006203b4364805d00b637946ee86550cae37ac3059657132e0c643db41818d42016410d835903023ebc07681db00610d6602c805d00c2017c780922101da25d20c0c05908b2076c018810d01da02248698359014a060210dc6a100b241bc0edc003047a016401584b50b7a372c4df821b132e19dc0ed444f849211c4001811b0f9e0e74372830501fe1a0a124c471023621ec3f987cf00b2095c1248e9f106a0d7434984710336095c0fb8309060603fc17892ab24e653ec1b483a303864b642d042498f9e046c001819b06ba19bc438902b00b2092454690c1016207dcab183030d420bc434b92ab24e6056c1b4940911061c9433b928f047a26547638968849311c408d887b0fe61f3c12481f70b96103635c82f129a909263e7811b033620dc18186a304322594001823d2f45086602e806112c615144c3419b880607dc184830301fe0bc42e2816f889e1df208dc7db00b205bc23a811b12b612ec4958693033611f44b8419b8006046c0b7823d08ea21ec3f9896f120a20dc3e7800300ba018412481f706063d2c351815d8e0e151a08dc16f08ea21ec3f988370f9e1e5402e806100b6017c935821903ee11ec0ae811b081a40bc184825706ba22dc07f9565010e4e7496c90591c0105760ae869308be54940cd447b80c2017441b926b0fb61e5402d8961120251f48178925151a22c210cc06100ba20dc93587db000608640588961151a2494a3e890084330864124c4710492103210cc471073a117c349815d0336021c4cc8365043219fc915415d82ba000a23ac47b080607dc2bb847503ee1ee4238805b00be09ce0ba82728aef1ee4238805b00be239413982d3119511ee3dc847100b6264423d88e52736) (q (ReplayFast.packedGroup 6 0xc0600a83250e7a0a24949836701a61b8420193b32b5243ca144c07901620c9439e80d30dc20cac8fb83910e6a0d6417c86e10cf646e4144815f09c6194c180958e86b30c9405886e106560be406986c709310cae06986e514320caa1a3c4ed09490cae192832b10e60162195c0b103ee1af43e7830309da1a74421432580b221cc53783250dca153405881f70a490c96337937f130207c2124c5392a75026e04d846c83a3033422b41b387060b92094c359269604a49ca85ff1d4504a619b83870656596c8b1409baed2026a073c6ff2bc1026e09482490136039c3e480150e7e35e47ab8211068d039e12481290c7d026e12481290c7e3a8c9a5858b0dc204a439f809b135e491ca59409b8d121a1c124934b03662e9409487c907620ed400a809b11860564a408dfd03a252345948f4f2662039a124c12904920c921c0c6450bb1075e716805082535ecc0eb81f0802b00545ba80150dca09f402c8ea310e61a2420187cf03ee390499384bb16fd044e37f96fa813f1cdc2598734802b00541b180d30e7e1b84772838726963a8c9b081d51822003c8fb85471b7223cc1b1918702262d5403e914b0775005600a809f2ed21cfc094409f9d461a2477280b1013e08421b0d125095104a609481150a621ce200ac0151d45085e51e8079063e31d200ad7692e620e0400a80b1042e26bc9f594b2842f129c3f4401587025da4372809d042e0d84b988675002a0ed46bc91d2802b085c33a838106c2293c00a858b094e036c3a48f64802b0e04b9880152696161c219438187025da4b98930f29650e0639f821706c20e042a3c2bf2aa50e06253809f042f5da4b988381004e005c10b933911850e06bb491f71d465cc400a8547000e0e044794547aed21cfc3708fb52e62005477088f3070e5da439f934b002a1b942c1858707861c544e8409f86c20e1c8fb809f01764dbc52d934689f736e4171857d1ec913b6985912928c512ee178881888d744a44f941e183c2432a1f5c63b2ded0e568a0819484a7428c351887884571b8c02c88730f9e1b1c2d6807909760be435d84ed04a6098411584fb080607dc18480ff16320e541af81570efe23521cac05910e61f3c20181f706061a7443a823d0d7a49b41e88a17063e311a115c5ad0456576c129826108d615da115c46b097616b437182f9080607dc87d825304c2003c03c84ed047a08ac1ca92a909490e56130921f2626516a129c4bb0d8e16b437182f90d76151c2a497c704a637da115c403047a1b941af833907d600341ca822b1ff23f7c2c880908a9311ac25d800f0b5a1b9433585490bb1151e2a384fb89f611acaee85778976003c372854986720e522a3c4fb08d601e437184bb001e13b436385ad05f21aec02c887b0fe621cc41187cf047a100c0fb8547061203fc2a48f6128fe0c7c8648e4109c63e244de45499ed23e24934454795ca2b9c574908315c50e56372839507d5094e105825289f71b8c2d684bb05f25f1c27d45459c123a4c74144fb86ba1b1c12b8e65049a11f4a988ea489db146403c805910e61f3c276840303ee5822276c46b115912ee2a286710b5a01e402c88730f9e12eca5a91288977151427d886715ba12ec0be8078897701e42768bc100b221cc3e784ba8a8b01e402c88730f9e151420181f722522ed22a2c07900b221cc3e7840303ee44a4276846b10462f045e59083001913ee276807900b221cc3e7840303ee13ea294c05910e614963e784fba25243da276c4fb0806082c03c805910e61f3c0fb9129126a37dc2d686c70dc613b435d44fb88d601e402c88730f9e100c0fb91290dc619ac89c9069168a187c33b8b8717a6016443987cf03ee44a411e965889db1ae4178956684f70164439823d0d7a210c6db86ff1945097e346868b0b6a034ca4c825f25122544ac3425f8d021b1c694825f063a3a9202cc059047a44bcb1e827a898f0f4463144bb82120c22252c5f70d221a7486a44999c8216bc35d863309c50006000917a88f700043bb4475800248ca091c001024511c6000876e88af000487240138002004a227c0010e951036000904087e3000486b43eb8dc616b417c86c72ee50e5600683950806191a1cac60522423f3c7048e83026a1644799438997f2071c92543078af6254a08fc3eb0406199418386a10d461744a60811e870b157c88c909902861dd493841b7836e06e4a7043838de638221bfc0071eb90d6619b838704410d063388294867714a427d4325a72a5da432043199fda2fea136c16104d30154558416199460584650800d04d231bc5c186a5193a14dc55882032c32327c39d898b0e7209b41e28a3500c20414a9b426997061a9464e9619193e2ac4101810904d20a1e18487070fa62134030426997061a9464e8ab10406282c642421b970a321c5ea935518e1058610d800d001e08f45c1826917a61264642852502c22ac44878a3503fa4cbc58e426997a612645c1823d190a008c29286208437086c1438b8317a6003424c873d04d20c6464e82eb17050c6620181f722521f5c43d827a84d312644c58c53078a19a42018b1d03ee16cc932823d04d10baebb58050850f086c175801517062f4c5fd827305e608f41438c6f063228d4b23872e8633042c8b7428793160a1a175c21b17062f4c0069599193e08f4367868f0dd1086e537821b04e7) (ReplayFast.packedGroup 6 0x7fe36386c5277e1b241018aa3153204242b094c5001e29f20c4c6c70d8a1b246468c5b18ee2e2c2b09355001e2f6a025c1250d8a02a419c86c70d92044c011818905ae073402581ff06f10b5e3858519270107fe36686c70d9229a486f8a9e80971b1c364811306f21b3430e81ff2ab6560c375804b2be2581456041ff90ee29120c4c6c5024a02a402c8871105a21cc41b88230672008c364811307521b1c35386ad0e261c4435582d70b6e07341bc86cd05c607fc0c48b4309a253949e185670a2624f408e82e115910b8e366805910e220b4439883710461b1c35386ad0e261b2438886ab16ee2db426894e52786159c289893d023a2e04170c33505762c1a16bc05910e6208c36481130c3a1b1c10181fd18ce0734aad837902123d0ca5f8b1b2c0a15da0e6c9c525b2344c0da812f1a01049638986c9051a5a42054c1250151001e00386c9022a1c4c3858711039a334c3fa812f04370c5c66741cd825604d422d8d0c800f1b2408a80070d4e1ab43629417229e0ce2003c0930e161b2408a80070b3e10fc2ce86c70d8a1c440de9163015200ac00c92570672073415f84b3236636e406a84050046447424c41cd8d8e1aa435386c52689001e04986c70d521a9c38586c50882166c70c81bd000e3e420dac7130d923b744d841259a1a1c4c38586c90e22149409a81b50fea03ac0e640a99a1a1c4c38587110a4a04d488687f481271b1405491530436024a054c0a9012608f468a82d70e261c2c388910d026a2c8a054c6c901261c4c3858711228a02a411e8125022a10745914125847a345438986c9024a57b40da82d6824b08f468a812505af04bc681421b847a35e2054c0b7016a1a9c356821a81271a9c3568093016a02dc8a280a904370ed41d691bf065d02e668387130d9204d42d38cd7036a04940e640a9812602e48a287130e1602a41e081bb0a4902a636386c50d9231fc96b81090f924514356870b0752086cbc182d7022a16b405485d10fda1f5441482e319e208fc09982e085c71b1408485d10fda1f5441486c7047e04ec170cab51556171c76542d78d8e1b143648c7f25ae0424669812f199d086e36286c70d9231fc96b81090d4e1c4c3558317036a06f409290152bda15545f0811505ae28dc6688143043502e636287130e161b243888d15025e340c0da81252bda045488e8b2281271b1417186c70e16024c0ac82e101760bb420585cb01721672205c6c50d8e1a9c35687130e161b2438883b5075a35e496b8c7f02121fd4437832e81271b1417186c70e261c2c364871101260b84176840b076a35e468f92d718fe4bf42c7440b8126102c170c6c505760b8419c854288171b1417186c70e261b2405d840b226a4bf497b9691024e151c88e85a088171b1c38586c51a5e1f2420582b32a81024e04982e38d8a1b1c05280a3014e036406a85ed05c616ec2fb81591a0e17ee2d38135221a335a2fbc711065917b606c80a30d8a0ce468681350a4a44349b345e58c321f222e8c6c70d8a2f6c59e820314f90b5e3628a4081271b1c35486a70d8a461c8cb82e905ae024c3e444a58d8a318205cc0b7014e02e43548711000e12922e5c6a90e225e72196c32d004516ee36393411b7208422d6c6c70b4e33c4683812b2eba334a2d3c6c70d9204d40978ccf0f1a33ca292c52519f116860978cd28b1f4bdc08487f48aef1b1c56c8a7903fa2ce22a4c18119a5151e36286c91a06060466745438d4e1ab48b542d78d8e1b1416b4525825e343228dc6c50f9112ee362870d0a9912a68338050894b402432c449982b2335a236c0b725a5116e18b8cf088670944931918287b70dac8ba43bb8cea021c22d422581fe0892113c6d90722088411390ee876302ac1ae83da8727080c86643838e0e0184101941e83df07bc37d407b80f6020454982f921564aac732815312e90e068c681c306d626aa1b6c3650f4d030e061826b05b10d9e08a8f770dce392a1a3c05910e61f3c03c912928390d0633585af0dca0e02180d08b08ee510214ac06700d2488213bc2ff24cd020e041866d029e054c0ab806506be55b491884872b9a30c4a40825b072626e435b924c84e759dc0284113822609cc1b2935d14de47dc069826503e109ce089873d00b221cc41b82952a0a0d7cac78567027e09cc13b85432f9e134c6344277852a044c39e80d300b221cc411823d0e32058413b8c6f190a420cacb8c5284e701e4089829506be08f439e80d323820c0494982732f26156c63a429580b2034c00a829500f20c041a3834117f50d1e02c855b17e60d064f2805086032c3c2ad8b1c852b0c0402c88730226034c35e8295166e210c985832baf660d0214ac301052a0c9602c88730f9e08f420181f7068d0a56180867102260c9449a8294864b0c04347805886030054443428996162764bc98c6c8227016443980d30d7a0db41448a23022631ba144c36d06560c0439e8015064a0a2494983672a0a159c115805910e220b4439823d01a61af438c94bb00f20c7c1c186ff2d310e0e0b08a290a3628ca1b6c7070e7a0054192828906564a4c1b395050ace08ac02c8871105a034c1ac8c6f18f631a418084d7001a22b485843598fee01e2195c05910e60c9419587030e0e01e41b693d90cce4444587432b864a016406988730d7a443c42186ff04e5046608c957518d1))))) (q (q (q (ReplayFast.packedGroup 6 0x15c6b18d610802142c1918cf680af106436386c504760324152826300ae1d843e582d9073a05ea033c0a900e6106401c806f000e10f46b58d2f017208ec06480570eb61d7487487672f1e352c0ff82c71a5e001c6b587130e2207ac03380db01ae34541508ccb25c6471c0b58d0480cf019c9148c0f0f6102a60398419007201bc00387130e161c442f080a9087a5e346b58d2f017208ec06480570eba1fe4b8984171b3e00741e480c3164613bc1f7846908de332c06b808b258609fc5d5829881871b24a6c40a980e611242f08124812f132c0df900880e71b1c36280730c8e02a46d2407380721b1c36285910c8e34540978d790626340a01cc039012e178400386a90d4e01cc0c484190876110430c8d992a82363c6b582c9079608ec06492390eb61d843ff87cb07fe5cbc24d8d9f1b5201a45a880c31a29062601c97991af2001c389870b0d8a16448b040c5800e358cbc78d4080e700e403786c70d8a4c146974039812e1784037800700e6031420c80391a3634bc6928d2b0172348c1e580bf0eb61ffc1ff849d1a6217fc0c48d16817f001c68d8f211a2e04cc68f831719e500e6062841900e6025c2f080070d8e1c4c38586c5007202fc6b18d991b0208ec06482a900ae1d6c3b090e90f965e3c6a085ff1b3608240ce8d551b2e019c1608b510786064468840bf8072025c03980c5039610642f08007089202fc6bf8d61055208ec06480570eb643a40ec8d8d2f1e34fc2ff8d91093a11d42c58d0e83b306ac0ec40bf8832178400383cb03ba357c11882331aba34d42ff8d6d0276342c135821b017d09ae15b80070002069c18b8cf6846300e420c85e1000e08b43ad87ff21d20ffc07e849d1a6a17fc6b6422d8832001c02b813b017e342c10dc1390462336a0eec23b00a1072e20c85e1000e36946b38d95007208ec0648d8b00ae0f2c3ad87ff21d20ffc24e8da70bfe351c07ec1dd27e1031603986c70d8a03143238da4818b003421784271b0d01ce03780730d8e1b1421e864680e73694054978d1a5e00e40038d6b019208ec20c80570eba1d9c389870b0e22131403980c502722c8a062c0c50b1621bc6d485091a0501ce389870b0e2204e459180730c52031609d8d1480e734bc0038d6b0d8e1c4c36487110542332c135807329922c22054c0c50019025e0928d85012e131400680a9018a3692054c4c50e2216446098d1500de34bc01c80a8812f01bc38581251a5e00e46c280071ad61c4c04b8591078634541cf80a90d922fcc363843b1b1e00341f28a1d17d9025e07e806f0e161a9c39b81251b5236140d58d2f0072001c6b5823b055203246d281d91b32128c64480c50396025c0ffc2091ab50766213849b0f1d072e0038d6b1a5e36146d48dab019208ec01c82a9033b06ac24f878e817f001c06480bf197d03f62c58007024a35ac0378d2f047603246c280b90d8e1c4c38586c51a2a0f0c05480fd0ec21f2c0c8d1c904c205ea07ec057083247d2061c0071ad636141cf82a90d5a1c4c88091c90186356c1308ccb058211dc06b80fd06a502a60ce80071ad60aa411d80c91b3202a402b878f0ec2127424a87cb1b56367c88086551ab5049636386c50c7d038684d966881431c2c16581bf28d901be037861d024a1b1c35486a70142064407081cb0c325d7410d41cb829601ba070c06f0142076430e80e1089106460b6861d000e1b1c35486a70e161b1436487c90302550430c84a7062208b419c9075039602ea0a5c6c70a35038608e86c9025604bc0a580e10229052e2c88cd281c308f40b6861d0d8e1aa435386ad0d8a1b24bae92f70322186419a80ed0c9632ac84d84a70296476a050c0a100de076421d8007002e359a037c1d900de10f421d8da501431b1436493e880df076420c81250e261c2c38880a11b1e366401d83cb00de2c8c0958d03062e03820d7cc25042103860038d6b019236646a58235056a36ac07091bb1ab503860d787aa80df001c6b580c90d8e1b24bae8191022a352c97b826102ce3c84070875d1be21d9c6ad806f0506332a050c1d90d8e1b2422092fd03fe4bdc08e812b014107fe36386c90f1a1b1436381250c7e17840ec841903fe338c667803b000e336c18b818919b107fe36286c7024a4bf40ec8441000e1c4c385833903fe0c4c8af83c283ff04e468041d9801a5e6405486c7094607364d7840e824b35bc00386c70d521a9c3628d5d007604946bc86470c7e10f422084190bc235c46bb81cd006a186c11a8f21244a1d6c24a90e91ae6401432a8d50839b1c4c3858711009604e43fa4189846a0a9c7128f20824b001c6ae801784820142003c017000d031621b842f1b1d001e003800d0d8a1b2461585391b1610c46d240b9807600e469140a983b210a471e4017af32001e003801700ce009c03192492671012e02387e6800f1c4c38586c90e22001c025811501260ed420e87f4812703648b6404b800e024c0ea816701b210643628339236235f40548cc3051a533c0258d77087e11046b88d7501964e9489d803481531b1419c80a9009635da054c419087e11042c38feb1aea03146b7404b8e261c2c3888133027233e443787f4800f001c092804b1a0e02e42fd404b8126001c36280a906721b2402581cd05ae06240ff8860839b024c00386c501521b1c0258159039a1b1419c84bb0311) (q (ReplayFast.packedGroup 6 0x16443a823d1d82019c05881f71242003c5d789eb07a62b5a033cb8300d2015c650805910e61f3c00a8ca30172003c033805910e61f3c8678096817300043388b1d00a21e84054d67717a5025e8cf8bd08107000400786e30e8a08f4336920127da29dc33b868528d222142b383691db22cac17481cf14725c842cd81c10c1e4f9429c4073800236d2034c00f00ae328400a8ca3047a01a4039806f016207dcbd1880e80e701a475f805719420054651823d17a20b44518406f800240ca034c05700f23282033cb1b15ae419c5294057818209a400640538e8a0d82025d535163900f613c8992807716f4015825d05fe09dc12594f680730e4417c954f08065b640419156800f12c48f2400180a2012c01d8001007200f402980070d8e4bf42f086c50d925e8412082351a8a352c01a8d330c8e1e3419c8cd9027204d40958d471a1233d421f83ab22c634fc6a08d3d1a92123c40981ab2211014e02580070d8e000401e803b00721b146b28d4f1a6a08e46b586471ac2178400380531ac6204c3d4880680a7001c21f8d67000e1b1c36481390f1a336a025c0010072001c36386c5009608440f2915904c2495c019804700a2014c6b28d35197e358466d8239248611cc2168d6b1c0a00346b18139087e359a029c0510096079492b804700661b1c108826122b200ec00080390d8a090411a8d45197234fc66c8d4b248611cc21686470eda381440f8d41027241542fe843f1b4d012e0008051007b00f411d82351a2d00f60038d1b046634d201dc001000e1b1c362863f0f9235ac6a5823500a1000600386c70e261b1438880010c7e1f249988d6b007600f469782990476295a01ec0070d8e1c4c38881e3035d00ee36382610422001c6b58d2f04c6356a00bc54d0f820142000c6c50d8e012c01d821100a6005c2f08039007a17fc3238057083200046c940578172178436386a90d4e1b1430a86470832015c6cd8d911a62204c8d6809680af014411d8d251a46204c883881d0979012e029801700721b1c30286111b4236ac028823b1af234bc97a87eb06220c5c6c78ccb1b0a012c681403b80a6005c01c86c70d8a00ec6c98d990bfe191c6cd841900a208ec6b88d250fd60c4418b8d87198e360467e804b88e6069c238403b802e00e401d85ff007b5e945d4403b84c2014c2f080390d8e1aa435386c50c2a191c20c8001007a364401d8813100220243b387632486025c66687eb1a6100f600380392f42014c2f086c70e261c2c36287110a9a014411d80571a3e35bc3f5804b198600f43fa405784c21b1c188831700ae33cc67d87eb009632d4667803d820a00f202bc2ab0d8e015c6908d7f0fd63b5c66240578556123cbf6847a8003001cbd08da31b120aac0008d7506220c5c6c181a719fd014e00b85e10072001c6b58d650c0a17fc0658d631ada10946ae8311062e357c67b82b7034e00046b040178072001c3638711002e359402b87eb1ac212240298cbe80af001c00b8d1b047e0142029c473047a129201cc053007201bc00380571ace346c6b0823f0b8e1b1c36286c9267d015e00b803880a700e436386c50c6200e40b6861d00de001c35487130e161b1436487110d5610ec05c80570b0601a425382c900ce178402982a10532035c0f580bb2eda195412b855307ba01cc2628591017e0f0c0548165018602c431283890a91030e0da857281531c440038713054205b405481c10102053401840bf800e1c4c388806f00ae00e40b682a101ae474418885248153187436286c90c4a06042d0854680a710ec02b805308ee1b1c36280a1801e05ea039c0071b2e35a478d8d9c80a710ec02b80690592129c01c816d00de1c4c38880a1240602a403980d700a6060c05d8591003a1e040a89192815300e411e86c51651028603484a70b0610ec01c816d00de001c36386a70e161b1436481130e6e36c40bd8159073a30d468d8d251a0e346469680bd01ae0a94120819f09360fc4039c00703b632fc65b8263197501a621d80390c3a1b1c35486a70d8a18543e44067829600e202bc0390c3a1b1c35486a70d8a179201cc0730832015c220806f0172001c6b58d2f012e1d6c3ff80390b0610ec2208d991b1e0f2c20c87130e161b243888da909360ffc1fe85e10a1e340c0dd910d1646019c25391db0596044c45f8b4880cf0c8c07040578d521c4402b84a1094e196202bc07300de1b1c36280571b4a34ac21e81cb0c7d015e0398419007201bc00380a900ce02e402b8069017e02843ad80c31a363c8468b40c38832001c04b8d35046608b2050c0070ffe43a406180a10476032404b978f0ec207b469940c3800e346c68b8d19046a4012034c419000e04943ad87ff21d201a468d8d251a2e030c0648235056a0b2c69840698832001c03480a19ac634d46b083cb046603f2034c41904765e3c0628d3f07965cbc28383ff1a86352424e80690142353202bc06f00e600e405480670172015c18880bf02763432092c0070276342c04b8d06817f036c6074057858e106400387130e220a6402b875b017e106409d80070d8e1b1438880971a1606c45d28159065a05ea04bc23b2dc1015e00387130e220a6416384190ffe030c02b8d531aaa141cb978d59012e355a061c4191a4a348c1e5972f0a0e0ffc6938d2d093a01a45a880a11a61015e3ff8419000e) (ReplayFast.packedGroup 6 0x42f43a080b7242a0aca06fc6d902520a5c06f81df0bd6284c09486d9052e037c0ef839b217a122c1538c0f1df20e5c26641df81a615f418340df851a132c06f881720b6077c11f82b58806190211fc741056a08fa027c6d90f7e17d42ff804f2f050ad6185868c851b19bc06f8a13014a2d3409481df052e1b643a081eb051a4cc415a844504c6491c59794d90ee10ad600690c51c21077e09486752781037e09482b50a6e0034094829701a600e436c80df0b22161c0e990bd28ce077c32a82b7210a415c7fa8f0b0a7e3fbc2128fe4856f1bcc15b40df8252034c36c80df0b0642f416386f305810b1ebb3883122e61aca160d085056f0c443b442b589922cfc23c88ec854f02ec5d595f4851b5864006881701a61e4470842219c5e10d20dac533083904a61468a130db21d04b8b81290cea01fc1cb8797036a16742bd80bb044232cc164876884431bcc2089113044104a614697170a6e1b643a080d70f2e04a42ce857b001a06cc7f486d904120a9c85a82b18de6181435942a78db20a9c2fe97d10ed10a9e20182a6825304a48f140d78a6e160c06b8f9509990aa629b86d90e821044153c00d0c823ed4172428d8e8209ac14642a1889e2002149cf811eb10a365098741215e09fc06b81f084ff4d3c2cf405fa2521fb40fb805e84f30d74125427181a600e2000c0012b2509b60008ea484d70004387426980020cf2131c001200503a600080e884b30004304424b80023942120c0011c6508fe0008fd0847300049eb423380024662118c0012089013e000804e845b000439342258002418a111c0012041086e00096f08413000440141ff80021e820f6c001044507ae00091d283c70004a9841dd80025dba0edc0012e7d07660009732839f000448f41cb800239da0e0c0012cad06fe0008ef28377000494541b580023b4a0d7c0011d2506ae0009078834f00049da41a580020f5a0cec00125d506460008292831300041d94181800241aa0aec0010b290216000871680a7000435d4043898a010c33a8489010a51141de4043a112264c336805302ba120402196e52efe413452540438cda1224b4f848108ba010c0c085310889060600080072e26112c27e860882bb19b4240845d2f7a4ebc29a86b51ebe0624978405380a6057428186b12f7a141433684810cae1954244800f22b211dcac386170302292a0aec5032f7a19b4b4f848902ba41bc0bd8045075d057600081eb104d014e000866d0902195cb4f848908ba010c02984ff275e18240c0844722b20572029c0010cda122402184810cae1954b4f845d08b213f457d942304b207ac7a48ac500a60ce20c4c0070895060e5be8105145d060621d932c824f44343c5812682df19bcbe38a9304ae15fc5a784aa82d70be40b74161800215120acc00d1fbe479c7f141519fa64dea0a6c00118e503169cb8437253d01268408098807b5ea40244039807200f4062874305be0cdc567814d06c61d0c949804d0e46260c0a8414d82b2178401c814d018a19049ca4159807a00e40628759007203149ca81590c3a0b7c0a6800d193a2e0c5e9805118a60f14101900682b300e431a8c9e82a303544d1414d807214dc85780c597f603145c140fd86be19bc12b8a9300f626a414f40c5818a03f4130826d0dfa0e7401c85bf0cce08140a68c6f02120cec80c8309001a1f4c29b884d0dba5bdc108831905ce18747b884eb2869053601c853301fa08142df8261073a1b74ba0861d04220c64173885d1ee2052e3f7813b074904be03d861281fb2c7400080390e821c3c01e40e1acfa0142062c0390dba32741f58568815307f416986c32072412a025d12f10f61fcc438902b10e61f6cb4594c3231a510c8a381a3034a0ac4066849f113500e60708c9d007a00e4650805910e61f3cb26840303ee2e0c8948bd280732c74062817b0b5e19ac18c8ca100b221cc3dc8039080607dc864865b009657fa01ccca100b20314097817b10e61f3c01e80fd194600e402880a9170504be0628bfa81fb328401e80c502f60c6402c887b0fe6451c1d08369074a070c5e9835f05f20d4412e80910805038607e80e0824b4a4419940fd80a2080c5c140e19706038406285bf02f6328402c88730f9e516489480ff018a00f41b2874f0cde327c5e985b500f60dc4219839481c300f406285bf02f60d9465086cf224e01445c183c50c06021ca228bd3074e0dc2062c0c5194200546518b83001e12a45e940c5818a003c5e940c5818a2e0a064c5af0cd6196c983851d154d0316650823d193a328400a8ca3175a2482061c5af0cd647cc32d8461003a0f3420140bf86be0be485583512db2096c0a780ba8173000437186092cae03ec0c94069844a09c202bc3e90019015643d87f310e61f6cb3f91472fa6597a01ec055001a058438c805700d200f407880b080d328d45c1805709ee31ba01ec03d0a6228ac508405780ae2fec6508055001a2e0c03486dd2dee18ec64e4069946a01a402b805106320e4a04bc6dd2ded01a66508a351706015c02a800d084632743a08069000216fc082805502c2015c5fd83c5038e36d44528bd280d301a402a81610dfa31bc642910f2a5901a6082874100aa058437e805717f6071c4528bd30dba01ccba08051254e187442f4067a2c6456a02ac05500a1015e5c1806900ae328400a8ca30dfa))) (q (ReplayFast.packedGroup 6 0x53c01c816d01b20594209926b098231aa0b6c14f049e4e720afc0ef0086051403c805910e60d949ae808710f61fcc33a815f28b203fc08492d9032606b40b2939d04a212fa0b2c1c3059e06241d28bf282bf016443980ef028a010c03c87db0f9e017c0af86cd06ca4d740fb820303ea29d4375803915a20eec12a8a090061057e03c805910e61f6c3e780ef028a017c021811306ca4d744118bc5179e04247a1803915a20eec22f811714e50516021841d00f20164439870d28b104c62628a0482531c14112411ba68252a208bc2550e5104461b1823281df21dc444805910e61f3c599800f15ba44a403c40e38aa600e206fcfab00710376815860081af1af44218db729ad031611e828904f502f688a88428177198c46440ad822600e402c88750d7a36f413d92052aa2156cbda8a90813f4d8442b4071838e041424b40699ba207dc034406586be055cb18944f2bd9013e0a98257007e093432e81c90b6a5c3201ac6c3110100ce0bb968a805f003406281af1fcd00a61ae956503e5001e0278537001a00cc0d98029009e00d429b800723de00bc00e8065210a083c3b48fb106221efa032c04f006a14dc8f7801d005e47d401480070de618d430282130d6500a601a8033009e14dc00681b300ca00a48f74065857a00d42be857b017603540278587006614dc0068533000e06cc8fa91ef005e00b400e94d9015a06340328071041e176a032c04f0a6600d429b8033001a06cc8f794d923ea019400386f30c6a4c4410887fb06cd019603280a5009e00cc9c7809f0ce20aa204fc04f006614dc006848120d206ca032c033271e00d42bd857d0176019433693c280cb00cc9c780350afa15ec05d8065013e013c3798035006614dc0068533000e084405e91f520d2120c06a82b0817b084408a8f7b0ff63a1204fc065009e14cc0198537001a001c038c211022a088448186ed0ff618bc7c3842d1f050196338804f006a00cc29b800d12fe47d40d94035a8ce1b6485e8033009e14dc00681b30db2415cacd908506160692019c04f0a6e0034299800701a61b642c190bd28ce0374032811529b2059c8f3906100e2076404f81c100a64bdcaf5811706160c740198e0b1f5a3ee401a94030ed5027e027853700ca14cca6c858328ce129c069906100e216bc36c90bd000e07648f3811502ce037400686490b7a19440d7909d0316121c26680bd056e382c7bc8fad1f0a3ee2038c0d300ca013c29994d920c204542c19467094e1b6485e85910a6e0d7c10c80710a5a19240294065813e013c2c1931b0db242f42c8806501be1b64027858328ce027c00390bd01ba1644069874101ae54140c68165282e1bcc70f8a5681bf1b640278583013e4c6c85e859101be01960328063072d01960c680e300ca307206fc6d9009e160ca3384a7013e001c85e80dd0b2214dc06980d7099a06540c683bf06be05943168e4106f5027e00386d9009e160c85e946701ba14cc04f9085083a01441888e2c813f013c2c194670a6614dc3799057013d03761c38fbe813f0444006404fa0b6205c36c8741009e027c06f8fb4813f013c0288007215e0b9c82d809f0db21d043a687e3248e1ae417e830d061e00749f98e1d1eb1013e0288007215e0b9c8fb809f102e18743a086e50236013c006863b0e9a132c26180dd01de1a2465940ef801a130c26584c523ee034c01c86ff169246cc80484f10a5e32444af897d0ab6145206fc68b0bfa05fc10440dd9cb208a49dc404fa0b6205c20c829306220c3402782b4815b034c36c81b70c5a5f9c0af409f800e084404f80df0235027e003821121924d3406983770afa15ec04f8467102e001c10885d50bae1d0422882272879027e26482a70aa1001e003809f015a416c40b80d30e8203743df9467062203bc4d7812924f219bc12586410502464c32e40ef800e0374a33857b0f7e19cc07784c92d3e444a077c0dd013e001ca33874124ca1a94056820d0af61efc82d84cd0626284408a877281bb001c04f80ad20b6034c36c8741094e03740988731028a49946d9828123e65ecc7ff84c90a9609b427f80ef061e38620a2c0ad102e05143408640828b04c404f800726821a2484b413181ba02b43a0859a81bb02b400384a7013e1d04714858b01b64c6c1bb934108a222ca003c0dd015a027c40b80df135e04a4003946682531d0425740df8e8211443528fe881bb046c056c533013e02b42c88741032204c429b858301be519c253800d02521bcc3158145099a03743af8050828b02b433a969f072d04c61b29690825306d42998115013e14dc056858301be00340948e7f08423a1a094c16d0db202b42c190bd0a6e14cc1cb9085062204540b6972d06fe075a06fd4671fd2479c82b86072e3226ba056c537015a3fa420a809f0a6e02b47f4868b039902b629b8128813f02b4299853701be027c06e80d9014e028c0a2840f23f65364bed8537001a14cc0ef86f30261077e20e8220828b02b429b800d01be027c06e81b2825306cc00640ad81be027c06e80d92e29027e06f82bd013e42bc176409f81be051436c8741015a02dc2bd809f06fe04a42ce837306ca0bba0a2c537001a0af40a28029081e077c26681b283bf08b41764145857a1b6405d84fb228904a698d94670db242f43a080850a6e04a405d814505b63be2094d4670db2) (q (ReplayFast.packedGroup 6 0x272c313802390e61f3c083402180861914aed4013964e0b4c6024009845616d437286e300261ae400480150d1a1a0439e80d303ba42d40bd866f01ee1e42004c22b001202e402a822b00260be46f6800906860bf417d82f10d72016443987db0f9e16d4010818d010e3c94181830503ee03fc01180b106ca03bc450824504a202041a48c19027e11b4041408780720164438902b10e61f6c3e78875047a015435e8843015a36f462280d918ba2fb41b280bc810737b40af866f0b6a28b45958fc8804308ac0098ded0cde002417e82fb05e21ae402c88730f9e06ac0a0830303ee02c413585790a560d94181830503ee03fc09b400980261ae411e822b0b6a015400484f91951002600985b5052a0084041800d00de0be417e86b90dc608ac004808706ca276c07488a0810719b4515813118310026115805900260be4004802100de020c062c05518f22fcc5b6819f143d020e11e8527022d0086115805500260be417d80090cda0bc402c88730f9e16d43728fc702f6117c11880c500f20d1c1828b0d02163caa004c0430b6a0a5400982fb05fa1ae427f800d0456085400482f900a21b943238021036601bc19c89db20921ecc0b184b906420c749ee8fe680431b9411580430c8e16d400982fb0cda0be4178805910e61f3c0288fc702f6008422f8231010503de11586e50226010c0da402180aa2c94ad08b8c802708ac009802101731b94479817a8043008402181130cda004c2da86e300a60164438902b045601543728131017219dc6548129289102e62da92f1236e576427180f701f602e41804129804213141158043022601546548c8b0ad6422401c40b9aa3605ea010c0090dc6082400985b504561b940bd86470042003c2dc8a60804319b4009822b00aa1b940bd8647002a08c40418ca88027014400980210086031a010c021002601bc11e822b0dca02e43238248822f015410b40b9822601bc02a8ded0cde16d43718053026228ac08b803909c603ec05c92ab195228f46458c0310822f6205ccded0b6a0d9404380b8822f045c094402184560154633801300860d2a009c159002608ac02a802118cd056611e822b00aa1c1c010811303263122009c5b50dc6040c01080128207014c732824d0206459a010cded0cde16d43718053047a08ac372863709ba43ec26d8177106200c405880471326191c0ac401380aa08ac2da86e300a6133c02c88730226004c1a1866f00b221cc3ed823d0b6a01540d595c3036e008433b8bd90346300a0dbc1ab00aa09147928bd905e6597c601410386ba093412b81e28027044c11580550686208c3e785e100a21af463c8c5d17ba323c5c684f509e60bcc10086d1020644a41f0886b03f216ac00941b58c8e11520d9c5b5052a029405a825114b90586006866b0dca0ce40b040d780b221cc3e7840303ee13b411e832501ad06b60e38f38834b170c4f7419f876e2efa02fd12f10e61f6c3e7892100be43f20ced2870071064e02a8af6831b01545ec4001aac200020c4c1890225062e0ab817e8313005402186710dca003411e822b1826191419c8fe282ff0d7c3bf91d882ef136426d86b50cde20cc326405580aa1994175807881df19bc14c841b053d036610a8022817b42341c08b5a80cb067412c405581b20154032800f17e1019603280d9176a318c254807880cb015406c801517e1015607786e5073a019425b80bd00aa036403c817f02ee313c3688603153505fe06c80b121f201620bbc0ef02db19bc07ec36503d5019606c8c6300ab08f40328079225e419c17980551241019603280bd81b22ed2032c23d01b202f40778a9306d2298c442867724f61ad42b3835d049613fc62585190b2615ac2f1803900ca285a05ec23d017a03f40b680bd01b205dc5da86fd01de19bc02c8871205621cc41b8849047a036417c8a9304ae4aac1b4813f1d6a1e9433b865d089a49ac01c8a8d016207dc2e685f92222285a0bbc11301de19bc0bf816d017a016443d87f310e620dc11e80d90e5a2ee40bb82f9255604fc0c4974714362a3402795e30071062607788470bcd05fe0a680ee82db03bc33781ab0e0202f402c88730f9e044c06c86bd02da1cb4421856116ce44a41018a9a82ef044c604416d817a08f407e80bd01b205b4383855b00722fc4077866f00b221ec3f98871205621cc3ed8849047a0364a21967f228e068c300856703860b3c33b85cd08a607dc43f80b082db1c0402c887b0fe621c481588730f9e036407782610b7e1af45f894432cfe451c0d18843093e03340cf82ab081a50dc79240fd8ac225e205ec0d9188e036405e816d05f203bcbe3946b02260164438902b10e620dc424823d0cde003c955812f01fa2a3409f804f03ee315401c844d290a17320b6c0d928d6044c02c88730d7a2a544218b6f2ed6594c11e805910e61f3c3ed80bd01de044c0a68bf301b251ac5b7976b06ca0e0455240bd81b202c40fb823d0bce016443980d90d7a1994bd180bc82bf028c132414585f25594a7d8c1c81b3036437285bf0c8e05144d7823d01de01bc0acc33902b105160af80d900f208f42df86e50c8e0ce40a2416585ea1d420afc06f01dd05163868f7c81b301e402c887301de05140af82f901b203fca2c81f72829036617c836500864d74043805910f61fcc43988370cea4b640c9903f027e) (ReplayFast.packedGroup 6 0x3214ac41f00190a4e291800c851b0fec00642898a761602141c53b09c50a0629d90c682c714ec0b140398aae00e213dc559007109b622f803884cb118c01c425f88ca00e2128c5750071093e2a7803882b7056c01c415782ae00e2124c4df007108fe270803880f71b8c12f406380c601ea11ecc57001908de4fb800c8467147c15c422baf6611f2114c1af2889089e361820e844b4f4c01c40e58d021b7c0724217842e0892110c70726d5085e1108443042d08960988565025d088601c855f025d085e02c8563025d016e021800d0ce2177c431805b1fc5084e1f3800c83f307cc2a6867503761fb406241f58cea07aa077c141040a056206bc0bd01de07e404881f501ae19942e9415582aa00e2004c009194d060e004818280bb002402e408980120222107c009100904860048120841b002414d420b80120df2104c009195508060048a8483f300245ae41f5801229c20f9c0092c45078e0048cee83bf0024a1441dd801249620ecc009277d075e004900e83a7002415641cd801248d20e4c0090a410706004911c836f00248ea41b38012101a0d2c00912ed068e0049556833f002483241938012259a0c6c0091339062e0048940831300244d0417f8012325a0b8c009179905b60048b7c82c300245d0415f8012301a0acc009160905060048b64826f0024626413180123182097c009148104a60048b3c8237002455f411780122c42089c00915dd041e0048c0a81ef002465840ef80123192074c00917c903660048c9a81af002464140d380122eda064c00915bd03160048be0818700245e140bd80122e5a05cc00913f902c600489f0815b002453e40918012290a043c009162d020e0048aaa81030024566407d8012296203cc00914d9017e0048a2480b3002463f405582125312025c009165100f61a794dc8047155401c401d89b200e200ac2f900a5002603c8015003a008c02a97b306ca002402c4015802a08f401e804b00aa100c0fb89211781005602a840303ee00540258be322521f5c43d803d00aa00740118403041619bc00a800900a2325431385c118f901663c285b326f6058201ec23d09ca0154011801d10ce100c0fb803d06b1015602c801d002a012c011800900aa1b943e48ca917b2017c2a6405980aa012c011801d06ca005400486e50f9232a45ec854d180632541b5918d14aa21ca00ec059003a0054025802300125ecc33585af08060ca4553808115a61164720808306c6044497b88a100fa456442b8e43016a431c1dc95ca8107002404080230b5e19ac37280830bb257542628644810700242018e41002a020433585af06521b948ab96e51c860b2c28040818096005420181f7003a08f406b803d802a012c980807912424c9200ec0150096008c00486e5007a007402c85af08064d7c01080c8807b00f402cc08300f100f6011801500960024372866b0b5e100c01090c90192455c26c96e5173600f405a87850cd61b9400a85af0806002472083292c690056372801502260164370808102f619ac2d78403031243248ab8b870cb5020602c80150dca05ec089804b004606249af853c80b305b4011404b809629bc011804b002a0024372817b0cd616bc2018b7915e9012e011804b00b2100c335835f010a59342d797b3031643240bf814f0102030c12e825b01222d240e98593088a1e7c76840818b5e19acbd9800b278602fa02cc02306be002400782f92f96021c0408058810f1b94007887c81032a3412b807b255655941b88153010d012e011835f0012012c00797cb010219bc5468257025e01ecab292fd06e2021e04c970d1e1a48ac0b8956d285502060258059801e221a025c0090681008e00480810096008c5378086804701e402c88730f9e012c0d28079015a02c40fb802300b102b602580ad08060204bd98043022608dc2d7847d2bb618740fb8079001248641418c952dca21cc33b87cf225211ac18494691776042c4f440ad80121b94322921d00970204025866f0226241c1ae86e5002a01e4004805923ee21cc31f811b0f9e07c405280ad008630740068c1306723f9a056c0b123ae0632025c04b029a0202025c07900aa08f405c804b015a28fc63c9329063d012e02c8873104601e402a80c5009627b46578bc88097016406288730f9e01e402a87ed2d6a2dac02589f88173016443987cf047a01540048079017202f406c8c01173a2fd489481f701a602c206cc05900aa01e402583b717b1034e040866f00121b94021800d0c86304c1fd96888097016443987cf047a01e4040826100a201544f6912903f2012a05ec07900aa0f7a05cc055195202b60408a9306d20d7412b805910f61fcc02a866f1d6a19dc2298c25059e0e8460140878cde0ec2040c0790102020e02c88730f9e014402a86e502f62c84007967717b1020600480510dca16bc04081fd0106021c010805910e61f3c8948bb513de159419240878106014404081fd0a51020e040805103fa016443987cf061216bc00486e50106008420e4083810201440fe805910e61f3c184808306061a7443a823d0d7a021c93684c71b6e0f44a3f810b142d021e004808100a207f402c88730f9e0c2407f89930681020e33585af0012100c5bc86e5090902062d7800900a21b940408403164e272c01081f70c4e5f5ca534081816207dc0048051164e)))) (q (q (ReplayFast.packedGroup 6 0x13142cb8567038609c49f481c1022a3a2c02c804788d24d54a008e57104220ac226848d21321e1c3cd87d70e8e5f3c09e800901965484067881b0f121d9c0a3886d02f1011633881cb206d00fe0808456807704c4138855d0a9a1b0c01d8701003241b401f804b0a9a09cc01d403f8e7a09ac13881310aba00ec2a680190366531201ec4db15f6049c38a8276807700ec0628131001e02fc01e82e700961534028812f0d8607f43ab806d2a46347201ec2cf0136073201dca6f01890066138803b007a1f3400c805909a607640ef854d0cc604bc1c2819f03d500f600c80590dc207740ec854d0e7a09ac097803d0732031200cc1dd0cc6006401f80c5028606dc0f5403f86ba241a00cc17f09ae07642d781dd0a9a1c1c01d8019049a16a40cd403b83ba198c07e4019818a05fc26b81d90a9a04bc059854d018a0bcc0ec8bad103100560448e668023004417c92ab0032184c00a80ed008e00fa00ac01906e2095c1ae95650c2607dc54982f9255653f4337816b0012004410b803b062a3c344548243030200542da87c90a9a4bf402e821504da035c0ec86fd0f8500ee00c837104ae0d74ab2854d00764504a0b403b8032184c0fb837105f24aac1ae825729fa2a4c337816b0012004410b80f3064e5cd41d3819303b2040c2da863f0f9235ec3e1401985f24aac12b835d2aca53f4549866f0156004401d801900ee5cd4855816f1476099435a80e28077004401d82f92556095c1ae95650cde02ac01f80fb01e601941378098807f0be4955825706ba5594a7e866f015625d401f80990486019201dc2f92556095c1ae95650cde02ac008803b003200b40ad80450116029c07540458cde02ac01d802d05f24aac07d80191526095c008807f2156116432e86770cde02ac12c8369032a082201dc25700220d74022803b1d3e4f8a022c2f904ae2a4c18a866f020625d40228028832b04bc0af80f7038e17a20b5c22b02d5064e1368480831f06940c94183802e18c43238f7c82c71b0c02581310aca07740ae90190eae01340e6415d8dfa1bfc13880f680db01b417381cd19821d5a0a7c27103663d5205fc0a10cd6002a01ec5af02065434201403983821e72011d4370235002e1af8039007a02ac050804f0046077c2d7908f001602fa011c14500b21b04011855b0dfe0be41af803906a60da4008951b02be07348254039801e057c01e813f0046051402c855b009e03dc2a6803906d244b40bf41458a9a05140be804e828b013c0a781df001e05120a7c00f004605140a781558aba04c20a2c043028a0ce411b4145814200f40558fc30bba0d7c0ae81af028a273c0f2905282a71b0c2a6414f80461bfc0a780ff203215320a7c21f00460284008803d01560d7c9c5814f2bae054c7e18126829f3f0c28285dd0b2648c2050c011014103c6078859a824f00c412e8f4d0cbe12b493e40f58cce1afc10280ef12aa05b2078d377051103ae93e88a880730be41af835302a6053c1a880230ab61bfc01c80d58152014201cc03d015619a412d825d02623074408402382ae00f40118231003d008e1af8085007209dc03180230d7208fc1a9835700620b0c991402386be03540318277004616142c6818f0f02309c01880eb04460b3206ac6b50d6e497c13d403984a2099401c40638492097c13d404f8022012a01ec35f03d50046537835f029a007c80e815702a6035401e834d0cde013c008838d00c60dc48a082ed032a48c44ba888301320d143718065200208e427e828281ab0d7c12b92da817b156c02c40118cde007c0088612814b37dc27f403982ae00e2051c719018a04840af87e50a990176b9a81630146374c1aa817a809302dc20180b70b5e19ac3c280bd00ba41c40ff8049080a0294a4a405d816e19ac3c280bd0e8a47b404281f7009a0d6c0e980f1041a077410b805c817b3afc05bc0bd00de1f241048009009a075c05b40bd801207640288209009a1e8c2a640b78b46012c9b5854c81670e143e6409f809a198c0ff8095825e0314545817e8123045429c8c2b1cdd02362d182210ea501d603a8e7281130a7c73440759cce0a5c14a8e6d2e9a39a2026c075009a107203ac0ff0e8a07541b18f8b01220cdc04480ff03aa0d8c0c787451f16023406a9075078e03d403a80a703724d84007831506163324120828902a9023607f81d506c6063c7c5814d03721d1404a8251001e0a0400c81110119025604f814d03aa1d141b183c305d203fc0c781b9232e08c446382bf05763e2c04a8edd0512093c05986af0cc102ce07f8363031e06e41e191970512093c04a83350d6e1982048c3c7010a035414880b2809b024407f82b91f16013418d814d21b5024605e81bd016e4d2c3a2859d050a5cac07f85030d621ae400e8269024e02447c583630f6a003c23f818f2e5a5a52048c1830ad60242093cf4701fe0a7c09a8764816f06f418987450b3a0a14b958127014602dc0f69187182206ca0dec2bd037a049a15ec0ff0a0a160c142883f026a00dc3b242b9ae5606ca05ed72b03aa06ca048c0bd020a024207cc0e304f603e4b91405da032017215bc01d2e090ad600482030a9907beb9581ee8567128493e42b184da3f1c13d80e300565c8a156c41907f9003621c800c85530fdc00642a787f2003214fc42100190a6e212800c853318bc00642978856) (q (ReplayFast.packedGroup 6 0x5c00486bf00022fdc05c810705ba0582011c001002e008c007802b80220722011c54d001e014c011836d0061008e05080170002041c05180a1000205841798017020e00645fb818b0086001400481130cce081418182930fa61f34426882d215a00749488503021a008c0df872a804701040044005802e03dc02d8059000a003c1b2854d002e000403280230242082400c800115e2224c44c87cf14061fcc3f681c301fe59fc73e828d17ed008e024806500560164002800f06ca153400c80090d7e06fc0ec8045031e0494011817e80cb00ac002800f02ee0062015c059000a003c1b2854d00020064021867506da062c5fb828d041200ac114952880b7006402d805900021534004817f02be008e1b5802280b7006402d801d0ad605fa02dd36d003100ae371800100560bec19c8a2680b30014029c0a101890106104809d25a900fe00c91290f9a40ac179836b27f63dbc09f808300731b5485485670ad6037a011c0330daa0a9c154802321521c7c2b3856b0ade0aac06f813f27f64604bee81fb040e033401f40339b9200cc2b3856b027e037a011c89311321f3c3ed87f322521fb48f596d32cfe07ec0208101054a06640e840058002005c0078011000a085c0ec80490a9a04bc06280090d7e005c0e98709108a42448598022805f1c243f08845212205a48ba4005801e001400c80430c61001601c8059005e000400b80110032010c018854d05e618f4097805b003a16d4002826d0d9603e4029405b9cf205fa02cc039002e0004090402f8002005c008802f018900e600b8038805f0124017836b0063005c07b402f802e0fd400080110062082401781b700b259c419c9211035900be33a801900861b8c02c91f1062200ba02cc00106723f62018c019008600c200bc03b001e005c39e81ce802f005c2a68049029e04ba00bc01701890126000815e802f006401d8043036a00ec00c80430012082404e85a302fe006401d8043051a1b5c149873d04e20e449f0950509ae19dc2b385ef105e1442007c17b0003003c01d8019045a010c000845504fa191a007c00f000216d402c81d30032012400e804d0096153400b8051042e0ac40fe81dd2031005e00085b500b20064024801d03aa4d843c28211002e1b8c0df8053024a060c3238631061e515a02cca07003101260a6804b00b21d14088804880b3003c10b86ff009a1534361820f02fe03dc2b5809e809304c42ae86690dfe003c02682270a99011e00e9460800315a4000804880630a340bf402180320a8c02d4001816e006401d873f0ce2008402186f70d6a1abc00094de804b5e1c07840198032009402c803100aa085c023817e80ab1d14088401980a200640a680248033153402c81310ac21b0400c803b01ee1bf438487d7004a012cb3b8031801e0312012c54d004a098401882170032078ca6280c5033e00440fa803a804b15340bd8031025e016400c8bad02ba0092027c01102f501161b586fd0e120f6c3eb87e10f5d00c600c805902be011407b803b0062153400580c500d2013a005c66d0015013e02280f70a9a016401880191ba215340be804a808b15340af871900b2006402280c50242013c098856100a9013e06287e501c2012a022c6fd009e002c1af82f90cda04c42b080d48063156c13840058cda09b42da80050cbe19dc1228be6803300c40ee817f006200640228011018a01643838047a6aa1532022c663035500e602380c480630114018866302fe075c07b8047018a06ac01c80a302420192023c00f002100e6018800904da05fc36a81d700b21c0c33181ab008e057c05180c506d604bc01c86770e3e224c888854c8073198c32e82450071019673c812e80c7198c00580c480bf25641338936807300e42a6404780221cf403940318e0e198c2d7803100b205fc268805f0bba011407b856b00c619dc9ef8893106e150422684870902011c5534063806205fc02f804501ee15ac2d787070cc619642268119006201640bf805f008a03dc2b586d51076225c8548839104a1c1c9ac8663009a0484062800b03810116022854c80bf198c02ec26d1a5216bc32f82c50bba064c2439307008f002c53f403190ce5ecc3318059045604bc062854d0b5e538cb5a83990f9a09b488c865f048a0954938813f00c609ec11f8030808b05fc13880bd04e21bfc01d873d00ba131402281cf0436011c338938f217e07c2023c6c30012075c1988845022e4de406140458e7a00ec022805d098a16742b382710dfe1b0c0e0804700de027c107803b0e7a069c0728671016d011e08a81c10e7a00ec022805d098a16742b393e9008e016401d82710dfe395c226874703ae02ba023c73d007613142ce856704e2068c03981f5036e36b40618161038e011c71f405d808a00ec39e85390b36167c2b384c900ba070402f97c503e1017e04a827080bb00ec39e821b00b24d5406240458dc2011429c805d031a0e6a02ed3e900ba075439e803b039e14e4370857b0b164e3c2488dd5039a3f2a02ec5390dc2070408a809100ba162c74580371cf5017639e90bd2e9206c48754045838600ec39e8045038201742c3805f26aa5004415879b0fae01b40bc830900d601940fc800880db54140584065898a40da02fc2710e7a017cb5795050185011601d84c50e7a073c02281d70662016202ec73d0076) (ReplayFast.packedGroup 6 0x20e0578115001600a40e38e3700f6071c66e8563074a1fcc3848e37000e018c33181bb074a020c3f78e5f10464d6403b40af822a002c2b180ad042239240e383a50fde208c9ac819714a102b601181150126098420e80ad008a05d402880010422029472440018002031a056c051083a00640fe83090faa20a402a802f271a0132055c26b2045008e0288023014f01ac06340a5950e2032009c01300a1028e9d8885f0b462e3a050c567005b018c2cd40298d821b0c016400d801a277a004c0090051004e0048012813f002413f400187d60002033c00900cd02760f7800081370864000409985aa000204bc009242102563a680008127002483b40918012396a045c009051d02260048aec810f0024123408380125942040ce9d000101fe8c2800080fb4974000407b80121f1a03cd717000101de004949280eb5bdc000401f8012007a039d615000101c6a68800080df00248a0406da1860002035c537000101a637a800080cb1bc400040638e82000202fc6ef0001017636e800080b71b6c00040598a6a000202ac00917e5014e0048bee809f00245f8404d801227ea025c009180501260048c04808f18e4000404580120b9a020c63b000100fe379800080770024575403980122e7a01bc097000100d600480928063002c511402f80122fda016c00b13a900ae299800080471be4000400d801a00865ca8007800e0002006c051001a031a00cc009168d0036000853509fe00040048e9d0086133c00e8015168e003c2af8f250dfa2dec2b58b89171e014400686bf0ffa0da41b580e71596216459d4015ac320002006cf2517121c845b1400b80a20004004801517e61d040038b6f083a320477481c70dfa2f0400b8c75001a002ca358073161d005e0009185018d00565b7801124da0144004810517e6071c00a8a010fde1f3c184820318e900560048001000e1d045f9801500e632044528bc0802b002480b4011800246142b4400d8406107480c400baaaa5792004c001066e0034004841d000200340048115002e42bc28c80c1002a0064005814905be004200cc77b1cce00dc7364017800201446e780c6802b0034004804d022a01d2008c001001a0024857804d0b06045400a8e7120d2479c735802d07aa1eb47f980e2801f1b4c36a8c90801b07540a68001001a002402a83630e860f1c91f91970782436c2748409081d0036060800080170a6c7344009ae560002002c1572db1000e028820317b100060018719000a00243398001003206342d9800b06ca162412a80a5035e00342d8833902a213a2006c0190012002c00781770032001400485af291206342d9800d0515003e00c8005001216bca44818d0b66219cbd6921d15fe37dc006c2590c89002e000800900061c64015400380060014be6803b0311000e0028019001216cc07b803b0e7a5eb42e293151bee064427f8003206d0026024800b00121534025812f02fa058a004c005080600143358019028a07dc004801d001a4db4063400d801600ec08d807d015a00fc03c400b80120014338805c801300240ee800b01ee001400c8043243a01ec322400b800a0024025840303ee16bc2a687070cc61bfc0bf805f00c604bc00593df0cee196422694ed107242440d983088017224c3ca8070801300240aa854d001205fc01d800b0ad603da005c4d70dfe1b0c01a902b007619f400593df01ed002e22694e70009002602580090016001400687bd0022003c30e921c80231534361801902fe135c10b80050ce2010c0008dbb039a0b9c0fb823d04ea29fc1228487089a5dec9c880f6801f006400286710086304c3228020801b1bfc0058217258a1532004c009001a03dc01d80050656085a006c00901ee00ec2a680c50dfe0bcc002801921464c346e84009801203140bf81532389002638c8001000a006410b855d0012021c0ac80c90416020436a856b260642a417981f728710026062855d042e001400c854d007e07dc9818130800b0024011804900620114006800f014200142ae80ef02b2034c01f8140800b00c4022802f0ad6135c36a8001001a003c050803900921bf4002801700121afc44094e9238a20b41058129215a004428b402f801a003c0508039008a01240188023002e002409b8041010e05c40b6855d01ea3742008c6bf0e121f5c0969520801b15340068039008a00bc00486bf0002005c008800d007200c437e8049042e21a44268881213240ac02280410ad64f7caba8677089a19bc929820900c20802006c00d004600640bb936c808b0064112800c8073008c0ec40338d7e1c24440888b0fc20372006c0170002013c2a68031001a008c062813100920dac01181d900121afc00c817f03e625549fd8047027e225401c400d8a9a014c01880c5004604c401181d90a9a006400486bf00920d94022836b04c20014109855d02fe1b5401980590fde224c006967f0e3e00e40688493038a0aac09f840d056a219202cc36b00321f3c3ed8a030fda5a2c15b813f0b0e037a006c6d505260dac3f7880b112659fc006871f215203340e28299055615b42064053802e074c01181d900121afc10b87090fe61f5c09780f70092008c0ec801703a600d488c90e30189010606c836b02e100be00080170022074c10b80090d7e0104097802f01d253a40b8400f801e000400b802a8083))) (q (ReplayFast.packedGroup 6 0xec0488028800300240008051000e005c654400180a2005c0028001001200340488109006e0114108800d014a0c2403e87cf0295001600b8009009500060288003000a00045e08063043500160018055001a0dacb3e8b0e8003003400c80050002000ca3f40058006488c00640018006015400086d3214e1bf405c83f306d22f04587835f05f202a42ae80048033000c6234009800600342df801900aa007437e86d30002002402886230406429c0128c43003e217c1c182f10036008462340258006006402a801d0002003436980510406429c31180090bc201e4005802f141a01741ae80c50cca06a417b40218cca00040d082f70aba0672004c05100c6006401081cf0011008603180030032015400e8001001a1b4c10190a70dfa007c10d801a803f000c3118055011a2b5200ec019000602ca00cc00d0212003402880210c46080ca2c85a30d86001c00c801d0a3e009403091a90e060f8c1f684e706121f3464c86d302ca007a012c00d0e660142010c203050d007600c8623040651642d1801d23520f8c1f693ab06121f54414940109ea135464c801f91262154000871d0bde17c424d821d05420ab200ec84f10a220a43eb94b08033188c2d180570ae10036028800d018e01fc5c4400d8042007c00680450b7e084400c82af006e019401f80a51ee2007404a9640803b00dc01f8019001a0abc02285bf042202947b886fd003e1d5430e80a309d63daa006c003004200dc032800d0cee00045c78027004a2cec00e81cf11190076001867516de00dc03280192efe494c0e78245089a09b400e89de804f000c5b78037007e01940008b8f012a015c00c86fd0c3a16fc7928b630ac219bc01280331675003602d8003004202bc59d8b6f00321bf401b861d0b7e19045c786d3155e58740068b62804b19dc00096dd171d007e0018b6e803b134c2cc401b800602b403a400f84a61a6c34e9356801300c4001c09d007e1414004856900c601b4040803f000613fc007821f06be043c9a880c515f6006c04581e704220a741b8401b95f612d4001400f807e13fc26e86b900be15a4031806d00060dd400780b5071e08bc0338334801f00fc00384ff003a002403180f0801315a4031806d007e017c27f86b904c600fc2b484ff003a137435a85050086000c06d80870012006c013803c801315a402184c3007e141406d8087000e13fc26d801d05661ae435a806300da000c004809706a61c5446440098006007c0474003800e00942b4808100c601b4021805900124db435a86b900ba141413184c3003a136c15980bb01fe070c015800300a2080c5ee809918b9000e2b4808100c601b400481c300560094007800300a2080c65240038002014400182032c3a012a015cb8f172a003c00080192c3a2cea012c5690102018c036804300b200249b686b50d72017428282630986007426d82b300d203fc0e180510176187401296390dfe029a012c0251ba22f6437f946520310096383855d06121f4c4268025176601845d84025804a018462c4025995a2294029400980c601742b4805900d2010c036800926ee00b448b854b0a0a1ad435c801d06de0a2401280b5066a3dd499886608013018c015859e800315a4004803700a201040528211008a01c403280b7027204ec03b9023008600047248f1d022a061c0424001806e010400480772046022405b805100ca00fc15780010162026c262809f091102de3318077801200dc0288041014a084402280710c3a04e409d813300ee3abc724886f1e3901de052809125aa21443eb8309166a0062038c009006e00fc30e85e10cee15a40208051008a08440528f7101223d6403893310182198c38a8eb314924b54062812b10a239343eb90f11bf65c9a038cf59017e4cc40608f7f0cba0f647598a49018604ac03d8e4d030e01c2017c00b13cd00360e18072801300dc02880c7008219dc004861d001a032401c8b3b00062f6437e8167020a0c243e9884d25aa01dc0219464801b00dc02880c7008219dc004800d005e012c1b5838b00df01e451e402f818e00dc01f861d0cf21b4c2d1820322521f4c3e687cf109a214c81592f90fde173c01791472cfe0f3c1b58235038a048c85485f3220e1434156400d8dfa00645c48079001a107403b89de805f133c179838309fe01549aa802e8013114c337803f1526477493d838d06ba095c00480b703d230940378e18801319bc12b8008811b1fc409a808c806f014401b80c6819301e44f740998aba5312011c099004503160b980228187076c01140c1862e008a05fc311004502f6186802280cb0194011405f80be008a01fc03f004502de189802280eb002c4e0405b816e016c0288075018d02e60ba8b0e816f011c2b440b3800e3202053c0a31711024e73082351ca90006011809300020244a1b87cd20560bcc1b580a50fa2070c4ac821102ea029c01180630b36159c52490a9062e0c4c36981e11ea502c60ba8adc80ef071c003800b0ac60144058911104061fbc5058077074502c60e380070ac62e5459d967f0fde57e45bd40af86ba018c1254083800e018c048808304f20d0a041c091038e001c2b18b8919523ba45ec808322ea0cfc60d408380c6198c0dd40298016158c08a8029010600d40e38cd5074a562c3f787cf104602bc9ac8c8a815f158c9ac85c916f5) (q (ReplayFast.packedGroup 3 0x24c0099331017a02fc5fe8bde801715a400681090a3e0144035800b002e00d403d8e61012608ec9938e4c802f15a4005800d000e1b540358001014201cc70c8017023a08ca003c001000e32b200dc0630155000e00195d08033000c3c6401780062882005c003022900260018c7a800b0034025800500a2002401b800300c6080c02a861d008e015c2d2804d043600e442d826b011100260008048800b000c0258055001a013c0288109023d000600480010022012a000c011000a0004004806e800b000c004800d00a2059c00b800b02161b0c0418028800301440018001015a005c001800100ea003400489c70216) (ReplayFast.packedGroup 2 0x2b48015000200240008c910ad20044000851f001a0424005800300e6006c007856118bd000e2b48011000e0014006805100d600040e188a5002600640018187030a005c7ac9331017a38848b98e0315b5005e03c80448027001c0e188a50002004c022921506ca008c5ef40138ad2014403580011cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38753 : (runProg 6 (evenMask 217) (s38753,get4 s38753 0) p38753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7798 u98 98),(R u1 Z4 1)⟩,⟨Z878,Z4992,Z878,Z878⟩,⟨(R Z1789 u3 3),Z5638,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2647,(R Z6972 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1107,(R Z5117 u84 84),Z1107,Z1107⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5787 u56 56) u120 120),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u117 Z2862 117),Z7153,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4271 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u121 Z1280 121),Z5260,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u98 98),Z6218,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7337,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z683,(R (R (R Z4612 u56 56) u107 107) u120 120),Z683,Z683⟩,⟨Z1583,(R Z5391 u90 90),Z1583,Z1583⟩,⟨(R Z2453 u107 107),Z6574,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3428,(R Z7539 u98 98),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,Z7828,(R u65 Z25 65)⟩,⟨(R Z940 u3 3),Z5016,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u4 Z1822 4),Z5667,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,(R Z7043 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),(R Z4058 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1128,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z7194 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4374,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1381 91),(R (R Z5300 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2250,Z6366,Z2250,Z2250⟩,⟨(R Z3234 u64 64),Z7404,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4732,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6682,Z2507,Z2507⟩,⟨Z3495,(R Z7592 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z989 4),(R (R Z5054 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1861,Z5709,Z1861,Z1861⟩,⟨(R (R Z2715 u84 84) u120 120),Z7078,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4119,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5194 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 Z2058 112),Z6059,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7227,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z603,Z4464,Z603,Z603⟩,⟨Z1464,(R Z5340 u90 90),Z1464,Z1464⟩,⟨Z2316,Z6422,Z2316,Z2316⟩,⟨(R u126 (R u112 Z3302 112) 126),(R Z7465 u98 98),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨Z754,Z4927,Z754,Z754⟩,⟨Z1655,(R (R Z5548 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2564,Z6894,Z2564,Z2564⟩,⟨Z3534,(R Z7663 u98 98),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z5077 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u117 Z1909 117),(R (R Z5750 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7124,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z387,Z4208,Z387,Z387⟩,⟨Z1210,Z5234,Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7283,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z649,Z4523,Z649,Z649⟩,⟨(R u126 Z1541 126),(R Z5368 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2365 62),(R Z6502 u98 98),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,Z7506,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),(R Z4950 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1717,(R (R Z5584 u56 56) u120 120),Z1717,Z1717⟩,⟨Z2613,(R Z6924 u98 98),Z2613,Z2613⟩,⟨Z3596,(R (R Z7744 u28 28) u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R Z7806 u98 98),(R u1 Z13 1)⟩,⟨Z887,(R (R Z4999 u56 56) u120 120),Z887,Z887⟩,⟨Z1794,(R (R Z5651 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2652,Z6990,Z2652,Z2652⟩⟩,⟨⟨Z294,Z3877,Z294,Z294⟩,⟨Z1112,(R Z5128 u84 84),Z1112,Z1112⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5795 u107 107),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u117 Z2866 117),Z7158,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4279 u90 90) u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5268 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2196,Z6298,Z2196,Z2196⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7353 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z692,(R (R Z4639 u56 56) u120 120),Z692,Z692⟩,⟨Z1588,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1588,Z1588⟩,⟨(R u112 Z2488 112),(R Z6610 u98 98),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3443,Z7561,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z954 91),(R Z5021 u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2676,Z7049,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z324 71),Z4068,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R Z5861 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z7200,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4382,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1387 91),(R (R Z5310 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u12 Z2257 12),Z6379,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3247,(R Z7413 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u7 Z723 7),(R Z4908 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R (R Z5529 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z6702,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3503,(R Z7596 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3776,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1046 u53 53),(R Z5060 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5716,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u117 Z2746 117),Z7084,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4144 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1174 71),(R Z5200 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2071 112),Z6079,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z623,(R Z4478 u107 107),Z623,Z623⟩,⟨(R Z1472 u30 30),(R Z5352 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,Z6438,Z2321,Z2321⟩,⟨Z3318,Z7472,Z3318,Z3318⟩⟩,⟨⟨(R Z782 u48 48),Z4932,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1659,(R Z5553 u107 107),Z1659,Z1659⟩,⟨Z2579,Z6898,Z2579,Z2579⟩,⟨Z3548,(R Z7690 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5082 u84 84) u90 90),Z1082,Z1082⟩,⟨Z1924,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R Z7130 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4223,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5238 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2143,Z6154,Z2143,Z2143⟩,⟨(R (R Z3093 u28 28) u64 64),Z7295,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z653,Z4551,Z653,Z653⟩,⟨Z1553,(R (R Z5373 u90 90) u107 107),Z1553,Z1553⟩,⟨Z2412,Z6522,Z2412,Z2412⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),(R Z4970 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R (R Z5595 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2629,Z6930,Z2629,Z2629⟩,⟨Z3611,(R Z7750 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R Z7812 u98 98),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5004,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z5655,Z1814,Z1814⟩,⟨Z2658,(R Z7009 u98 98),Z2658,Z2658⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨Z1118,(R Z5138 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z7176,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4302 u56 56) u90 90) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1372 91),Z5275,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2210,Z6322,Z2210,Z2210⟩,⟨(R u126 Z3204 126),(R Z7375 u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4683 u56 56) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u91 Z1592 91),(R Z5411 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2498 112),(R Z6626 u98 98),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3449,Z7581,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z5030,Z971,Z971⟩,⟨(R u4 Z1834 4),Z5693,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2686,(R Z7058 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z328 71),Z4079,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R (R Z5872 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z7207 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4399,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1391 91),(R Z5329 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2279 112),Z6398,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3257,Z7437,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z739 71),(R Z4915 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1644,Z5536,Z1644,Z1644⟩,⟨(R u121 Z2541 121),Z6886,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z7614,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3783,(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R u117 Z1053 117),(R (R Z5064 u84 84) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1893,Z5726,Z1893,Z1893⟩,⟨(R u117 Z2757 117),Z7096,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4168 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1187,Z5223,Z1187,Z1187⟩,⟨(R u57 Z2086 57),Z6106,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z7267 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z629,(R (R Z4503 u56 56) u120 120),Z629,Z629⟩,⟨(R Z1495 u125 125),(R Z5358 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,(R Z6454 u28 28),Z2339,Z2339⟩,⟨Z3327,(R Z7491 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z798,(R Z4940 u90 90),Z798,Z798⟩,⟨(R u1 Z1672 1),Z5560,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,⟨Z3566,(R Z7707 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z269,Z3858,Z269,Z269⟩,⟨Z1095,(R Z5102 u84 84),Z1095,Z1095⟩,⟨Z1935,Z5766,Z1935,Z1935⟩,⟨(R u126 Z2815 126),(R Z7134 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4251,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨Z2154,Z6174,Z2154,Z2154⟩,⟨Z3115,Z7301,Z3115,Z3115⟩⟩,⟨⟨(R Z673 u30 30),Z4567,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1569,(R Z5380 u90 90),Z1569,Z1569⟩,⟨(R Z2423 u48 48),(R Z6542 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3384,Z7518,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),Z4977,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R (R Z5605 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2635,Z6939,Z2635,Z2635⟩,⟨Z3616,(R Z7757 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7823,(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5010,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨Z2663,Z7038,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z315 7),Z3886,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1124,(R Z5146 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z7187,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4308 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1376 91),(R Z5284 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨Z3211,Z7396,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4722 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1598 91),Z5509,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6646,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z5035,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1839,Z5700,Z1839,Z1839⟩,⟨Z2700,(R Z7072 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u48 48),Z6050,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z4427,(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5334 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6410 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z3261 u125 125),(R Z7451 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4921 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1651,Z5541,Z1651,Z1651⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R (R Z7644 u28 28) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z194,Z3799,Z194,Z194⟩,⟨(R u117 Z1062 117),(R Z5071 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),(R (R Z5740 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7107,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1203,Z5229,Z1203,Z1203⟩,⟨(R u121 Z2115 121),Z6118,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),Z7273,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z641,Z4510,Z641,Z641⟩,⟨(R Z1499 u125 125),(R Z5363 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6482,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3341,Z7497,Z3341,Z3341⟩⟩,⟨⟨(R Z805 u76 76),(R Z4944 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5574 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u98 98),Z6919,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3589,(R Z7739 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z286,Z3863,Z286,Z286⟩,⟨(R Z1102 u30 30),(R Z5109 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1953,Z5778,Z1953,Z1953⟩,⟨Z2842,(R Z7147 u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z430 65),(R Z4263 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5255 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2161,(R Z6194 u28 28),Z2161,Z2161⟩,⟨Z3120,Z7318,Z3120,Z3120⟩⟩,⟨⟨(R Z678 u30 30),Z4586,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1579 u27 27),(R (R Z5385 u90 90) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u112 Z2431 112),(R Z6562 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3390,(R Z7524 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z866,Z4985,Z866,Z866⟩,⟨Z1770,(R Z5623 u107 107),Z1770,Z1770⟩,⟨Z2643,(R Z6951 u98 98),Z2643,Z2643⟩,⟨Z3633,(R Z7764 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R Z7799 u98 98),(R u1 Z6 1)⟩,⟨Z879,(R Z4993 u107 107),Z879,Z879⟩,⟨(R Z1790 u3 3),(R (R Z5640 u56 56) u120 120),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2648,Z6978,Z2648,Z2648⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1108,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1108,Z1108⟩,⟨(R (R Z1972 u98 98) u110 110),Z5788,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u117 Z2863 117),Z7154,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z450,(R Z4274 u90 90),Z450,Z450⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5265 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2187 u98 98) u110 110),Z6226,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u62 Z3181 62),Z7341,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z684,(R Z4614 u107 107),Z684,Z684⟩,⟨(R u91 Z1584 91),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u112 Z2485 112),Z6582,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3430,(R Z7544 u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,Z7844,(R u65 Z26 65)⟩,⟨(R (R Z941 u3 3) u27 27),(R (R Z5018 u56 56) u120 120),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1824,(R (R Z5669 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2670,(R Z7045 u98 98),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z320 71),(R Z4059 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5155 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R (R Z5836 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z7195,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4376,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 Z1384 91),Z5301,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u12 Z2251 12),(R Z6370 u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3237,Z7407,Z3237,Z3237⟩⟩,⟨⟨(R u7 Z719 7),(R Z4904 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5522,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6686,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R Z7593 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z992 u28 28),Z5056,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1865 u98 98),Z5711,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2716 u84 84),Z7080,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4124 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5197 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 Z2061 112),(R Z6062 u28 28),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7240 u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z609,Z4467,Z609,Z609⟩,⟨(R Z1469 u30 30),(R Z5341 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,Z6426,Z2318,Z2318⟩,⟨(R u126 Z3303 126),Z7469,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z758,(R Z4928 u107 107),Z758,Z758⟩,⟨Z1656,Z5549,Z1656,Z1656⟩,⟨Z2570,Z6895,Z2570,Z2570⟩,⟨Z3545,(R Z7665 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z5078 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u117 Z1911 117),(R (R Z5751 u56 56) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2772,Z7126,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),Z4211,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5235,Z1222,Z1222⟩,⟨(R Z2131 u107 107),(R Z6138 u98 98),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7288,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z650,Z4531,Z650,Z650⟩,⟨(R u126 Z1542 126),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2367 62),Z6506,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),(R Z4951 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R (R Z5585 u56 56) u120 120),Z1720,Z1720⟩,⟨Z2619,Z6925,Z2619,Z2619⟩,⟨Z3608,(R (R Z7746 u28 28) u98 98),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3653,(R Z7808 u98 98),(R u1 Z14 1)⟩,⟨Z897,Z5000,Z897,Z897⟩,⟨Z1797,Z5652,Z1797,Z1797⟩,⟨Z2655,(R (R Z6993 u28 28) u98 98),Z2655,Z2655⟩⟩,⟨⟨Z295,Z3878,Z295,Z295⟩,⟨Z1113,(R Z5132 u84 84),Z1113,Z1113⟩,⟨Z1977,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1977,Z1977⟩,⟨Z2868,Z7163,Z2868,Z2868⟩⟩,⟨⟨Z459,(R Z4283 u90 90),Z459,Z459⟩,⟨(R u91 Z1368 91),Z5269,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2198,Z6306,Z2198,Z2198⟩,⟨(R u126 Z3200 126),(R Z7355 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z695,(R (R Z4640 u56 56) u120 120),Z695,Z695⟩,⟨Z1589,(R Z5406 u90 90),Z1589,Z1589⟩,⟨(R u112 Z2489 112),(R Z6614 u98 98),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3445,Z7563,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R Z5023 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1830,(R Z5678 u107 107),Z1830,Z1830⟩,⟨Z2680,Z7051,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z325 71),Z4071,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z7202,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4383,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u91 Z1388 91),(R (R Z5311 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u12 Z2258 12),Z6386,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3254,Z7416,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z725 7),(R Z4910 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z5530,Z1638,Z1638⟩,⟨(R Z2530 u53 53),Z6710,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3505,(R Z7605 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u53 53),(R Z5061 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R (R Z5722 u56 56) u107 107) u120 120),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u117 Z2748 117),(R Z7085 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4151 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 Z2074 112),Z6094,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R Z7253 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z625,(R Z4480 u107 107),Z625,Z625⟩,⟨Z1475,(R Z5353 u90 90),Z1475,Z1475⟩,⟨Z2332,Z6442,Z2332,Z2332⟩,⟨Z3319,Z7479,Z3319,Z3319⟩⟩,⟨⟨Z787,(R (R Z4934 u56 56) u120 120),Z787,Z787⟩,⟨(R u1 Z1663 1),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6899,Z2581,Z2581⟩,⟨Z3550,(R Z7693 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z1088,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1088,Z1088⟩,⟨Z1925,(R Z5759 u107 107),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7131 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4230,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),Z5241,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2147,Z6158,Z2147,Z2147⟩,⟨(R (R Z3094 u28 28) u64 64),Z7296,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z654,(R Z4554 u107 107),Z654,Z654⟩,⟨Z1557,(R Z5374 u90 90),Z1557,Z1557⟩,⟨Z2413,Z6526,Z2413,Z2413⟩,⟨Z3378,(R Z7514 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z849 65),Z4971,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5598,Z1729,Z1729⟩,⟨Z2630,Z6931,Z2630,Z2630⟩,⟨Z3613,(R Z7751 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3670,(R Z7813 u98 98),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z913 u84 84),Z5006,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u107 107),Z5657,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2659,(R Z7010 u98 98),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,(R Z5140 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z5809 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z7180 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1373 91),(R Z5279 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2212,Z6334,Z2212,Z2212⟩,⟨(R u126 Z3206 126),Z7380,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4684 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1594,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1594,Z1594⟩,⟨(R u112 Z2499 112),Z6634,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3451,Z7582,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨(R u4 Z973 4),Z5031,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R (R Z5695 u56 56) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2689 u56 56),Z7068,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4082,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z7211,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R Z4411 u56 56) u120 120),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u91 Z1392 91),(R Z5330 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2280 112),Z6402,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3258 u125 125),(R (R Z7445 u28 28) u98 98),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1646,Z5537,Z1646,Z1646⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z7633 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3784,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1054,(R Z5065 u84 84),Z1054,Z1054⟩,⟨(R Z1894 u53 53),(R (R Z5729 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),(R Z7097 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4170 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6110,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z7268 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z631,(R (R Z4504 u56 56) u120 120),Z631,Z631⟩,⟨(R Z1496 u125 125),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6462 u98 98),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3328,Z7492,Z3328,Z3328⟩⟩,⟨⟨(R u112 Z799 112),(R Z4941 u90 90),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1698 65),(R (R Z5563 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2586,Z6906,Z2586,Z2586⟩,⟨Z3568,(R Z7708 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R Z1097 u30 30),(R Z5104 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,Z5767,Z1937,Z1937⟩,⟨(R u126 Z2816 126),(R Z7135 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4258 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5248,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2157,Z6178,Z2157,Z2157⟩,⟨Z3117,Z7308,Z3117,Z3117⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4579 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1574 u27 27),(R Z5381 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2425 u48 48),(R Z6546 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3385,Z7519,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),Z4978,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1736,(R (R Z5614 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2637,Z6940,Z2637,Z2637⟩,⟨Z3619,(R Z7759 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,Z7824,(R u65 Z22 65)⟩,⟨Z917,Z5011,Z917,Z917⟩,⟨Z1819,(R Z5663 u107 107),Z1819,Z1819⟩,⟨Z2665,Z7039,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),(R Z3903 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1125,(R Z5147 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1995 7),(R Z5816 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z7188,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4311 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1377 91),Z5286,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2244,Z6358,Z2244,Z2244⟩,⟨Z3231,Z7398,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4723 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1603,Z5510,Z1603,Z1603⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6650,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3458,(R (R Z7589 u28 28) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z5042,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1849,(R (R Z5705 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2706,(R Z7074 u98 98),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4111 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),Z6054,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7219 u98 98),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4431,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1447,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1447,Z1447⟩,⟨Z2295,(R Z6411 u28 28),Z2295,Z2295⟩,⟨(R u126 Z3291 126),(R Z7461 u98 98),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4923,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,(R Z5542 u107 107),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6891 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,(R Z7645 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3800,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5072 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1902,Z5741,Z1902,Z1902⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7108 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),Z5230,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7274,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z644,Z4515,Z644,Z644⟩,⟨(R u126 Z1530 126),(R (R Z5364 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2354 62),Z6486,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z7499,Z3351,Z3351⟩⟩,⟨⟨Z811,(R Z4946 u90 90),Z811,Z811⟩,⟨(R u65 Z1704 65),Z5575,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u98 98),Z6920,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3591,(R (R Z7741 u28 28) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z287,Z3864,Z287,Z287⟩,⟨Z1103,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨Z1954,(R (R Z5780 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7148 u98 98),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4264 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5256,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2162,(R Z6202 u98 98),Z2162,Z2162⟩,⟨Z3123,(R Z7322 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z679,Z4587,Z679,Z679⟩,⟨(R u91 Z1580 91),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u112 Z2435 112),(R Z6563 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3424,(R Z7526 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z873,(R (R Z4988 u56 56) u120 120),Z873,Z873⟩,⟨Z1773,(R (R Z5629 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2644,Z6955,Z2644,Z2644⟩,⟨Z3635,(R Z7766 u28 28),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7800 u98 98),(R u1 Z7 1)⟩,⟨Z882,Z4994,Z882,Z882⟩,⟨(R Z1791 u3 3),(R (R Z5644 u56 56) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2649,Z6980,Z2649,Z2649⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1109,(R Z5125 u84 84),Z1109,Z1109⟩,⟨(R Z1974 u110 110),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2864 117),Z7155,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4275 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5266,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2188 u98 98) u110 110),Z6286,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u62 Z3182 62),(R Z7343 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z689,(R Z4619 u107 107),Z689,Z689⟩,⟨(R u91 Z1585 91),(R Z5395 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u112 Z2486 112),Z6594,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3437,Z7550,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z942 u3 3) u27 27),Z5019,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u4 Z1825 4),Z5670,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2674,Z7046,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),(R Z4060 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5156 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z5854 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2948 57),Z7197,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4379,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1385 91),Z5302,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u12 Z2252 12),Z6374,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3242,Z7409,Z3242,Z3242⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4905 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5523 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6694,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,(R Z7594 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5057 u84 84) u90 90),Z1023,Z1023⟩,⟨(R (R Z1866 u68 68) u98 98),Z5712,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7082,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4127 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5198 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 Z2067 112),Z6066,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7244,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,Z4474,Z615,Z615⟩,⟨(R Z1470 u30 30),(R (R Z5343 u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,Z6430,Z2319,Z2319⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7470,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u12 Z764 12),Z4929,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1657,Z5550,Z1657,Z1657⟩,⟨Z2573,Z6896,Z2573,Z2573⟩,⟨Z3546,Z7669,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z5752,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2789 62),(R Z7128 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4215,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z5236,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,⟨Z3071,Z7293,Z3071,Z3071⟩⟩,⟨⟨Z651,(R (R Z4543 u56 56) u120 120),Z651,Z651⟩,⟨(R u126 Z1546 126),(R Z5371 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2368 62),Z6514,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z7510,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),Z4968,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z5586,Z1723,Z1723⟩,⟨Z2620,Z6926,Z2620,Z2620⟩,⟨Z3609,(R Z7748 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7809 u98 98),(R u1 Z15 1)⟩,⟨Z909,Z5002,Z909,Z909⟩,⟨Z1803,Z5653,Z1803,Z1803⟩,⟨Z2656,(R Z6994 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z296,Z3879,Z296,Z296⟩,⟨Z1114,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5805 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,Z7165,Z2869,Z2869⟩⟩,⟨⟨Z473,(R Z4291 u90 90),Z473,Z473⟩,⟨(R u91 Z1369 91),Z5271,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2200,(R Z6310 u28 28),Z2200,Z2200⟩,⟨(R u126 Z3201 126),(R Z7357 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4644,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u91 Z1590 91),(R Z5407 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2490 112),(R Z6618 u98 98),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),Z5681,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,Z7054,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z326 71),Z4072,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5164 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5867 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z7203,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4387 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1389 91),Z5312,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u12 Z2262 12),Z6390,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3255,Z7419,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z733 71),(R Z4911 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z5532,Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z6884,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,(R Z7608 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5062 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1871,(R Z5723 u107 107),Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z7091,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4154 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R Z5206 u90 90),Z1177,Z1177⟩,⟨(R Z2079 u120 120),Z6098,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3019 57),(R Z7255 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z626,Z4483,Z626,Z626⟩,⟨Z1485,(R (R Z5354 u90 90) u107 107),Z1485,Z1485⟩,⟨Z2334,Z6446,Z2334,Z2334⟩,⟨Z3322,Z7484,Z3322,Z3322⟩⟩,⟨⟨(R u112 Z788 112),(R Z4938 u90 90),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u1 Z1666 1),(R Z5557 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,Z6900,Z2582,Z2582⟩,⟨Z3563,(R Z7695 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z267,Z3839,Z267,Z267⟩,⟨Z1089,(R (R Z5086 u84 84) u90 90),Z1089,Z1089⟩,⟨Z1928,Z5762,Z1928,Z1928⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7132 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4242 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5244 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2149,Z6162,Z2149,Z2149⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7297 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z657,(R Z4555 u107 107),Z657,Z657⟩,⟨Z1562,(R Z5376 u90 90),Z1562,Z1562⟩,⟨Z2418,Z6530,Z2418,Z2418⟩,⟨Z3380,Z7515,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z851 65),Z4973,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,Z5602,Z1732,Z1732⟩,⟨Z2632,Z6932,Z2632,Z2632⟩,⟨Z3614,(R Z7752 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7815 u98 98),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5007,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),Z5658,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2660,Z7022,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R Z5142 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5810 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7181,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1374 91),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2213,Z6342,Z2213,Z2213⟩,⟨(R u126 Z3208 126),Z7382,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z704 u110 110),Z4691,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1595,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1595,Z1595⟩,⟨(R u112 Z2500 112),Z6638,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3452,Z7584,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5033 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5696,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2694,Z7069,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z330 71),Z4083,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5181 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,Z6034,Z2024,Z2024⟩,⟨(R u121 Z2961 121),Z7213,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R Z4412 u56 56) u120 120),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u91 Z1393 91),(R (R Z5331 u90 90) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2282,Z6406,Z2282,Z2282⟩,⟨(R Z3259 u125 125),(R Z7446 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4919 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R (R Z5539 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6888,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3786,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u117 Z1056 117),(R Z5067 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1895 u53 53),Z5731,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2761 117),Z7103,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4172 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,Z5225,Z1196,Z1196⟩,⟨(R u57 Z2093 57),Z6111,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),(R Z7269 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z632,Z4506,Z632,Z632⟩,⟨(R Z1497 u125 125),(R Z5361 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6466,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3333,Z7494,Z3333,Z3333⟩⟩,⟨⟨(R u112 Z800 112),(R Z4942 u90 90),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,(R Z6909 u98 98),Z2590,Z2590⟩,⟨Z3569,Z7713,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z284,Z3860,Z284,Z284⟩,⟨(R Z1098 u30 30),(R Z5105 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1948,(R (R Z5776 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u126 Z2818 126),(R Z7136 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4259 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R Z5249 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2159,Z6182,Z2159,Z2159⟩,⟨Z3118,Z7309,Z3118,Z3118⟩⟩,⟨⟨(R Z676 u30 30),Z4582,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1575 u27 27),(R (R Z5382 u90 90) u107 107),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u112 Z2429 112),(R Z6550 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3386,Z7520,Z3386,Z3386⟩⟩,⟨⟨Z859,Z4980,Z859,Z859⟩,⟨Z1765,(R Z5619 u107 107),Z1765,Z1765⟩,⟨Z2640,Z6942,Z2640,Z2640⟩,⟨Z3620,(R Z7760 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,Z7825,(R u65 Z23 65)⟩,⟨Z921,Z5013,Z921,Z921⟩,⟨Z1820,Z5664,Z1820,Z1820⟩,⟨Z2666,Z7040,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4054,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1126,(R Z5149 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1996 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z7191,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z493,Z4371,Z493,Z493⟩,⟨(R u91 Z1378 91),(R (R Z5289 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2245,Z6359,Z2245,Z2245⟩,⟨(R Z3232 u64 64),Z7400,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4724 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6662,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R (R Z5044 u56 56) u120 120),Z983,Z983⟩,⟨Z1850,(R (R Z5706 u56 56) u120 120),Z1850,Z1850⟩,⟨(R Z2713 u120 120),Z7075,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z334,Z4114,Z334,Z334⟩,⟨(R u71 Z1163 71),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6055,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7220,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4458 u56 56) u120 120),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1459,(R Z5338 u90 90),Z1459,Z1459⟩,⟨Z2297,Z6414,Z2297,Z2297⟩,⟨(R u126 (R u112 Z3293 112) 126),(R Z7463 u98 98),(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4925,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1653,Z5543,Z1653,Z1653⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6892,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R Z7650 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5074 u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5742,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7118 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4191 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1206 u56 56),(R (R Z5232 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2119 121),Z6127,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7275,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z646,(R Z4519 u107 107),Z646,Z646⟩,⟨(R u126 Z1535 126),(R Z5365 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2356 62),(R Z6494 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,Z7501,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z4947 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1706 u98 98),Z5576,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2611 u98 98),(R Z6922 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3593,(R (R Z7742 u28 28) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z288,Z3866,Z288,Z288⟩,⟨Z1105,(R Z5113 u84 84),Z1105,Z1105⟩,⟨Z1960,Z5782,Z1960,Z1960⟩,⟨(R Z2850 u56 56),(R Z7149 u98 98),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z436,(R Z4266 u90 90),Z436,Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5258,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2166,Z6206,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7329,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z680,(R Z4600 u107 107),Z680,Z680⟩,⟨Z1581,(R (R Z5388 u90 90) u107 107),Z1581,Z1581⟩,⟨(R u112 Z2437 112),(R Z6566 u28 28),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,(R Z7529 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z875,Z4989,Z875,Z875⟩,⟨(R Z1787 u3 3),Z5630,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2645,Z6957,Z2645,Z2645⟩,⟨Z3641,(R Z7768 u28 28),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7801 u98 98),(R u1 Z12 1)⟩,⟨Z884,Z4996,Z884,Z884⟩,⟨Z1792,(R (R Z5650 u56 56) u120 120),Z1792,Z1792⟩,⟨Z2651,Z6988,Z2651,Z2651⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨Z1110,(R Z5127 u84 84),Z1110,Z1110⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5794 u107 107),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u117 Z2865 117),Z7156,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4278 u90 90) u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1312 u28 28),Z5267,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2194,Z6294,Z2194,Z2194⟩,⟨(R u62 Z3191 62),Z7352,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z690,Z4627,Z690,Z690⟩,⟨(R u91 Z1586 91),(R Z5396 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u112 Z2487 112),(R Z6602 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3439,Z7559,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z943 u3 3) u27 27),Z5020,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u4 Z1827 4),(R Z5674 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,Z7048,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),Z4067,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R Z5860 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z7198,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4380,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1386 91),(R (R Z5304 u56 56) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2256,Z6378,Z2256,Z2256⟩,⟨Z3245,Z7412,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z722 7),(R Z4907 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,Z5527,Z1635,Z1635⟩,⟨(R u57 Z2521 57),Z6698,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,(R Z7595 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5059 u84 84),Z1044,Z1044⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z5714 u56 56) u120 120),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7083,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z6074,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7249 u28 28) u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,Z4475,Z620,Z620⟩,⟨(R Z1471 u30 30),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z6434,Z2320,Z2320⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z770 12),Z4931,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1658,(R Z5551 u107 107),Z1658,Z1658⟩,⟨Z2576,Z6897,Z2576,Z2576⟩,⟨Z3547,(R (R Z7689 u28 28) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1080,(R (R Z5080 u84 84) u90 90),Z1080,Z1080⟩,⟨Z1919,(R Z5755 u107 107),Z1919,Z1919⟩,⟨(R u62 Z2790 62),(R (R Z7129 u28 28) u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4219 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5237,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2138,Z6150,Z2138,Z2138⟩,⟨(R Z3092 u64 64),Z7294,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨(R Z1547 u90 90),(R Z5372 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2401,Z6518,Z2401,Z2401⟩,⟨Z3373,(R Z7512 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4969,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z5590,Z1724,Z1724⟩,⟨Z2623,Z6929,Z2623,Z2623⟩,⟨Z3610,(R Z7749 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z7810 u98 98),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5003 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),(R Z5654 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2657,(R Z6999 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z297,Z3880,Z297,Z297⟩,⟨Z1115,(R Z5136 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R Z5806 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u120 120),Z7175,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z484,(R Z4292 u90 90),Z484,Z484⟩,⟨(R u91 Z1370 91),(R (R Z5274 u56 56) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2207,(R Z6318 u98 98),Z2207,Z2207⟩,⟨(R u126 Z3203 126),(R Z7360 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z701 u110 110),Z4647,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u91 Z1591 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 Z2497 112),(R Z6622 u98 98),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5027 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1833 4),(R (R Z5684 u56 56) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2682,Z7055,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z327 71),Z4076,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5166 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z5868,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z7204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z4391,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R u91 Z1390 91),(R Z5327 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2263 u48 48),Z6394,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3256,Z7427,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z736 71),(R Z4913 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,Z5534,Z1643,Z1643⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6885,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3512,Z7613,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R Z5063 u84 84),Z1051,Z1051⟩,⟨Z1873,(R Z5724 u107 107),Z1873,Z1873⟩,⟨(R u117 Z2755 117),Z7093,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4159 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z5207 u90 90),Z1182,Z1182⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z7265 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z628,(R (R Z4502 u56 56) u120 120),Z628,Z628⟩,⟨Z1487,(R Z5357 u90 90),Z1487,Z1487⟩,⟨Z2336,Z6450,Z2336,Z2336⟩,⟨Z3326,Z7490,Z3326,Z3326⟩⟩,⟨⟨(R u112 Z794 112),(R Z4939 u90 90),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u1 Z1668 1),(R Z5558 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2584,Z6903,Z2584,Z2584⟩,⟨Z3564,(R Z7705 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z268,Z3854,Z268,Z268⟩,⟨Z1092,(R (R Z5087 u84 84) u90 90),Z1092,Z1092⟩,⟨Z1931,(R (R Z5765 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7133 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4243 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5245,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2151,Z6166,Z2151,Z2151⟩,⟨Z3106,Z7300,Z3106,Z3106⟩⟩,⟨⟨Z665,Z4559,Z665,Z665⟩,⟨Z1563,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1563,Z1563⟩,⟨Z2420,(R (R Z6538 u28 28) u98 98),Z2420,Z2420⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4976 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z5603,Z1734,Z1734⟩,⟨Z2634,Z6935,Z2634,Z2634⟩,⟨Z3615,(R Z7754 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7817 u98 98),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5009 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5660 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,Z7023,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1123,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7182,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4306 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1375 91),(R Z5283 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2215,Z6350,Z2215,Z2215⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7391,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z705,(R (R Z4699 u56 56) u120 120),Z705,Z705⟩,⟨(R u91 Z1597 91),(R Z5417 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6642,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3454,Z7586,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z977,Z5034,Z977,Z977⟩,⟨(R u4 Z1838 4),(R (R Z5699 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2695,Z7071,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z331 71),Z4091,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5182 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7216,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4422,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 Z1427 91),(R Z5332 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u112 Z2285 112),(R Z6409 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3260 u125 125),(R Z7449 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4920 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1650,Z5540,Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,Z7641,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3789,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1897 u53 53),Z5738,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),Z7105,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1199,Z5227,Z1199,Z1199⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z7270 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z635,Z4508,Z635,Z635⟩,⟨(R Z1498 u125 125),(R Z5362 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6470,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3337,Z7495,Z3337,Z3337⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z4943 u90 90) u107 107),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1701 65),Z5565,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2599,Z6913,Z2599,Z2599⟩,⟨Z3570,Z7714,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z285,Z3861,Z285,Z285⟩,⟨(R Z1101 u30 30),(R Z5107 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1949,Z5777,Z1949,Z1949⟩,⟨Z2825,(R Z7145 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4260 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),Z5250,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2160,Z6190,Z2160,Z2160⟩,⟨Z3119,(R Z7312 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R Z677 u30 30),Z4584,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1578 u27 27),(R (R Z5384 u90 90) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u112 Z2430 112),(R Z6554 u28 28),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3388,(R (R Z7523 u28 28) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z864,Z4981,Z864,Z864⟩,⟨Z1767,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1767,Z1767⟩,⟨Z2642,Z6948,Z2642,Z2642⟩,⟨Z3632,(R Z7761 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,Z7827,(R u65 Z24 65)⟩,⟨(R (R Z938 u3 3) u27 27),Z5015,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1821,Z5666,Z1821,Z1821⟩,⟨Z2668,Z7042,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),Z4055,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1127,(R Z5151 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z7192 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4372,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u91 Z1379 91),Z5291,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u12 Z2246 12),(R Z6362 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3233 u64 64),(R Z7403 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4727 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R Z5518 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6666,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3489,(R Z7591 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z986 4),Z5046,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1852,(R Z5708 u107 107),Z1852,Z1852⟩,⟨(R (R Z2714 u84 84) u120 120),Z7077,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4116,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1165 71),(R Z5192 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,Z6058,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7223,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4459 u56 56) u120 120),Z599,Z599⟩,⟨Z1461,(R Z5339 u90 90),Z1461,Z1461⟩,⟨Z2310,(R Z6418 u98 98),Z2310,Z2310⟩,⟨(R u126 Z3294 126),(R Z7464 u98 98),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,Z5545,Z1654,Z1654⟩,⟨Z2560,(R Z6893 u98 98),Z2560,Z2560⟩,⟨Z3533,(R Z7660 u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3822,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z5075 u84 84) u90 90),Z1070,Z1070⟩,⟨(R u117 Z1905 117),(R (R Z5744 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7119,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z386 u68 68),Z4199,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1207 u56 56),Z5233,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2126 121),(R Z6130 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z7276,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,(R Z4520 u107 107),Z647,Z647⟩,⟨(R u126 Z1536 126),(R Z5367 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2358 62),Z6498,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,(R Z7502 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,(R (R Z5578 u56 56) u120 120),Z1715,Z1715⟩,⟨(R Z2612 u98 98),Z6923,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3595,(R (R Z7743 u28 28) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z289,Z3868,Z289,Z289⟩,⟨Z1106,(R Z5116 u84 84),Z1106,Z1106⟩,⟨Z1966,(R (R Z5786 u56 56) u120 120),Z1966,Z1966⟩,⟨(R Z2851 u53 53),(R Z7150 u98 98),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z440,(R Z4268 u90 90),Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5259 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u98 98) u110 110),Z6214,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z681,(R (R (R Z4610 u56 56) u107 107) u120 120),Z681,Z681⟩,⟨Z1582,(R (R Z5389 u90 90) u107 107),Z1582,Z1582⟩,⟨Z2443,(R Z6570 u98 98),Z2443,Z2443⟩,⟨Z3427,Z7535,Z3427,Z3427⟩⟩,⟨⟨Z877,Z4991,Z877,Z877⟩,⟨(R Z1788 u3 3),Z5631,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2646,(R Z6961 u28 28),Z2646,Z2646⟩,⟨Z3642,(R Z7774 u98 98),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38753 ok38753)
