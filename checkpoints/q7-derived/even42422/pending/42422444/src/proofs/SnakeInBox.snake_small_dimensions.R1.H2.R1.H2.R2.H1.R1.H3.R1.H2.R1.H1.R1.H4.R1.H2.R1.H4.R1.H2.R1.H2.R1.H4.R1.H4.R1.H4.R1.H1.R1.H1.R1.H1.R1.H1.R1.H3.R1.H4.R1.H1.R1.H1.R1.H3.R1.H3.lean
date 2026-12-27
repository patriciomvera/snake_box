import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s35219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 125351037157416) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 1103466580496564236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273269289) (lf 828755799320117260) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 79791760605864921497911300) (lf 116557292929064) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772016811) (lf 9150611975841031946284) (lf 15772016811) (lf 15772016811)) (node (lf 129207314768067) (lf 1103486373316771876) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 828755800259641370) (lf 2007267) (lf 2007267))) (node (node (lf 401425) (lf 125359358771211) (lf 401425) (lf 401425)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 6124949611188743929864) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 891820490707484740) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 8486403079600620503068) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 8634103163766457532500) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 8781415865796572561416) (lf 15504023779) (lf 15504023779)) (lf 3178801))) (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 1117021358502264872) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 1103473178103300116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 747678904554356756) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 123156845395979) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 123158187737140) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1103503965637296166) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 891817184522125344) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 819740897712603164) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 954868679890862144) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248486510664) (lf 7305577260705321746440) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3195157)) (node (node (lf 18143888236565) (lf 15033663516) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 15704342614) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304280644) (lf 8560172030501967134728) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309887))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 8412535047308448284716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259970569) (lf 134702523662358) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 7969885233938512265236) (lf 7315742765) (lf 7315742765))) (node (node (lf 385035) (lf 123157516566539) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 14227767348) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1103503966308384816) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 882806693040783396) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295474325) (lf 8412490002516081475612) (lf 14295474325) (lf 14295474325)) (node (lf 105015642742935) (lf 8412670170690432434248) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 7969669054559328321544) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391773)) (node (node (lf 2214846491) (lf 100059182432296) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 15705309290) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 819740897712504839) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 8634031084182186917932) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258756) (lf 134701180551200) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15973810352) (lf 7969885235038023893014) (lf 15973810352) (lf 15973810352))) (node (node (lf 1433735) (lf 1035944471588290644) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 16643981364) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076869) (lf 1103512763743715396) (lf 51133264076869) (lf 51133264076869)) (node (lf 1999036) (lf 882806693175001126) (lf 1999036) (lf 1999036))) (node (node (lf 10134659209) (lf 819740899860201500) (lf 10134659209) (lf 10134659209)) (node (lf 12685041835) (lf 125357748158536) (lf 12685041835) (lf 12685041835)) (node (lf 123160269373646) (lf 972852292208558088) (lf 123160269373646) (lf 123160269373646)) (lf 3326247)) (node (node (lf 999903581552459926) (lf 12214255656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042021381) (lf 1103473177297993736) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941383) (lf 747674506507845644) (lf 135805726941383) (lf 135805726941383)) (lf 3391829)))) (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1026940568519524392) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1103475376589717516) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500509225) (lf 8191120057635816423436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13490069641) (lf 15033491496) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 128654404042796) (lf 26941055131685) (lf 26941055131685)) (node (lf 13557596300) (lf 1103500666968145956) (lf 13557596300) (lf 13557596300)) (node (lf 2023635) (lf 7305793443383040573466) (lf 2023635) (lf 2023635))) (node (node (lf 96766755176584) (lf 136354475335800) (lf 96766755176584) (lf 96766755176584)) (node (lf 1499315) (lf 8486529194683838267446) (lf 1499315) (lf 1499315)) (node (lf 47834326425623) (lf 7231754255613330292744) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 1044943977549987910) (lf 3178765) (lf 3178765))) (node (node (lf 10404368998033204142090) (lf 8412670146501176623132) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 35738356211743) (lf 128657088397396) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772475619) (lf 7969786148149640167432) (lf 15772475619) (lf 15772475619)) (lf 3326257))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 864785690750517292) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 1103486372243030036) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 6125057704176870785044) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940485) (lf 116553870114827) (lf 9731940485) (lf 9731940485)) (node (lf 97318390243469) (lf 954873077803057204) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1103489672254357546) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 828753601907441700) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 123155771621404) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 116561118134336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 8559955857719852957704) (lf 15101272277) (lf 15101272277)) (lf 3162391)) (node (node (lf 51129505521685) (lf 126454307012636) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691421873) (lf 15034171482) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 8560181037701221892104) (lf 128108474425541) (lf 128108474425541)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 7822284272944942678060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 1103500666028621846) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503516619794991923246) (lf 6051225692985136201750) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 954868679756480523) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 136347495612468) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 134703731900490) (lf 5839151171) (lf 5839151171)) (node (lf 136904835801273) (lf 1071957877390688292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47830836371475) (lf 819740897712701468) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 123158724788296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 6272586614173472079880) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 2080595991) (lf 5771788328) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 9150639028225121796196) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 8191020978444014092300) (lf 131407277777123) (lf 131407277777123)) (lf 3162443))) (node (node (node (lf 73735) (lf 85770967367708) (lf 73735) (lf 73735)) (node (lf 10920940892388331913224) (lf 1026915279752052780) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1044953874296242312) (lf 134702925594656) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1007735) (lf 101165404782618) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 15033491542) (lf 1695919) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 8486403093894271664182) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400632900) (lf 1103509465343000646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227907) (lf 999900283486847014) (lf 3227907) (lf 3227907))) (node (node (lf 14563860617) (lf 100066027552796) (lf 14563860617) (lf 14563860617)) (node (lf 12819259547) (lf 136352864600136) (lf 12819259547) (lf 12819259547)) (node (lf 123160269275294) (lf 828752500516749320) (lf 123160269275294) (lf 123160269275294)) (lf 3162411)) (node (node (lf 1297071879269629968) (lf 1026930672914726952) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13490495683) (lf 1103486371437723656) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394310) (lf 891789696731185164) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539285)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 136354475212840) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768226848774) (lf 1103500665357533196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 7305586274501646270484) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 221195) (lf 128652189450280) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 123157516566580) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1103475378334548006) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1044925280483049504) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 15301640203) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 128655075131446) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 5534689829625983565832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293453) (lf 7305793463174249873470) (lf 3293453) (lf 3293453))) (node (node (lf 10671595675) (lf 1116978477548617756) (lf 10671595675) (lf 10671595675)) (node (lf 1432179319744348190) (lf 125359358771286) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15772442787) (lf 909828288926007304) (lf 15772442787) (lf 15772442787)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 123156845461548) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 1103500665894404116) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 828753600833699860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11610988677) (lf 125351036878859) (lf 11610988677) (lf 11610988677)) (node (lf 792728653582860428) (lf 13422362676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1103500667370799146) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 828755800930730020) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509573) (lf 1116978477548240924) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091735) (lf 119859653066816) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 6051207670890045292552) (lf 15101272265) (lf 15101272265)) (lf 3293463)) (node (node (lf 103914386186381) (lf 864785690750451752) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304816) (lf 136354072559706) (lf 106115624304816) (lf 106115624304816)) (node (lf 9003056068993060733092) (lf 5682263784414951669772) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 8633941012189639344172) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 134700509429786) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943847) (lf 855766396733489174) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187975) (lf 1035937874518523976) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 125359358771252) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 134706147819630) (lf 14295916739) (lf 14295916739)) (node (lf 1121530463204868280) (lf 8781541981979301953572) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10256777044238822162438) (lf 85767678754844) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 119860189937736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 738665108095631368) (lf 120410617757850) (lf 120410617757850)) (lf 3359011)) (node (node (lf 6375596055) (lf 426024) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 136355146301546) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 7305586270103599759372) (lf 131407277777095) (lf 131407277777095)) (lf 3178833))) (node (node (node (lf 1122439) (lf 1035913685262712860) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8634058105779951190060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519692063694858) (lf 134705073340448) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1007715) (lf 828752501724708890) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 1106006) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 8412670160794827784246) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 1103509466550960216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293443) (lf 7969885243834116915238) (lf 3293443) (lf 3293443))) (node (node (lf 14564139157) (lf 8043645193033766928412) (lf 14564139157) (lf 14564139157)) (node (lf 104466222563482) (lf 14227783764) (lf 104466222563482) (lf 104466222563482)) (node (lf 1843422) (lf 828753600028393480) (lf 1843422) (lf 1843422)) (lf 3309867)) (node (node (lf 2886000675) (lf 116554004594728) (lf 2886000675) (lf 2886000675)) (node (lf 14295834821) (lf 891787501265010696) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266164902) (lf 7010501415318493364236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 55528357404677) (lf 1117018059967332392) (lf 55528357404677) (lf 55528357404677)) (node (lf 927851487757353094) (lf 1103464382010146836) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712016101) (lf 7010456383720266088468) (lf 16712016101) (lf 16712016101))) (node (node (lf 1269899) (lf 954857684640038923) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 900825483422728244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 909391) (lf 101166210834470) (lf 909391) (lf 909391)) (node (lf 958565) (lf 909820588183601184) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 16644104312) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 8043681241621995257920) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882133) (lf 6124985639985762959368) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 8560262136579375169606) (lf 3244303) (lf 3244303))) (node (node (lf 14698143899) (lf 119857237147676) (lf 14698143899) (lf 14698143899)) (node (lf 12819292335) (lf 1035953265466703958) (lf 12819292335) (lf 12819292335)) (node (lf 59930430971973) (lf 7231979435594699227144) (lf 59930430971973) (lf 59930430971973)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 11543150636) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 134700240994326) (lf 7047028805) (lf 7047028805)) (node (lf 130857655943338) (lf 7305703368091958116372) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 253969) (lf 425995) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1026937269984591924) (lf 1433647) (lf 1433647)) (node (lf 184723188547600) (lf 1103489672657010736) (lf 184723188547600) (lf 184723188547600)) (node (lf 136356019617974) (lf 7010555471708161441828) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10537312403) (lf 7084324429206577840156) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 15033958464) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 828744803935240200) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 103364630364300) (lf 1026915279751708712) (lf 103364630364300) (lf 103364630364300)) (node (lf 4765294659) (lf 15302656100) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482311) (lf 6272559594774731063308) (lf 57731273482311) (lf 57731273482311)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 9060024331) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 109962706092076) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906181) (lf 134702523695130) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411994831) (lf 7305658333195195957270) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 116557292945492) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1117018059967332404) (lf 12819226795) (lf 12819226795)) (node (lf 981901281160872082) (lf 1103512763341062206) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007709) (lf 828759099599880230) (lf 1007709) (lf 1007709))) (node (node (lf 12282159251) (lf 1035913683047710748) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1117015866312949832) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 855758700152094728) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 14966579355) (lf 1026920777309929512) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 1103464381204840456) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608413863) (lf 828747003226963980) (lf 128108608413863) (lf 128108608413863)) (lf 3293521))) (node (node (node (lf 1122313) (lf 94560953106443) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 1117015864433901612) (lf 11611234467) (lf 11611234467)) (node (lf 15772278987) (lf 1103475378200330276) (lf 15772278987) (lf 15772278987)) (node (lf 811059) (lf 6272640667264605274138) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 1026940568519524363) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 1026920777310191670) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070630109380) (lf 5534653800828964536328) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3449251) (lf 1044936280431722544) (lf 3449251) (lf 3449251))) (node (node (lf 118759605059732) (lf 105563585773596) (lf 118759605059732) (lf 118759605059732)) (node (lf 1581245) (lf 1053965472334954580) (lf 1581245) (lf 1581245)) (node (lf 6913040483) (lf 828755799051681800) (lf 6913040483) (lf 6913040483)) (lf 3440941)) (node (node (lf 11208532131) (lf 1053958868151468072) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 1103509461182251016) (lf 15369674949) (lf 15369674949)) (node (lf 57731273498697) (lf 8781388846397831544844) (lf 57731273498697) (lf 57731273498697)) (lf 3490139))))) (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 126450683002920) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 134699569905676) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 7010528436916257636364) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9740205152082650513412) (lf 116553870016523) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15771984035) (lf 125355869110316) (lf 15771984035) (lf 15771984035)) (node (lf 8634058124478159274122) (lf 1103489671851704356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007251) (lf 7305676349792728727578) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 126458870685798) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 1026943872557416502) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 6272523563778688778248) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 909835988728627270) (lf 3260681) (lf 3260681))) (node (node (lf 50029725442067) (lf 9150485866255372320796) (lf 50029725442067) (lf 50029725442067)) (node (lf 12684992669) (lf 9150611997831264501844) (lf 12684992669) (lf 12684992669)) (node (lf 15772459235) (lf 828759097586614280) (lf 15772459235) (lf 15772459235)) (lf 3211569))) (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 15704342568) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 1103475377126588436) (lf 1646665) (lf 1646665)) (node (lf 59930565173323) (lf 101165002129428) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 9887580933094851559428) (lf 1026915279751708683) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 1026926274868150324) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1103512761730449446) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 891820483057057824) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 864776894657396764) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1008922877649125440) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248486494280) (lf 7453151213295266594824) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3227925)) (node (node (lf 18143888236557) (lf 8486529180390187106332) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 16643981398) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280612) (lf 7453376393276635529224) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326271))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 8633895976193365557292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047159881) (lf 1103486372377247766) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 8560181044298291658772) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 1026920777309929483) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 15033090100) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 134702926594110) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988130267224) (lf 891813892295540772) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14295408773) (lf 8633850931400998748188) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322663) (lf 8486457146985404858440) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825607806998102042) (lf 8559964864919107715080) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3490077)) (node (node (lf 2214846487) (lf 105557411659816) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 16644833400) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 7305577262904345001996) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 900805696441352220) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 9150539918246993887276) (lf 57727649128457) (lf 57727649128457)) (node (lf 972888033719779464) (lf 134701314785312) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949872) (lf 738675003700281370) (lf 1949872) (lf 1949872))) (node (node (lf 1695879) (lf 1117009265149542484) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 7379562420672666271798) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 1103492972668338246) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162371) (lf 891813892429758502) (lf 3162371) (lf 3162371))) (node (node (lf 12416376981) (lf 1008906382558543900) (lf 12416376981) (lf 12416376981)) (node (lf 12685041819) (lf 9150620998433449492552) (lf 12685041819) (lf 12685041819)) (node (lf 1008928926708908190) (lf 999873890375434248) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408169)) (node (node (lf 35736342749213) (lf 954868679756480552) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953868501719538221060) (lf 1103475376321282056) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941351) (lf 765688905285763084) (lf 135805726941351) (lf 135805726941351)) (lf 3424597)))) (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 14630469672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 134702523580428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 7305703363693911605260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900799099506311300) (lf 125351036780555) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 136350985551916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1654924) (lf 1103503965503078436) (lf 1654924) (lf 1654924)) (node (lf 2023603) (lf 7453376403172240179226) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1835143) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8634103147273783115830) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 7305541231908302716936) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 1071965575314260038) (lf 3195149) (lf 3195149))) (node (node (lf 10404368996933625331722) (lf 9150539909450900865052) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 11732417495893667069982) (lf 136353669906516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007363) (lf 855785093397463048) (lf 15504007363) (lf 15504007363)) (lf 3277107))) (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 900814488306352172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286983) (lf 1103489670777962516) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133265261412394) (lf 828752501322055700) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10537279629) (lf 9060401204) (lf 10537279629) (lf 10537279629)) (node (lf 103915728511117) (lf 123158724673588) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1103490771766001706) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7305658340891777351716) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 1026906483658653724) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 123158187917376) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 8781316786604770230280) (lf 136903762026697) (lf 136903762026697)) (lf 3211543)) (node (node (lf 51129505521677) (lf 128653330300956) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691389105) (lf 125358956118106) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 8191327221019652587528) (lf 128108474179749) (lf 128108474179749)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 864785692227010604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 1103503964563554326) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1648378493627121710) (lf 6272586621870053474326) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647215) (lf 12885426187) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 704564) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 134704671424600) (lf 5839151123) (lf 5839151123)) (node (lf 1121531563521933528) (lf 7305766427282834440228) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 47832447049751) (lf 864776894657495068) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 1026930672914841672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 828747002958528520) (lf 122060489244874) (lf 122060489244874)) (lf 3244321)) (node (node (lf 4228112411) (lf 15032811560) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 128658162139236) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 8559955859918876213260) (lf 128108608643271) (lf 128108608643271)) (lf 3195211))) (node (node (node (lf 188423) (lf 981870486713761803) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1053936877918928940) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 134703328296992) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 855768595756744730) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 125351037157387) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 109963377180726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 1103512763877933126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3252619) (lf 1044936279760633894) (lf 3252619) (lf 3252619))) (node (node (lf 14564139159) (lf 7379562406379015110684) (lf 14564139159) (lf 14564139159)) (node (lf 12819194011) (lf 123159530094676) (lf 12819194011) (lf 12819194011)) (node (lf 122610177917086) (lf 7305649318299359805448) (lf 122610177917086) (lf 122610177917086)) (lf 3195179)) (node (node (lf 1335331) (lf 1035937872303685672) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 1103489669972656136) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 6125057699778824273932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359063)))) (node (node (node (node (lf 548875) (lf 3228009) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 1835048) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 1103503963892465676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659657) (lf 6051225691885624573972) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 352267) (lf 327691) (lf 352267) (lf 352267)) (node (lf 11068262641749675245580) (lf 1026920777309929524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647243) (lf 1103478676869480486) (lf 647243) (lf 647243)) (node (lf 1108019663920054450) (lf 101166210138144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812127763) (lf 1117019160485757030) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511405016791359471638) (lf 5682263782215928414216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326221) (lf 8560181067388035842110) (lf 3326221) (lf 3326221))) (node (node (lf 10537361555) (lf 10469687324) (lf 10537361555) (lf 10537361555)) (node (lf 12953575607) (lf 128657893703766) (lf 12953575607) (lf 12953575607)) (node (lf 8634112179769926238370) (lf 999900281473581064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473717))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 1026915279751774252) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 1103503964429336596) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 7305658332095684329492) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11611119757) (lf 126452897726516) (lf 11611119757) (lf 11611119757)) (node (lf 846773498580123788) (lf 116554004594740) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 184723188547600) (lf 1103509463463952426) (lf 184723188547600) (lf 184723188547600)) (node (lf 16712130791) (lf 7010528450110397169700) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 10469310492) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 1026943873228505152) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 6124994647185017716744) (lf 16711950553) (lf 16711950553)) (lf 3326231)) (node (node (lf 103914386137229) (lf 900814488306286632) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624272048) (lf 1035953273654001764) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099004218327990436) (lf 666609712812425228) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 9150449846254446313516) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 1103472078994309146) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943823) (lf 891795194289324054) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 126458870415412) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1103490773108179006) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 8191327236412815376420) (lf 1007723) (lf 1007723))) (node (node (lf 10256777044239291965446) (lf 981870486713958428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 1026943873765376072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 747672307484590088) (lf 6241869909) (lf 6241869909)) (lf 3178789)) (node (node (lf 6375858207) (lf 900819985864507432) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 134704670924888) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 6051225687487578062860) (lf 131407277777063) (lf 131407277777063)) (lf 3211601))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 1237127) (lf 1237127)) (node (lf 10994736874783047434250) (lf 119858310889516) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99740291233317385788735498) (lf 134705744511008) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 7305649328194964455450) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 704523) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 8486457137089800208438) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530389) (lf 1103512765085892696) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 8560181054193896308774) (lf 3318163) (lf 3318163))) (node (node (lf 14564139145) (lf 1008911880116764700) (lf 14564139145) (lf 14564139145)) (node (lf 104466222497946) (lf 8412697198885266473044) (lf 104466222497946) (lf 104466222497946)) (node (lf 15101313240) (lf 7231871349203642138632) (lf 15101313240) (lf 15101313240)) (lf 3326251)) (node (node (lf 3422871587) (lf 123159530078248) (lf 3422871587) (lf 3422871587)) (node (lf 15369576645) (lf 1103492968507588616) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 7305649320498383061004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 15301640232) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 134700106776596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 7305604288900155785236) (lf 15638241481) (lf 15638241481))) (node (node (lf 1400971) (lf 981879282806915083) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 954868679756480564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 1103489671985922086) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 891809487940616224) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 16643981323) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 1008916280579260480) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882121) (lf 6493920521460625080328) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 8560289158177139441734) (lf 3260687) (lf 3260687))) (node (node (lf 14698111123) (lf 1026943870812586012) (lf 14698111123) (lf 14698111123)) (node (lf 12819292319) (lf 15301640278) (lf 12819292319) (lf 12819292319)) (node (lf 59930430971941) (lf 7305766411889671651336) (lf 59930430971941) (lf 59930430971941)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 7822239236948668891180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899512329) (lf 1103472078725873686) (lf 4899512329) (lf 4899512329)) (node (lf 129207784521898) (lf 891813891221798932) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385041) (lf 900819990092513334) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1035944469373550644) (lf 3288719403) (lf 3288719403)) (node (lf 22549168144) (lf 1103490772168654896) (lf 22549168144) (lf 22549168144)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 7822194192156302082076) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 8634103152771341254720) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398278219) (lf 7231799291609604079624) (lf 51133398278219) (lf 51133398278219)) (lf 3277083)) (node (node (lf 846763051944411276) (lf 1053936877918584872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 1117019166458445926) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 6493920523659648335884) (lf 61029942616135) (lf 61029942616135)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 9060401163) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 8043735273822407524396) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 1103486372645683226) (lf 119310502109321) (lf 119310502109321)) (node (lf 1076488969238724782) (lf 7453250300183650320406) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433739) (lf 981901273039798283) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 15301640244) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1103490773510832196) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 7305703377987562766374) (lf 893021) (lf 893021))) (node (node (lf 12282224791) (lf 10469408796) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 15034024008) (lf 16711688377) (lf 16711688377)) (node (lf 1576312102153994270) (lf 882780298318970888) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3227943)) (node (node (lf 12819095703) (lf 1035927976698888232) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 1103466580228128776) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 7010456379322219577356) (lf 131407143526599) (lf 131407143526599)) (lf 3342673))) (node (node (node (lf 40134926016521) (lf 3489988619) (lf 40134926016521) (lf 40134926016521)) (node (lf 129204227498147) (lf 15033794604) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698504387) (lf 1103478676735262756) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 139273) (lf 14630469639) (lf 139273) (lf 139273)) (node (lf 12953460881) (lf 12214517814) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 5682227753418909384712) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 972878684649324680) (lf 7822320292945868685340) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1548461) (lf 1117015867118256212) (lf 1548461) (lf 1548461)) (node (lf 7181475939) (lf 7231889363602151653384) (lf 7181475939) (lf 7181475939)) (lf 3457325)) (node (node (lf 11476967587) (lf 1117009263874179112) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 1103512759717183496) (lf 14295801989) (lf 14295801989)) (node (lf 57731273498665) (lf 828753600296828940) (lf 57731273498665) (lf 57731273498665)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 136347495612456) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 1103472078054785036) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500738601) (lf 7305676342096147333132) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9740205152083120300038) (lf 9060401192) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633859947400709554314) (lf 126455380754476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 1103490771363348516) (lf 13624713357) (lf 13624713357)) (node (lf 2007219) (lf 7453250302382673575962) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 128657893941354) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 1117015865104990262) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 6493884492663606050824) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 972886383511928902) (lf 3293449) (lf 3293449))) (node (node (lf 10404098780955983101962) (lf 109961632350236) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7231916385199915925512) (lf 15369789635) (lf 15369789635)) (lf 3244337))) (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 16643981352) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899528773) (lf 1103478675661520916) (lf 4899528773) (lf 4899528773)) (node (lf 61030076604459) (lf 855765297221861396) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887652990688889487364) (lf 105557411659783) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 1035933474257109044) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 1103478677137915946) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 972886377069330464) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 900805692213231644) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 8412670166292385923136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622493385) (lf 7969660047360073564168) (lf 123709622493385) (lf 123709622493385)) (lf 3277077)) (node (node (lf 15944730714125) (lf 8634103132980131954716) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 1026943874973335642) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678058756990325784612) (lf 7969885227341442498568) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 100067101294636) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286921) (lf 1103489670912180246) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 8781541973183208931348) (lf 1957999) (lf 1957999))) (node (node (lf 385031) (lf 12214255627) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 125351037157428) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 134703329247300) (lf 5704933395) (lf 5704933395)) (node (lf 136905775456441) (lf 909828290805055524) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954848892909928580) (lf 9150359765465805717532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 9150539933640156676168) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 693629111553441800) (lf 122610245066955) (lf 122610245066955)) (lf 3522845)) (node (node (lf 4228128799) (lf 109955995041832) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 9150621013826612281444) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 7453151215494289850380) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 954848891969896476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940892388331929636) (lf 116559775957036) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044945627757707400) (lf 134701583253536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15973810352) (lf 747682203089240090) (lf 15973810352) (lf 15973810352))) (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 900819986804178998) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 1103500669249847366) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 14563860629) (lf 8412535038512355262492) (lf 14563860629) (lf 14563860629)) (node (lf 12684976283) (lf 126457259802696) (lf 12684976283) (lf 12684976283)) (node (lf 123160269373598) (lf 1044909887320227848) (lf 123160269373598) (lf 123160269373598)) (lf 3457321)) (node (node (lf 10625612834976808796176) (lf 1026926274868150312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953940559313576148996) (lf 1103478674856214536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 101164465258508) (lf 131407143297191) (lf 131407143297191)) (lf 3473749)))) (node (node (node (node (lf 548871) (lf 3359079) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 125359358771240) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1103489670241091596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 891813890684928012) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1138699) (lf 126452897726504) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 954863182198259764) (lf 24741897609229) (lf 24741897609229)) (node (lf 13557596300) (lf 1103509463061299236) (lf 13557596300) (lf 13557596300)) (node (lf 1859795) (lf 101166075904032) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1835019) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907479) (lf 8190984947447971807240) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244301) (lf 1071967774337515594) (lf 3244301) (lf 3244301))) (node (node (lf 10404368998033136959498) (lf 116558702215196) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1432179870104141854) (lf 123159932780630) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15504007331) (lf 882806691161735176) (lf 15504007331) (lf 15504007331)) (lf 3375413))) (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 954857684640104492) (lf 125355869642884) (lf 125355869642884)) (node (lf 7047028807) (lf 1103490770289606676) (lf 7047028807) (lf 7047028807)) (node (lf 109412288167125515646877738) (lf 7305649324896429572116) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11611021453) (lf 119852807651339) (lf 11611021453) (lf 11611021453)) (node (lf 103915460010125) (lf 1035937872303685684) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103492970789290026) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 7969741127546529169444) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509587) (lf 1035913683047612444) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957911) (lf 1026926274868330560) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 5682272789415183171592) (lf 14564368585) (lf 14564368585)) (lf 3227927)) (node (node (lf 10478164980977407000588) (lf 136349911810076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 126458467762266) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099005867797004484) (lf 8560289124092278980616) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1008911881190506540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 1103509462121775126) (lf 119310502125765) (lf 119310502125765)) (node (lf 1648378493358686254) (lf 7010456384819777716246) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81605370723245044590002182) (lf 954873077803057163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 123159932780596) (lf 7449600047) (lf 7449600047)) (node (lf 102157552558725185994768402) (lf 134705074077790) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1121531563521933496) (lf 7969885242734605287460) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256632915856606773254) (lf 900805692213329948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 13422477384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 7231817306008113594376) (lf 122060489244826) (lf 122060489244826)) (lf 3277089)) (node (node (lf 6375596059) (lf 126450682724392) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 8781316788803793485836) (lf 128108608643239) (lf 128108608643239)) (lf 3244363))) (node (node (node (lf 319495) (lf 123155772399644) (lf 319495) (lf 319495)) (node (lf 58826892337187) (lf 1116987273641639980) (lf 58826892337187) (lf 58826892337187)) (node (lf 12175256455500754599946) (lf 134703462531104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 891797393312579610) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 126452897726550) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 954863182332723254) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974708232082422267924) (lf 1103500669518282826) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260675) (lf 1071957877524906022) (lf 3260675) (lf 3260675))) (node (node (lf 12416360585) (lf 7822284264148849655836) (lf 12416360585) (lf 12416360585)) (node (lf 12013887643) (lf 1026937269984608340) (lf 12013887643) (lf 12013887643)) (node (lf 15101313240) (lf 7969732104954111623176) (lf 15101313240) (lf 15101313240)) (lf 3244331)) (node (node (lf 2617548835) (lf 1117002666804314152) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 891787500862357512) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 6272631652368769122316) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1035953265466703912) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486189767) (lf 1103509461450686476) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016103) (lf 6125012668180596998164) (lf 16712016103) (lf 16712016103))) (node (node (lf 614411) (lf 94561490010123) (lf 614411) (lf 614411)) (node (lf 11068532859376786292772) (lf 1035927976698888244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 647239) (lf 101166210785318) (lf 647239) (lf 647239)) (node (lf 2007157) (lf 891803990382395424) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 7822320312737077985344) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777753) (lf 666607513789169672) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 7969885260326791331908) (lf 3162383) (lf 3162383))) (node (node (lf 14698127515) (lf 1008926173768138780) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 136354475212886) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1044936277747367944) (lf 1876069) (lf 1876069)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 1035922479140732972) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 1103509461987557396) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 7305676346494193844244) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 6346382602072256233604) (lf 136348770959412) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 981901273039798324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 184723188547600) (lf 1103512761998884906) (lf 184723188547600) (lf 184723188547600)) (node (lf 16712130743) (lf 7453250307880231714852) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 774704901304713244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 1053965470992777280) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 6272568599774962565128) (lf 16711885001) (lf 16711885001)) (lf 3162395)) (node (node (lf 86321998758028) (lf 954857684640038952) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115490054320) (lf 1053967672163516516) (lf 106115490054320) (lf 106115490054320)) (node (lf 1099005867796758692) (lf 6051198665889813790732) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1008916279237083180) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 1103473178505953306) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 828752501456273430) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433745) (lf 13422362635) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 136354475212852) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1103500668712976446) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 8560262117887677497380) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546408279781031942) (lf 123155771719708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 1035951073020133448) (lf 12953526455) (lf 12953526455)) (node (lf 6241869853) (lf 792708304429383688) (lf 6241869853) (lf 6241869853)) (lf 3195173)) (node (node (lf 10671579287) (lf 954863182198259752) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1103458883646619656) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 6125012663782550487052) (lf 135805324288199) (lf 135805324288199)) (lf 3244369))) (node (node (node (lf 1368199) (lf 1116978478823964700) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 1026943871886327852) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 134706147213344) (lf 13893198019) (lf 13893198019)) (node (lf 1007667) (lf 7453223280784909303834) (lf 1007667) (lf 1007667))) (node (node (lf 139277) (lf 1138774) (lf 139277) (lf 139277)) (node (lf 106114751766673) (lf 116560447045686) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1103509466953613406) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326211) (lf 8191327237512327004198) (lf 3326211) (lf 3326211))) (node (node (lf 101165137297544) (lf 8412580074508629049372) (lf 101165137297544) (lf 101165137297544)) (node (lf 103366039781530) (lf 119860995244116) (lf 103366039781530) (lf 103366039781530)) (node (lf 1843416) (lf 7305658325498614562824) (lf 1843416) (lf 1843416)) (lf 3375405)) (node (node (lf 6644097059) (lf 1026937269984591912) (lf 6644097059) (lf 6644097059)) (node (lf 13490495621) (lf 1103500665089097736) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 7453223273088327909388) (lf 1908841) (lf 1908841)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1117019159478976552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 1103472078591655956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016073) (lf 7453178241490100633620) (lf 16712016073) (lf 16712016073))) (node (node (lf 1663115) (lf 123156845395975) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 105558888153140) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1103490771497566246) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 108863999754272) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 774704900767809564) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 8412616123096857378880) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 828743704423596040) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 8560289168072744091736) (lf 3293455) (lf 3293455))) (node (node (lf 8043492070650799079562) (lf 1035951070067343388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 1117019159478976598) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731139018789) (lf 7305793433487435923464) (lf 57731139018789) (lf 57731139018789)) (lf 3244351))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 819749695953223724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 1103473178237517846) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071985919098699946) (lf 7305793440084505690132) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647185) (lf 954863182198259723) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1053958868151468084) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1103492971191943216) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 7969786163542802956324) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108525670547) (lf 8043555121041219354652) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 125357211287616) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (lf 3293467)) (node (node (lf 103364630315148) (lf 1116987273641295912) (lf 103364630315148) (lf 103364630315148)) (node (lf 5570601027) (lf 15436873830) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 828743704692031500) (lf 61029942616103) (lf 61029942616103)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 15033491467) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1008922876306948140) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 1103489671180615706) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927409) (lf 7305703369191469744150) (lf 16040927409) (lf 16040927409))) (node (node (lf 1695883) (lf 123159530496084) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 15435874356) (lf 12819226791) (lf 12819226791)) (node (lf 51132995625029) (lf 1103500669115629636) (lf 51132995625029) (lf 51132995625029)) (node (lf 1711434936395595868) (lf 7969786164642314584102) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100615985488019) (lf 7379517370382741323804) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 8486529204579442917448) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 891787497707929608) (lf 123710025195727) (lf 123710025195727)) (lf 3260711)) (node (node (lf 14966579351) (lf 1053942375476805672) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 134699301470216) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 7305604284502109274124) (lf 131407143526567) (lf 131407143526567)) (lf 3277139))) (node (node (node (lf 9740061023700435124228) (lf 100059182333963) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772000427) (lf 8486529189186280128556) (lf 15772000427) (lf 15772000427)) (node (lf 15772246211) (lf 134702523777060) (lf 15772246211) (lf 15772246211)) (node (lf 111830139851395718072385586) (lf 7305658335394219212826) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1008926175512969270) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 630578716770140168) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 7969885249331675054128) (lf 3178761) (lf 3178761))) (node (node (lf 118759605059720) (lf 900805693153017884) (lf 118759605059720) (lf 118759605059720)) (node (lf 1548445) (lf 15034122324) (lf 1548445) (lf 1548445)) (node (lf 7181492323) (lf 7305676339897124077576) (lf 7181492323) (lf 7181492323)) (lf 3506477)) (node (node (lf 12013838499) (lf 14227767336) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1103463281961631756) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755017) (lf 7305658327697637818380) (lf 66527500755017) (lf 66527500755017)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 704552) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 1103473177566429196) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139051561) (lf 7453250294686092181516) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 13490004101) (lf 119852807553035) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 9150638997438796218412) (lf 1417261) (lf 1417261)) (node (lf 1654980) (lf 1103492970386636836) (lf 1654980) (lf 1654980)) (node (lf 2023651) (lf 891813891624452122) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 128657893703691) (lf 11879456905) (lf 11879456905)) (node (lf 11289650596080848748562) (lf 15033876534) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 52232641470487) (lf 828739306377019400) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326217) (lf 999907981276201030) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 1008922875233206300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 126458065109076) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 7305703361494888349704) (lf 15369789603) (lf 15369789603)) (lf 3309873))) (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 819749693805723692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 134702523645972) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 891794094777696276) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 9887652997286160605194) (lf 105562444922932) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103915728511141) (lf 12885426228) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 134702523826218) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 1044943972181000224) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 85767678656540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8486457142587358347328) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 8191020976244990836744) (lf 136904298930389) (lf 136904298930389)) (lf 3326229)) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1117015867520909402) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076771388835266596) (lf 8191246156226359771144) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 7379562415175108132908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047028745) (lf 1103490770423824406) (lf 7047028745) (lf 7047028745)) (node (lf 61030076833839) (lf 693636808134836246) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 900825483422728203) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 126450683002932) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 134703463465030) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 1044936279626416164) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 116561655005256) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 6051225685288554807304) (lf 122610245066907) (lf 122610245066907)) (lf 3178785)) (node (node (lf 6375612447) (lf 116553870114856) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 7969660049559096819724) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490121))) (node (node (node (lf 1105927) (lf 954848888546885643) (lf 1105927) (lf 1105927)) (node (lf 10920940888539839889416) (lf 123156845740076) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1044953874296258696) (lf 16443179040) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1900720) (lf 765696601867157530) (lf 1900720) (lf 1900720))) (node (node (lf 1695903) (lf 14227767307) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 1008916279908171830) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995510293) (lf 1103503967784779846) (lf 51132995510293) (lf 51132995510293)) (node (lf 3195139) (lf 972878685722574886) (lf 3195139) (lf 3195139))) (node (node (lf 12416376969) (lf 8486322014807327686684) (lf 12416376969) (lf 12416376969)) (node (lf 12819259563) (lf 128656283091016) (lf 12819259563) (lf 12819259563)) (node (lf 1008928926708908190) (lf 1071931485487104008) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522857)) (node (node (lf 1297054836638056464) (lf 123158724673576) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11953940565910847266820) (lf 134702523547656) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 135805189808295) (lf 855760899175350284) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 126458870415400) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 1103490769752735756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 6051207677487115059220) (lf 15638257893) (lf 15638257893))) (node (node (lf 106507) (lf 126453166161960) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 100061329932340) (lf 26941055082509) (lf 26941055082509)) (node (lf 1605772) (lf 1103512761596231716) (lf 1605772) (lf 1605772)) (node (lf 1859763) (lf 891802890870751264) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1117018060974129252) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 126456051843126) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 8559919828922833928200) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 1071984267011932264) (lf 3260685) (lf 3260685))) (node (node (lf 87421711769747) (lf 123155771998236) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732417495893667069982) (lf 14630469718) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442819) (lf 891813890416492552) (lf 15772442819) (lf 15772442819)) (lf 3391797))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 94563771777068) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 1103492969312894996) (lf 4899528713) (lf 4899528713)) (node (lf 131407411962059) (lf 8560027921910960783380) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10537246853) (lf 15033491508) (lf 10537246853) (lf 10537246853)) (node (lf 846773498580123812) (lf 1117002666804314164) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 909820591472197674) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 6494019616045590200356) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122323) (lf 1053928081825529884) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 8412697187890150195264) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 675614713043927048) (lf 16711885013) (lf 16711885013)) (lf 3277079)) (node (node (lf 86322065875085) (lf 819749693805658152) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304824) (lf 128657491050586) (lf 106115624304824) (lf 106115624304824)) (node (lf 1099005867797004452) (lf 5534689831825006821388) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 8412580083304722071596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 1103512760656707606) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503516619794991923246) (lf 7305604289999667413014) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 123158725189704) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 14630469684) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 134705745166440) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521802424) (lf 8560181053094384680996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777031044682629126) (lf 954848888547082268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 1008926176720928840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 7453178234893030866952) (lf 122060489179290) (lf 122060489179290)) (lf 3326241)) (node (node (lf 4228112407) (lf 136347495333928) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 6272568601973985820684) (lf 135805726957799) (lf 135805726957799)) (lf 3342667))) (node (node (node (lf 581639) (lf 1026906483658555403) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 1008926174841880620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175328513094792527882) (lf 134704670638112) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974899) (lf 6125057707475405668378) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 136348502523990) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 1008922876978036790) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726246480931749908) (lf 1103503968992739416) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3285391) (lf 7305793449980110340134) (lf 3285391) (lf 3285391))) (node (node (lf 14563844233) (lf 864776896133988380) (lf 14563844233) (lf 14563844233)) (node (lf 104466222563498) (lf 1117009263874195540) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101313240) (lf 8560027915313891016712) (lf 15101313240) (lf 15101313240)) (lf 3260715)) (node (node (lf 2885984291) (lf 13422362664) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1103490769484300296) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 828752500785184780) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227993)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1053967664244621352) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 1103512759985618956) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 828747003763834900) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155211) (lf 819749693805658123) (lf 1155211) (lf 1155211)) (node (lf 90673421184014633310388236) (lf 12214255668) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 778319) (lf 134702523793446) (lf 778319) (lf 778319)) (node (lf 991349) (lf 891806189405683744) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 15704342539) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 900825484362317888) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106603593) (lf 6051198663690790535176) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 8191327255104513048646) (lf 3211535) (lf 3211535))) (node (node (lf 10671579283) (lf 8412697168098940895260) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 1835094) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520101) (lf 1071957875511640072) (lf 59930162520101) (lf 59930162520101)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 1116987273641361452) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286981) (lf 1103512760522489876) (lf 5973286981) (lf 5973286981)) (node (lf 130857656139946) (lf 7453250299084138692628) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 139275) (lf 425991) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 123159530078260) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 22549217296) (lf 134702523875376) (lf 22549217296) (lf 22549217296)) (node (lf 16577781943) (lf 828759099465662500) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645083369476) (lf 6715389547731715719196) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 1117015865776078912) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 6493929528659879837704) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195163)) (node (node (lf 103364630364308) (lf 123156845396008) (lf 103364630364308) (lf 103364630364308)) (node (lf 1597507) (lf 1117018066946818148) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 6124985642184786214924) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 85770966892555) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 8633977040986658373676) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 1103475377529241626) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 828753600967917590) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 13422911560) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1835060) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1103503967247908926) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 828755801064947750) (lf 1007725) (lf 1007725))) (node (node (lf 10671546515) (lf 1026906483658752028) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184567) (lf 1053965471529648200) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 101164196823048) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 12819095707) (lf 123157516566568) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1103463281693196296) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 6272586616372495335436) (lf 135805324288167) (lf 135805324288167)) (lf 3260753))) (node (node (node (lf 1630343) (lf 10469212171) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 1053965469650599980) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698537163) (lf 1103473179177041956) (lf 14698537163) (lf 14698537163)) (node (lf 811091) (lf 8560027925209495666714) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 123159932780555) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 123157516828726) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 5460866824533992112136) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 7453376411968333201450) (lf 3350935) (lf 3350935))) (node (node (lf 118757323341960) (lf 8486367050803601473564) (lf 118757323341960) (lf 118757323341960)) (node (lf 104465551409306) (lf 1026943874570682452) (lf 104465551409306) (lf 104465551409306)) (node (lf 1859683) (lf 7969741112153366380552) (lf 1859683) (lf 1859683)) (lf 3391789)) (node (node (lf 87650737709102135901454371) (lf 1035944469373550632) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125908377215173) (lf 1103503963624030216) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 8560027917512914272268) (lf 66527500755045) (lf 66527500755045)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 15435874344) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 738671711003901972) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1117020816129425608) (lf 738671705165398036) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 123156846141484) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 981890277923356724) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 1103500667102363686) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 130854232637472) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 85765396955164) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 109964048269376) (lf 34638307680279) (lf 34638307680279)) (node (lf 1549287205854937160) (lf 7231790284410349322248) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3326223)) (node (node (lf 1286173) (lf 1117015863360159772) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 15435874390) (lf 1581121) (lf 1581121)) (node (lf 59930162274341) (lf 7969876220142187741192) (lf 59930162274341) (lf 59930162274341)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 1008906383632285740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 1103475377260806166) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 7453376399873705295892) (lf 7315742821) (lf 7315742821))) (node (node (lf 253963) (lf 123157517230134) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1117009263874179124) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1103500667773452336) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 855785095276511268) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537312389) (lf 1008900885000323100) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 1008922878185996360) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 7453160220494521352200) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326235)) (node (node (lf 1302559) (lf 11543085096) (lf 1302559) (lf 1302559)) (node (lf 6644342851) (lf 1117021365481701482) (lf 6644342851) (lf 6644342851)) (node (lf 57731273252903) (lf 7010429357724455305228) (lf 57731273252903) (lf 57731273252903)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 8412670155297269645356) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906121) (lf 1103500666297057306) (lf 128107668906121) (lf 128107668906121)) (node (lf 1949928) (lf 891813891356016662) (lf 1949928) (lf 1949928))) (node (node (lf 1302663) (lf 1026937269984591883) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 15704342580) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 1103509465208782916) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007229) (lf 855785095410728998) (lf 2007229) (lf 2007229))) (node (node (lf 819742003734659206) (lf 7822239228152575868956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819341483) (lf 9150611991234194735176) (lf 12819341483) (lf 12819341483)) (node (lf 123710025195679) (lf 909801896485847048) (lf 123710025195679) (lf 123710025195679)) (lf 3309863)) (node (node (lf 14966841503) (lf 1116992771199516712) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1103472077786349576) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 738667307118886924) (lf 127008828350631) (lf 127008828350631)) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 109960223064104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452195) (lf 8634103141776224976940) (lf 11745452195) (lf 11745452195)) (node (lf 15772377291) (lf 101166076616740) (lf 15772377291) (lf 15772377291)) (node (lf 2023669) (lf 6494019610548032061466) (lf 2023669) (lf 2023669))) (node (node (lf 270353) (lf 125359359058020) (lf 270353) (lf 270353)) (node (lf 1466419) (lf 8412697182392592056374) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 6051162634893771505672) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211529) (lf 8560181059691454447664) (lf 3211529) (lf 3211529))) (node (node (lf 118759605043336) (lf 1008916278163341340) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953559213) (lf 8486529211176512684116) (lf 12953559213) (lf 12953559213)) (node (lf 6913024035) (lf 7453250292487068925960) (lf 6913024035) (lf 6913024035)) (lf 3522861)) (node (node (lf 15235063971) (lf 15033090088) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1103464381473275916) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 6494019602851450667020) (lf 66527500754985) (lf 66527500754985)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p35219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a284ac159024d424e0fc8226a123034c06b856a8ed71dac139508f85b6196a846c07100aa022a38dc0510c2e022a066c71b0199422e0b38352a11314c42ba4f97820e00a4011875788ae022a396c75701491c9641087248e3301a406680690e3220cc3968f970299421e14382ea8de7126c379508581263ff2841c5d90cbd42067e586fc8de701a404a86f320b941fe39b87baa0fb025c04e848a9fb73f6c0664fb585863ed23e5c8450f9541ee04d82cf01d51c5603480cd0e2a210c37e8081000e413a83cc2f901d541de7fa848aa0eb01a483a4fdd819a3f740a747bd819a1c5438c884310661bf43de907580fe00242054483813a120a839c09f091541c603a82d101d541be21d84b2a0b301a482c506d874225aa835c3231f7d41a6258856aa0cf00f4052471d819a1c74832c7fd10461932831c2d10cc541861678662a0bb124c03483c120b9417e034905d885e103282dc0cd0e323ffc0405059801201fa38fc71f0199415e034814ea0ab183c1144f97863a091a3dccf970f71414e7ff87d48dd701a437550518e2a0332827c22d047920ae425882b0cf941360348253008201f2825c2f7076141267ff8784a08f3ec4042504581ee095c15e8fbea08701a4021844100fd41061d082ee9f7f01a47f387fd0ebe08ec00a80071f7d3f9e03487050e623f9a7edcfdb04811e7e410879e9f8b03347e281e8a07f0a1c17e4fc9803603347e486e68ee31ff43b8503d85aa196a3d9c8330f6540ee1128229207307ec15947c38f4a1f0a81bc7fd0e791d5e3ab80cca06b016c151903383f6088a38bc7170199159606684b90aca1c52818c2d50cbd0e9e80a83a6a05f041417e502da0020792815c2f705653f460fc8fd0a05301a407780a100fe409e7ff870ca04b044c0a64fab80ea3eaa811c0b3056909be049826ea0430b9c1d3501f80d203dc0e181e5029a40767ef874aa0371f6c3d28712a0331dc43fe8710a02f041415482fc9feb025c08282a91fe9405641c87a8a0271ff4378501185a2091a807c6bf201b1b7441b884b1091402e3c98765904e1d9237dc6fb0fcd3eae1688faa8feb212c3fa500985c617d43228660907320ec41c50078e3a03323f0c84b0fc1401617186628def040c37b4faf81a603647d7476b819a3f243b5476990861da2801c1f10b82090a3adc8330eb540063a58fff90661c027fbc06d04ae3fda7fec06b019a3f740aa4ffb878e123a7fcc69d062a3e6c35f4fe38ed63f8c1754ff7807e01f2385c8450e153ece7d982ea9e6719f436e8f3310513fd602d80b49fdb21143b54fdb9fb61d6a7ecc06d1fd91d5e38a88430e111bde04b805101691bce3e180cd0dee1c7a372c7570ebe1b9437986fd0f823f627f9c71901991bae06687150e321b9437586fd0f7a3f667ec80809fe320cc3de4fef8ebe1ff43e04fed83e208f27f5c3c10a16104a7f4c1130ddd3f9e03e800502993f9605082e90e163f8e42287829fc33f7406646ef8dde03327efc8330e593f763968fdb90661c62377c6ef0e351e1e37987869fb300242064fd780b6088a394c8430e513f56035804101ee3f4e03e8fb1819a3ec437e4fd185ba01d419782468e77208439d472f842a2e42377c6ef0e5e05327ddcfbb0ead3f3e0e4814c9f9b210c3ab4737908a1cda7e5c8430f713f2642287169f8f1d1c0f34fc59f621d1a7e1c0d305f93f0639788210eb93efe0a6807d1f7b1ca47ddc8430df93ee63a48721908a1c827a4c09d1e913ede379875e9033212c40c422d8ebe0334379871c844b0894011822c9f6b07c411d4fb3819a1e047d8c8430e293ebe02c80b49f5b01d416e8fab83f2091a7d4c077078a10727d3c025006e088a423c8470db93e9635183f109f13e8e10182050d251bee37d883e9f431a8c3704f9f8156123a7cec3d7091d3e6e41b878f90961e3a37cc8390df21ea41d14f9985c60e8a7cbc6e51f2b1f4425a4f938d5a10242884f918d6a3e3e34f83590d9d3e0634f8f809f1b07fc01c479990aa1e627c5c37d0dc13e2629a8f7e9f0f0df47c2c69f0dc13d3630e865e8f230c5c36e8f4d0f211b0634b86c09f070c0411a83248fc720ec3f147f390aa1fca7c0c6150d953dfe34f861d0d951fae42a87ea9efb0dc41b9830f05093dee41d87909ef30bec17980ea9eef02ac0dc4f7584120b6c1424f738d023cd27b8c2d705093dbe1fc84869edb0f8c00d87af10861b8a7b5c47f090d16b635085ac9ed31a6c28b84bf09d13d9e1b88375013607ec16c82849ecb027425383cd09053d8e175875710861e027b0c37b06e93d7e25681dd0ac53d761bf86e0883301dc20c4f5b80120014000849508561414205814f1eb31efc7abc8210e5d3d5620d8f538b9617543494f5181ba038c01c4f4f8dba20147a6c83b109907fe0fe81ff0d253d2e03b84a708313d2625484829e8f197c33382d51e8b12c40754f43823613627a0c493096d1b4634f86d09e7f01c4083808a9e7b01c422e808a8acb210c3e845618aca039c2b04f3b8dba0e8c424884b0f4d3ce63418f3787061b8279ac3810dc13cce42a88469e631a5c35f85a31e5f20dc401c84b10053cb634186e09e5717947904f29824a0672793c6970d561b02792c4d109a600e2791c6970d8219bc18a4f2184020b5c1274b1b9656146c58d4ae795ee146c5734f1f846a099235ec6970d79) (ReplayFast.packedGroup 6 0x455e02f8228a2ab0f0421a9153881a45468408080a29f01ac285883b1eb205528a6c04500d603c48a4883122971ca43845149834e02828a3c2bf07420e2a8a2c6a10451450e02180f904c6110404051418b1218d289fc04308521034794d08100fd151e2a38f28a27b16ec324513b8a6215ca877c0a121de079a89cc1071e7b015c79e5137839e0c8c0a65003858607c4801513581ea0124052513380aa117c0455013a02608f2898c041010142ae2c890aaa25f14e42b145e1806a046408d84210bb7176c2f0869287a30f441e786928ed7024c162876aa25b3eec11e5025864640947e0823aa2570aac0d986f6a2531c3c051512783da4134892cfbb04753c3624c84951e1a3c0c2e89123889e106a890c4970ffd447e03981db01d544761d582fca2370eb43705119807a10ec8845117888a445603f91138e0e44463ed84b8a21f00f40d180a29f8f1ca47e3510d8b0616b2885c4990ac944267ed807ea20f0b1c7f947118ee21c44411510585561b82881c39d22030c241ba50ff872e03aa87ec1df1e8943ee2c4863aa1f30ee420550f78ca603aa87ac11502bd43ce2db841aa1e3079c05190ef8e161d22876c3cb080143ae11e8019081943a625684209e8b0b847a250e7895a107a872c5830c75438e391870ca1c340040f350df878a43762568418a1b71c3405150d98fb612ea86bc037045143562278418a1a7174421050d19eae1bb2867c2ad0dc143361e28418a1970c741ae50c9a0a612ea863c4450109407628181e7203a053a862c50b02a9430e3ff8fc6a183139409a50bf833e051285ec13521771c9437650b9878a108285bc029044542d63c382eea16716dc21050b19ffe020284ec3b9081941be25780eaa0cf1d6c3ea505f878a113c200505785c20e72828c5ab0801413e28887ed0f15411608981c10e121cd40c25041888a12ea814c3c50801400e050901904e10f2e1e583c90d253fbe03e8feb9f7a3f3a7f2c49909693f8e15d828903de3f8c138485581e6011c14788549fb71bfc38580a286a33ed43ae8f571f9d0d261a4868b06a13f567f7840c8e3301d438c4f55894a193242ac08f1fc91cb6047872c90a701b4827485180da3f6a427c0771ea91b9603786e4909b070c7ea484b81f641ba424c4970971211615f9040908701bc801483b893a3faa419c08f205120c60e1909c8e3701c438d475780ee1d5a416c1c320ad209e0e19044904b125482f4823811e419a410c05f04450206034808080fb01a403e408380d2020a03fc06900fd021603480848c571b4c315462d8da618b2314c6d30c51189e36986268a871b542a1453f8daa14fa2d2c6990b49169e34c85a6830b02440c2423b80da08ea052c08f014909c60498270830f02440c3418d81220632207c06f081d1036037840c8143023c050446f812a11ba205c06f0815104e0378412882301bc20841898122062211fc06d047d090e0368242847b01b411e424180da09020aac06b02a9053e035814e82a301ac0a8415380d6054a0a6c06b029911b604a846c88e3025423840a3811e028a053c08f014d0c6634e8318862f1a7418b431b8d3a0c6a276c69b09d913c634d84f089df1a6c27744eb8d3613aa18ac69d062909ce049827288e7025423946bf8d2e1afa2a0c6d50a811b0e34b86c289d31a6c274418b8122062a2d0c6990b41168e34c85a2900b20ec402481f909620b23bbc84b0eed1d0642587408dd320cc37448139066204a3f7c8330fdd1c8e41987228fff210c82846e390861b8a3e4c843103d1eb642187c88f571eb43d547978f5a1e5a3bfc7ad0efd1d9e3d687668e8b1eb43a247f98ffe1fe23f6c7ff0fd91f9e3ff87e68f8f1ffc3e347438ffe1d0a40ec8271039204641388108f8b209c3e24807904e201a37ac8550de907de42a81f6902f215440b480d90aa20323d2c7a510491f6e3d287da8f6f1e943db47fd8ffa208a40ac7fd1029133641084cc860f208418347fb90421fea3f8c8210fe11d36410874c8dcf211437347b1908a1ec23aac8450ea91b7642986dc905f214436e482d90921b72414c84f0db91f7642686dc8cfb20c433e478b905e19f23a8c82d0cf91bd6414867c899b1f7426643078f160c1a0fbc75103ed006e37a801a8de31bc400d46ed8dda006a374c6e900351b9e373801a8dc71b8c00d502d81ee01a481650af83960b141c54fb580da3ed27e7c11300d63f3a856c1c12159404603a90109eeb026c7ba4f7181363dc22d7c6a10b5d3cae03a8f2a848f01d4123424f80ea093a125c0750495092603a8248849b01d4126428581360a12365c69f0d9513ee35184fa883701dc20d415f80e6057a05ac097016916d635085b48b631a842d845b38d4216ca27fc6a309fd13e635184f889fb1a8c27e408b80e2022a366c69f0d991b3e34f86ce9e530264794419d8132067220ec0770839107e03b841e9f031acc7c04f4b879a3d2a79fc0551e7d3c8603a8f20a05b40b403e50ad8122043c0d08184a157163c01c50a98f261dee413877a8e031c04419878520813fde07c8ff6a14f0afc07e83a105d1429612882eaa04b072c03683232049428e1d082eca1431f4425b442180ee108281bcfe70f431ff43d0475fa06e1d7a3e7c7a50f9d427e384873590861cd2809c01b20261d7a84ec10d0299426e2ce8b90a1330854798509783f2)) (q (ReplayFast.packedGroup 6 0x2cc24752a7899e158a952c42310fe14da951c3c108d947ee0e491fa919f10ac94d88cea1c720dc7c8c78f06293c6e35192589a2733ec68a8cf70346344a67dccfb19fa06946a24cfb834e068467d4ef58146438c09a4da780e2023c04a8d07090a364243fc87f1b4e1b247c8852f084601dc038802b003a3bd478d8d8e9deb108c038802b003a10bc2128ef4a53f36b46c7529780ee01c4694842d1a41454e00c800722a5350e03b807300e2350c2168d3ca52301dc0388d65085a3572943c889120622fc9484da79f224a6c6d34f9191a614d443f4f1d86fa4a5a78dc42f087618642008f009deb4a7c6c64ed380ee3b4c76dc42f087638f2769c07700e2347e69084251a3d36b6217843b1e0136ae35a83570d99369e03b80711b563c6c2238da69b5710bc2168dac919f01dc0388dab085e3c5a43fd29b10fd22ee25f84e890ff22ec03b807500e200740148dab1dea3c5c217887f04a6096c76992871e3921fe03b807110fd22ee45d888890ff3b6c43f48bb9f2201dc0388edb119e01dc03888bb08561114950d29b1b4d4a7e30c8400a27f0ee489f48cf80ee01c44678edb8c3a119a755c07700ea01c46ba8eab04ba3b6a467c8cf253b01dc03a8071085611146ba4d8984a2094c6c448d1a46a0c5245dc8bb1f02234245fc8bf120608d4444529b81c6037c2b44fc184863f040aa5299870602cc15b51c18706470294bc195036d22162048884a52b0a7417e529384ae094c75b48d1846a2342948c07700ea18042048ef2a51f01dc03a928d8b0217ba945c07700e2363c1298ec2a51300740148228a50f186411452198dbe486283ac7030f7e10bc83a5147838a451a942c2bd10a51b96372823ca5071a34348820aa5030a14184927f86f60dc293ec3b9084e102a93dc1ed24f30b2c11e5277896642c685887d4a4eb12bc20d52738bb24802938c0d701aa196a937cfa3048d4066145926f030a001400a9018a4df1cf439d87710e1e09bc00380a0a4db3e2c05a526b8a7a0632934c1d3059a0e4280cc2bb2031499e03581d1200d49961618242a4c704840af52618206022a92fc2710ee61e94324522fa45e19221d2c3a50d854976414881d0c4d470e1bc91c2a4b701d4124802f01d549661bc86e0a4af1a9c35e452b8a563e9292ac3df244b15ec2d0466d8cda19bc91251a387be468a929c47f091922d62c088b484ef160c13b8636a4a30e0c05982b2a49f190c10982e70535493629491a6a1f7027404d90faa497202c3b38264a4933b5c77286251dd9491e01e872ca25b44b404048b58c2616b243ac8b5026621d2922c6b30d99490e29986cea483085c18c478b8f16388e3f384e89c2f388c70b81a31b7948fe18b879710821b0291ec097003e026c017923b84520ad291cc52509f148de2d19235900e1e4a6f3c37f1bcd48ce1808316a4630e0404b8099037148be3fe9006a45b387c0d18db4a35f46bc36e522b8d421b82914c57b0b45489e26084eaa443027404c9220a44b13ac911c3170fd31e5c3f45221899e154290fc01f005e088a90ec09701360ad290dc5c90d2548668a282b4a42320a440385a0a2ab126c8aa502b856a389600f802f0451379e04b809b2055376e6ed92111c4a06946f34ddb9bb639aa70cc7971c31485e01e807f204e208a90ad1a909d1484e34b86bd106e200c40f86710b45386642086be9bb738640d38ddaa42306840d18dbea41f0b5c1008248a41b410c905cfbd029948261689200a40f19ac33b8510a40b081c1048692a407024c15d9006a40307e412451ff80da07b43715123878a448a8fec49f0782170420951fb82263f728fcc095093a1ffa8fbc2631dd547d616481d31fe547ce257841ea3e320e479151ef9e5e1afa8f6c57b0b4d3ca6794840aa2a31254217915108213f8e3128fe2a3d700f405151e98a7a11b280cc28b0142406413751e78392044c0c251e585a60bf2860c04d2181478e312864aa3c3026c16c80eaa3bf18dc7b251dd85ba091a8edc10d022636c28ecc6e70dfd3f760358fdca3af0a2c8eac1f104dd474e03191d18b5608a28e7c0630071473635b869285eb0bd41bf91cb815a0aca8e4c4a30b7610328e3c0e901ae0924011808aa38b075408e815ea363129c8d84fe183863f840a951c387260c241b751c1816606f28dfc5790b4546f635a86190d9946ee1f884fea3731a342d651b7899e3e928dac2d9073946ce26784f8a3630f3420d51af8e8a06b28d6c61922dd46ae1808797062946a63f3882ea34f133c27d51a58c7e45928d1c7e11006168433b84e8a343133c27e519f8c3616b28cec4cf23370fe427e519987ee13fa8cbc829103a18b23bac8170ee946561fc85b2a32709f47b051918a2a15b28c2c519230a13aa8c7c5830c69463623f854aa31706542a651898b0e00e28c3c6450cbd46163f39183907e1b023fbc7f70fc613aa8c0c8370d8145fe2c38585007145f6267854aa0f30bc483c515f86f61b8280ac55322bd0e9680a83a4a2f714a42b65179826606b28bbc51922c545d613e8636a2e705c40db51718dba19a4360516f8b0616ba8b6c27d06dd45ae17b8662a2d314ac7bf516783f60a128b2c095012645828b1d00d0d8145862bd862ca2bf13042a0515d80da1f047f88fb71fe6004411e515b8042088a8acc3c5089a10623a8c5c510221d427fdcffb0905) (q (ReplayFast.packedGroup 6 0x3f7c3a581e7034e2424685487f80e201dc0398d3d021a01d46ba80df00ce20c489b831d20ae366a1ecc07100ee2fbc37080731a7a070c08680751aea108c03388bf1b3a123c43f890907b207b49448d6a9213034400e819f1cd90f6602680ff03ce1d2c3a787230fb604d425b83d901861ba245fc0ff00e201dc0398d3d038641446b5804b117e342c481c1a721e122fe07f807100ee01cc69e81c300ea35d45f78067090a23c46d18d87012a124c719487f8c1e038c070848f11e2198c41085b30b06196a410c01d0052433c11147c7808a03c477a46c78b5a143634684fc8a0f0fe468841f580e201dc6c780731a7a20846d28423005600740fa86c90d8e14bc1ac8da108024a3c94341f580e201dc1d480731a7a20846ae92a1092e141c28680ff0386043403a8d7517e22fb448487c707ae013421c8da10d7a20d40fa885d00ce21fc47f860f120622fc444831d04661bba43fc3db096e1f6c00d47c78f8e182444447c78d7a1f1c22548218a06146c43f8908875320841d4807700e238f478c8d8e9c7b0ea471e4da980ee01c46adcd5b084a35726d0c07700e236846ce84391b51368621684251b4138f672f8ed29a1310946844d85884a3612719c2bd252d38460398071084a34ea410c43b104134a619188269a47438403e4d15851e0292410c077075210bc780882102e238f2688c5810b59244e41e86c28753244c4108171075123c607080d12236441417e43a99c2210bc21683a9094201c469488f100e634440e880671a2a03fc25b87d123f21ffc691808f090a33da708c3a91cc201dc0388d21088e390c71980731c22074424b80fb00ce38fc94b4e398fb612da719c07500ee38cc15e82cb1c7219747224e3f80ee023c04a8dc3090a38fa730c9131cbf05c44104d2b81be009c693c37d033923a607b88e89a4b1e5c18d4913904201dc038891309ee34742178e3a92270ea44898559085e15c40388073250a34e2489c0771c7601c403b8d8f1cbe3a72476c6a90d8123a6089891290430ea42ac882111da34944748d270ada4a72693c42b11d301dc038855900e6369469e85030ada23a2692c42f088a01dc6928d2b0ab201cc0148efd1cc210ec24b8257057a3c5495f8d270ada3a9442e884c9c831afc6d3cf9b062d346637e807c90432084476c07711da10bc2228e4091db01dc03888ed1a4120861d485590052369c2b688211a32449c215929c9a3310bc03b8d191a55369e21180770dc213b46d3842f254b10ec66d529d80e601c46a092858a1623a2893c07700e601c46d28d3d0a0623a285fc1f110a53f661618fd890430a9c4104e2d84a6449a467c2e304ae3aaa1d4c3a90aea233a6d3c07700e22fd45f7842717d5363612892849b17070c0f44d799c3248ca276c02b003a1a8c3508400875313b485f8e2d01c2034403a807102e235c45f38d570dc2363416182c9057a35e46c58d83053e0ea417e4d8d884a01c46c68da701fe01cc69c929b8386125403392978ffe4282716d0bf1c5a13b2913c553244d42fe46784ed00ee4a5c0b885291b5a397e00e842301ee01dc03a8073004e10bc2238e5f1e123b8c0e190511d864134381874d217e079a94bc07702e24a2e2178e9c9c4f10bc7514e1ba1c24132467c8cf10fe13b421192bd1c3610bc0388e271e3310946c64e27919e05c427648cf919e386e43f890900ee01c470d8e2711ba14749528f179b4a10ec78a4e279e2e13b47138e1b00ee05c46d6489f8706227a78bc4ed1c4e38b603b807102e2363a713ce1b01c6037c03b8e2d1e2e4a9c27c4e1b90fe2424276807700e200a471384f707f234ac47f86031c5a3c6470d8da49c4f21fc484807700e200a446e851d2516389c695528b884601dc03a807102e2363c77184471e1241449458888a40f19bc18b4e2d90fe38b44844ef1906e38d63c792329c5b146c4744e279b4a349470dd2bf1a3334646934d2b80ee01d494e8ef09a4f11147664d25888a111c78c44ed89da01dc0388d21088e390c71d84451c821b24693890910ba10ec07d8ed300ea38cc0338d2b07f223a469288fe9a5701dc0388d21088e390c76980751c66108c8288d191c59349e276807700e234842238e43088a390407d8ed3185a01cc70880751c66108c068802b003a389c0e1852920a2100471686e10b2a01040f68253209a1bfc38187550e9a08740f38287033e02d46e181a3051a386c1b28e349a4b1aa435e8837106a200c3f592070a22169426484cb008207b48ec904c89db10bc2764d1b84ae222268cc2531111244e0d192b691e301c403a8d1905960af4695865d1a3507d60fa81f30de923b62158d2489db349c038807302ee3b4c2948423252e00ac00e8401084a10b429985151a2223c4204860f1226238447685090a1e13b437d86bc9a4f01c494d8d26a58f1efc7f88f571fe6003c0a752c58f261d9413352c38af618fc2d1483f8b0216ba3e3c7c7107d4b06164906aa57f16ac8ab45f18f1e0c6a2f6c5f10d0e17b2828c02b003a414295ec4f70a6d4aee0398071025205d295cc5ab25114ade047803d01461c343848fff1fbe1ffc03e823102994ad62a4848a9deb069c77a4e6d86f602d26eecddd1cda06946f44ddd834e06846ee52b380e601c40bb52b18e520532957c47f0c694ab615582fca5570c8c1648fe0a54301c403b92a0a553) (ReplayFast.packedGroup 6 0xeb403a807101c6340421184ed10e61b82071c3a903ca348c3f68711075a101c21184ed021a01c4033890b0a52122c0988d5f2522038c04a83c120a223c42048d511aaa012c0f68251057a404a098c423075a07943888407091613b40388131046202540488d4f1a221b82118c0ff253504c60f283a9021a1fb428a8495085a242c299852910b6101407f81c300ce030445f87330e9e20c40f38231046e006c0988880917f079407f84951c71216e07f81c300ce216c477814f1fbe4aac7ee874b057a07a4455c6f90d85038e2118495021a038c070807100ce357c9488095078241446a8804b03da006c3e187cf23fa104c2378d670b6e188432d486583ce38e43a74407880e108c1d684ed1a46446c07080d10dc20dec17e485d853e0bf2203c3ad090a108c3f6871103ca01d40388407011e3404682842d1a1e2174294905119fe094442c4407875a121438881e5075204a406f8071004e101c6aa8cfd092a4a44080886503a207246b18d450a9234ac0de819c90cb011403880751aa60af4033872d051e4ae46a84407875a121438883a9021a079406f807500e2019c01381c311563404682849501fe0af443284070a16079c686819f19f622ce2a4819c9157070c1d48889808a03c448148738dbe034400e837b24d921960e180fd1fb9215e11185b2875b0794388886500e20eb46c282bd1b5203f40e183a9021a019c212849510e60e846cc885703ce06846a6836b1af6024c94b4873857a03f40e1807100ce07a43a584071fbe024c04891371af635341b58d9890d309bc3b8920290af070c086807100ce101c04980911af60dac6a644078e961d1c7ef87ff080e053a1d6c7110fda348c0f283a91b523684364886900e21b7c1d6890910fe215c684486980e21c444348beb0dc121c61d5839c90d310940f2486580ea01c42128d7290af0a1c5f6482181c20344370860f05fa0e0c4108857026621a4204887090af236420488e0904322ac20488b28fdb0ea409492b28e2310bc0f2438b83a207d6285814e83cb07d41d4807703ca3a743f68e9b071601dc63688f0871701dc01f8de901de0e2c86d838b00ee37a407780731ca6043403a8e95007e108c7ff872300fa413409a825b1d1e136c753905108763a8a1c5c0771bd203bc0398e53021a01d474a80e101a237744108ea1039e0b24191913720d61cc412987a11d1e0e2c1cf82fd050e0a743888e9690430384068807707560dac74b903f0e2301d403b8e9503e20b0c077871104dd1fb61d4807700e60794729810d00ea3a540fa8ff7057a1bf43b48729226e3a843f688211bd237741b591d71d2d20861d481f503ca01dc3f6819f00ea3a547fb87050f0e0af412b80f901a2007484380b48fdb01dc0398e53021a04a403a8e951fee1bf439491371d421bfc3aa87210e1600fc09a84db00ea01dc74a825701f2108c068802b003a10ec2238e271d4e41442008e8f0b2a07b4051821d1bd20a1c14480b51d2e0dac288c37d036d07961d481f500ee01d403980f71042079428880c90386396472e8ff71c721c1a288c1f5075203dc01f842300ee01d4039843b088e079c3a58fff0e4601f446787ed1fee396477785111de51fb603b80731df63bfc72e8511a0a2043426d813483cb348c28883a90252038406881e50756215a0f2c423075207d4410843b088e1fb4288888910e604340f2839f10c921ce03b8073188e1b820f2c0f7007e01dc0e1901f03ca40b4191874b04a63c4478987231d9604d426d905090cb04a407080d110af470417e451190421fb41d4812900e601c40bb851510ae07d41d480f7007e019c223886d0a5214cc288886510d221cc0e38497097e1aa40f386bd0e961d1c41a8fff1fbe1ffc3f5807d0a2620c4118888980ee01d464e86e090430ea40d387ed00ee208460786e090431fb40fa882100ee121495286e09043108c24384ed0dc11fb60fa83a900ee034403a8073003a1b7c41085711112067c0d0843b0fda377473e8e89016a121415282ad1d163a1c4788e831ce602542498e4f119e0b0c426488983ea0ea441085750ae2156428880f7007e01dc03987ed111201f4381874d03ce070c0e08e4e91130e041c180e101a222fa3f6cd2b1a224ad2288c5150a5214cc432886910e612fc35485110fda460a410cd2317e20ea40948077104206d46ee886c90431b7c0fa88211112233c88d890897e307d403b80751a222fc46fe8d751a36382a6bac07500ee37f436f80e101a2446c44482fd04a60a9c6f94d23a5760ea25f8c3a9034e34445f881f5007e070c07b80e101a243bc4368d23050e0e0445fc2fd117e233a5f8c3a900ee01cc5f88dd09a23034400e81b11cd92fc60d3837d10d92fb6865914c9213038406892ac919f233c03b8eab04a63aea45fc01d216d21fe07080d122360bf20fac07100ee01cc69e83a903ea35740e1810d029e3f7c3a580ff03ce067c0d38d0b00e201dc0398d3d038604340a787310f0e034400e80b5050e22fc43f8d7c917f01c403b80731a7a070c086814f0e563fb403a8d750586475243fc0d1003a02d4143807500ee01c46ba887f054235ac6c38251057a03f417543d9834e0f6243fc0d1003a0a8c05a43d981e2028a0fac1f50aea0ea403880771b1e07d4294807100ee357407f80731a7a070c5f786e107b2197c333911b10fe)))) (q (q (ReplayFast.packedGroup 6 0x1b4c34d87dd1d363dec3f185771fc141ce2fa925715b9415e0948316957b0c0418c48af81660e0c8e081b90252060418b867b0a81019e4578abd04d6407c82b8066874f0e9c36050638a322e4282bc46b0d3a3914812c57117711f7e31f916088eb1a747228bcc80cf019c4578baf1712409480f80b3070611ac2608bc11ff611d4954856d0cbe0f5c28a845909d210043ef80610fe606ec828c181202940fe3028a22a05b3e145e850258956120c1e392a8957b2af480fc38324553e6e369857d0d4e20ac7cd501d8fce202280cc519172522d61f988b4a0270d34806c1d5023a06727fbc6c11ca720dc3c787e11ca51fa63f484ea9fc319e418c84ef041a0f5c2d94fc7a1c61b0a7cdc8370d7d3dd640f87dd106e3dec90386be9de318442c08ef09ee346a42774f118d92355a778c6b30bd13bbe3c68314915f019c4574ebb9d762df2765c5f1106d22be2b8837b1f0a09ac23588af1d9648ac34e8e451dde2dda765c37b1f0a3b2a457c37b1f0a09ac91588af1e222b7a75dcba917862e5c75d89a09d973b2c5bc4eef97562e6c2608ef09d972ebc2608eca957b09ac2358abd15be09ac7774ebb89823aea7a2c63f0af63ce630290989e2b12fc75d4f138c7e2cca788ce4515a13c0601282289dff173c8474efd8956198a033cefb00cd33f667e817c9df7065479c854c8b8710242e14ef58c3216ba778cbcd1d76269a777c69b1c8a2b6a769c3df1ed1019e0338ed29d9726ac0998eca9d7704cc75d4ed38a9a1a0c8af4ecb97422f4475dc6a923093aae031848e9d4f0fd42474ea38f2e0c5a750cef11e4d369e18081331b4e3c9a72ec3fd1cb308842d94e438c360fcc23240678ae2019a482c0d1015a3972457c6970d362afa34ac3fd091d019e135846b06f61b8434a86a100ce2ddc7228b7880cf09e41b5819b06f6241423b847b013a0a1c247806711fe396401c486d80d63f82033c6a103020074033807100ea22bc43688dd1cfa04cc7214e9b8da6465a74bc17908b605d2431c02b10c53a3e27887e906352af655c8abd1d171a647224e89811605d2741c2db0cc139f608b81449cdb0d740bc4e618cc6397e30b908e9cbb00e42478e5980c60be415b4e43986630a46108bd7092e03d40e982c9248d241623b809f054a02b404e81810dc21a8446e88ff84ea066407548dd91fe2414457886d11ba18fc3698e429c8b1b4c31f8e449ca713ac727c67b062d39162bd91969c871a6c09991ae9c7f40343614e3d85b6198a71cc6ab152d38ce1ae8cca9c231b4c56f4e0b81f649da6fec2bf203137ce07890ee9bd3071c80e476b83961daa09bc04d026d240e07d8902910303dc4404ddd81f641d26e8c10105dd36a603691f49b4b03dc0f34da381f645426d0c1d1229d366e251913c9b330b2481245e1895e1782379c0fb0de5348e3478d228a271aa42894909812e242268ac0471a2936360e6926a9b0f18fc92a4d8581ea028a6bec045229135ee07a91189aeb0b14137484981fe2122422c0fd1089210e1638842907701bc41d4833807a20ca688c2031a2123c603188f0919f124c467456783b2159a6b9c1d9116508de082823687b301141ec4d638c7e47b26afc1df20ad1c6e081871a906301ac4184d55820e1d5a411c0ef10450eb62e683ac9a6f0144930454783b2151a483cd55011e024c45089011a6e241a6aac8a1042e24026a9c5c10dc935460ca854e9a9f06546a6c54d0d220dd26a1c4b105b603aa6a0c4ad22b134fe10b829891df06544774d3b83f2091a69bc2990eea459269ac21510f134ce2fd82130c8646fa698c2d1049934b64018762826f139409b4d2b8066008411447bd8f7a000c0098f289a470dc41bb837b1ee9346e12682df20c53446195824a9a1f07e41254d0da2a608fa684c68f0bdd341607c86e49a033ef403f4cfda1ea05fa67dc289214d1b968a986e499f307c49324bf180be0512289c519097e144a5f6c6b70b0217a249ac375053a3d9a484c07102063d12481c445096523c614e85ab044f07ec11348ef899e1532396c0f509321cb2470c693079623662c68038919f0eec23648bf873a0de41ba489f8ba249d2442c2011ee122060e4887f9f8e3f3a439c04f087216741f24567895215242b3485b8b1e11f431a48219042216c49a82151281216e108821312ad208648e892b042e247a3f6c09d00e60d1c19f8fa30d260f5401c47119646146459b440783b60e72202c27d055d0eb634386810d1a3e8c1d4c2d1049108de15081e580ba02d2071c5c124f100ae0f280e3005610bc039807108563502015c02b01c60794211823708520eb4370423780e2038c0398bd90dc200ae07181e500560f5c2148e10805700ac039807101c607942178d2f1a7601c4071807300ea34cc69181e5075212546a180ff257234c402581ed080a34dc15e8407046e33e2203c3a9034e0a3c44f886c880b1b7c039807111e221fc67c8383034e21b21d6c07309da311211bc23700e601c40338d111a5a12140878d3f1a5e0f040e08fc8846f01cc0388093012234d41b28d2c8057038c3888d2303ca08dc1d48d43084613b40398071005600742948d2f0802414469883ad1a6e446c41043ad80e201cc03a8d3303da125415e8251075a03fc85043ad9f9a221411e4237885e3842118c553098213a2098c1ed1b19038e20390730e22) (ReplayFast.packedGroup 6 0x19043ee8fe11ef620e4135923323862c3c1368aeaa04b11ac09986d30aae1a6c53d86410fba211c7bd87f324663bec5868bab20a223fa799c557033e007436e92231e66155c0cf801d030640942ab869b08d6481e8778645230a3d3634d86d30c7e1f7440291271b0e085c52c8f4d1515464610b91269e671b742ab81830266067c00e8e4524464642722c6d30d3649e245bc641149d060e2ab819f0dba060c00e88b71c8a1b4c34d846b24a9391636e81830aae067c00e8adb07aa120c25591ab15c122de3208a33146e0c1e1ea8619090612ac32f41838aae067c36e846b03060e7c1bc801d04320c1c2bd86d30d363914930826b0d36211c3f98acf152e130480a86ab1e66060417f8374860f1b742ab819f003a0864369869b1eca1f7441c8adb07aa120c255865f235217d430d8add156209b628e92568433190451c41838da6155c0cf869b0dba11ac935863f003a43bc3ee8645100a49740c191f51561060e51c85570d363914136863f0da6211c3f987dd100a024c2bd8acf116e2b7426090150d4e17dc9038f330306449c912830704320f743765103833a440a935c557033e1b7400e8adb24470f5442b8482a207440c1b952158a163722278d22309e10d5e18491c307261ad41ab8885069546f610a89be901b203441a518986021abc37a4a338c7e19045194a958d4e2a5236ec5710db9454e2da85af07fa46227ccc3851f3140f610a89b48dbb1b745be5031a46a0c6a36ec5710db9243e818866690c740f433346dd90c6243c8a986dd1341454e1be81950a9a1a343488f670b6612140dc46dd8ae21b7259cc3090d6e0d3a36ec90f0d42496459c8ad710c611ac36e47e9897e1d163f492328dbb04cc2ab869b178229ec36986410dba1e5c9198b0706121d12816c35923793a6e28c851d1691243e2b8890e9a9f1a6c90a490f9d36243c6a789ab06fa40b26a7ce9b121e11dc431846b22a626841be81951a9e3e142a6826b0d221f7c1b8881b05b23dec14280291eee47841cd8ae1160a475c53c523b8d6a48ea8a9c9a706fa3e145e64e9b921e3a6c6a689aaa1c7085c79dd0e31e4d3a6e74d890f10c615c423b809d08d63cec4d0837d032a353c2a6826b0d221f7c1b8881b05b23dec14280291eee06dc075812907360c6c18b8217060228fa839c6c1106e200c3c78d6309ce0c6a79dc9a7032a353c2a6869120c60df41b882d9050a00a47bb80eb073606dc0948ea116053a6e4878d4d12b5243e4878a478ae22f02487c6d310c641cc09985570d3649ac4878a470c7e1f747bd8efb14a704cc9198a44948f243c36981330aae1a6c54186410fba3dec9198b0c921f1b4c09985570d3611ac487863f1c8a43bc3ee826b0c8a3dec40291c31d363bec5298f4d1362291c3038d869d371b4c34d85570c7e1f743f18f7b21de191418481330e8a2a2c7a6831b062e085433d89b307be13ba487c6d30266155c34d8477013a3a6c8a986410fba3dec79d837911fe0e4c7c28199121e3de41d84f3b93ca084418d4e9b861211ac54187458da61a6c2ab86410dba1d143ee8f7b02660c6c18b86791d3609ac146828922f23cec0c0838506ed49ae43190730da604cc2ab869b24d649e631f87dd1ef620e43f1831b062e19ec33784ef0b3a1afa935c86320e64646099855723224996099855720c63fda839cadf1c2241ca930c69b1c8a09ac8e18aa6a4bb180c6c3507388d62b6c839863f0aae1a6c92ad0ef0fba19144029255230a47d434d91271b0e497410989c4a4bb28dc7a68a2aa4ab28e456e8d3313a141ce31f85570d3643bc3ee8645100a41cc32f85f50c2e361c55850738d36155c31f87dd1072191456b856d0cbe145483952478c2a48ee1ac86cca40f1abc34c85f7201d46468c88ff6a3fb146457c514f8d4e453a8fac6170cbd47b628a8f80a3af085c8eac3010629472e2728d629a9f0df46a74d259a4a1b728d7c51914d546ae30c865ea353183c8b085ed0cca2fb47d55153949e2a0489ec3791f093bee10b831a87ab00dc01283d490af03a406b88569a9b0df40ca8f2d0a9924168d586dc91ff0de4184839306e1215e17e8efc87ab0f541e3885691cb04cc7fb4863a27a0dec4318d4d032a15c45be85570ae22682431c863013a0dec8a9847b04f2241423b8f2d0a9a239447f4863a27a155c04e837b22a611ec13c890508ee3bec4d0856d1e5a153447f853110c51c463888b2a9fef19b47fb51978a322b0a8c2c5f50cbd460e29b8ee6a2cb1a9c2ff8d789fc31a6c0998e9b0cee3f828b0c5810c1e16ba8a9c4d7033615328a8c215237d453e2fb86be8ce71e543cb87e70dba19cc2774e4f9c9e13ba8a4c69d22c544f61bd80671a9e0072881c19d220500762b8801ca1eb18fc40f4ebb86120e6c1b7401d86f63e1400e8ebb15ad007600e90e18d42457a46ec605224d0076033837b1a9a15c40c090e1003a027c46e401d803a00a491d50e1813a019c23b837b1a9a06640cd847b20f243d415781fd21c20dba893c6d30af618fc88ccf4f0b45438e18090e2a1c341e487082e10cc543d683c803901620aca877c6d30af618fc92e50e1a0f2472c0754a158c1217f450a50db9d961b02865c6ab15f542de073839ca14f0f1c84c50a186fe3e1284cc52f09f12e4e28d8b9291a71a8c8af402b8056234a843c52d1f4941d61fd848e9fc3)) (q (ReplayFast.packedGroup 6 0x11dc5bd8568a59f475491a9228a59b1b543698a7091a3085c46892289a5b34b413452cb846a1712964c3f1250941be03b906ea57f0f4421051278d32449a95ec5ad00c6088a417c6d3105d1b4629a86d0a577084450552ada55a15428dac375236a0dc295cc0d70ad14ade3698bd0a39b07bc37491778eda09ba8b8c5810b61458e35491769c471a842c091cc968745c43cb83150cea19bc8b149f79c462d0c30489f695e71aac3538af29efb161c1114695815e1a521d1c2e707453a6e69b817496f703647be4b59a5420dba59fcb3f1d362d6259fcb6b16f6146c59f52b5813200bc80f4b5996b2145c5ca401d803a121a959c6ab0d4e2c3a956c4a90ad138fe34b8e3ea5570dc41b9809b25414a9e04c809b06e54a86187831100714a7604c809703754a6e1648e2c8f231a743c85171908245c2948c2cf05094a3e35486ab15ed4a2609a8fb903cd4a1e29786d186b61b427f4c06b1fd14a160a0852d09fd415e25e867b20ad49e61088314a4d717bc2f59261895e10627bec0e503be3df292bc6a11f15415e82b84fc83ff07fc111525583021502903c129036d47be10891d4a2f71aac8a444758daa11d2877c6a92291429e79888370cf23e4284cc66f11a13b2e02c80b4974f3b2c3614905803a45ec4824b379512190c5e5490587b62f0242bc64312090f6e00e83db10ae149c2b6485787b6007459b8856898f131c29f48578d46215c24183d3214d215e92c915f10ad2cde59b8ad690c7218c32f4b37803a0f6c3518b37174e2ee41eb915f0a5e469c094902523013e3e35a852f1f1d2e9e2679098966f133c1fc909887b700748bd8b3715aa00743518f8b07b5241610b890487b7007459b83db23de234c5d38f1b0d3a11ac8778645240e1344241923f81d2035c17e8662a40f11ac5d3869d21de191431f86d30fba201490383d71ac6488e10b82151379481e27e848f0cc647c602c8105016947be00e88d323dd2e9e5d38555133d47be00e8f1b166e0f6c9118bb6a3231a8c7c5501f86ea0dc416c8284966f2cdc80f4acd92aa15545664b37803a3c6c59b514f860248fa7f0c69722c52cde00e8b370d463e2c7f051018d522e3a7f0c01d22f62682799c6a70d522e7a59bc01d22f6007459b83db0d46457c799846b0d2e43bc3228a7b230a4642799c55517512cde1ed801d0d46457c59b4f238d1e0dba59bc01d22f6488c5dc43db803a1a8c92c83da94f318144994a559e5e1af21edc3db0ef715c45e143db87b6007452a88d307f2133c27e8571025213e428a890714f220dc3bd86c094f31e3c18d8a7b0422284a52ac57115ad241e2c0860f0b5923be04f848e8ef71a9c5de43db803a0f6c3bd88ef13591dee00e8f3307b6241c52a8f2322f629e43bd8b36913b3d2c2f6477b842e22743d3877b204228423bdc217035206ac18d87930ef6493c5084f23a2f62eda52ac01d1e660f6c4838a5522f629e410b863f0d3a133c36987dd1ef620147f04a5587b62f32483d17b15a90f6e791801d099e3ccc80f90870db611ac88089070ada3ccc791901f003a133c23586db210e241c27c83d7234e04a48c0821707b6295428d8a66920f145429483db920e0f6c10b889d106e1b0c3018b5a913b133c8a743db8af6133c44e8a550c061b0c41b88030f1e20642d185a10fbe189c107821b07ae0f6c16384fd04de04a43b6831706061ba2880d101003947b628d8b90a35314a45dc5187842228328c0d0311ac5453e401878f1fc3358c7f0831aa0a3146c5614f239e66007480f84cf210e3c8a45bc63f116d3c8e34b84cf0da641443ee8f7b107220148808f230a2a13e41eb92251ac6180c10b857314a93c8e79186c3042e180c52c5101a2f62ee2828c63f0c822a0a812c21714f5407e00e917b15ad3f861eb812909f93d3e91b831a9e9b0c241cc836e9e67234c00e49058d3a2412745c69f06121ad43494e458d42496237cc6f90d7d388e2fe8b46803b15c400e8b7c96270c241bb49b18c7e47bc91249958c86207a404c3df1b0e388c40446dd842e08544d843079e9e48920c1c2470be500762b88bc1003a060c36e8b13060e15c434f8f8b08d6269c4ad869b11ba26542fa918721dd2c4e00e8a478d3e457a4cac9a72322251a3d4c8050f51019e0318400803b15c436e80670d42007492c9222905f1904417401d80ce060c36e801d0aa6407c4ca44758982353a00ed01f00390616180882b230104be3028a0a80cf019c0c186dd08d62b5c5d488dd0da61a6c09789ad179a2a2c23a837d0c7e085c13587dd108e3dec3f991d5202a2c4c0c09100825f130446e86d30d362ee431f90ef1d1639143ee8847058e04bc41c87f30a7e405425281cd030a1cf43fe914f0c9922be337831480cf1b4c34d86dd08d62b5c46e801d00ce2f345d8863f0fba211c7bd87f3115d23762a98ba880cf0dec34d801d00ce02cc15a820d1772237450947e39ef647c21abc519172d060e0c18a4684db187436841838306155c0cf86dd003a3ccc2b8826d06ae0f5424184ab23562f0a1abc1330da6155c34d846b1fc219043ee88470fc6205c1ab864521de189c5e686770afa13ac8f68bc686af1a6c36986410fba3dec32f85f51e9a2f3450d835704222af45864fe18d3611ac9038a8284db15c47b2846b204a0f5424184ab2352197c2fa861b02661b4c2ab869b14f6) (q (ReplayFast.packedGroup 6 0x3e8c125539982020bac25a87db0f114e5e01f810f034203dc0c3934900fd34466888421257e00dc19b824aa63f0744281931ea72b128493e5393892a141493e5391879a3d948ef858908414e3e24d83c108154e3608781c1030d4e2e0e38da4a71304746b953878392053a862c1d121894e161dc8427270713941f1514b87b2452c41853818b0618da9bfc0f7106200fc680537d8b1245d29bdc1950d220dc28b9c19506fa45ca9bcc37d06e13f5625181ed1fa94dde32e8464a6eb04cc919537387ee467a9b8cd710b82363a8ecd1d901014dbe285882ca6db4b4c106826b055d4dae17b8666a2db0dec8b6450d8a1a16ca9b4d17504fa3c8a9b3cfff00fd4d9692c8d5ea6c70b6c9029280a6c317947a74dd1858237429afc0b30919138631f84e0a5a718fc96952258c7e4892484c1df121110161bd84049a2b03cc68a4d7d81e235f2921c6b506b2490a7aac2cd1ea923a603588e88ddf01ac3774f0d89263c3270dc0f71c354b1e03592c69fab17047ea80e29e53070c98f4ddd8876010c03f482d9bba10bc7ab882d002e0014794535d80aa3e324cac69913294d6e29484faa6b3025c04e848ca6af026404e8550a6ab46c4243535386661a4a9a8c159069d4d3e344868b024d4d362c283ef0b594d2e5d18b690a2e2e2a6fec0f31bf94d2639b86fea68f178c34953458d6e17ba983c6b71e4a4c1a9a1c5bf13d54d0601c819325554cfe32a93290cc52c5e32a86368ef31de428c851d162d4cee7e1933aa67b0fe4247533b8ad615c299cc3ef09a213f299bc3f9120d4cd63288636a667026404d8374a66349c433247a3813a1e8a997c1df06e14cb630485fd143d4cae2b4854ea64b03a49925329859e0b5431b51cb8b0616bc8e5932780c616b24f3c5ff13cd3f0e0728fc2a64b035c17e4d858092361295ec68f03fa4af28adc03322b51e8e1e380388c97192c3d287a2a647053c990c00f0ffd4c7e086814ea63b0c440af526383b6498a98dc5150ae94c667a48486a62f0d2c0b58352a62b0b741245313835e05fa988c2e10cb54c3e256841a831f063c0db51fb8a1647ea986c10525b94c2e23d8486a5174a2c6ab53098d6e4c1e8778692a60b2ac479d8aeaa60700fc03f530196ca17fc4f74d4d9a9a35a49498ea8a5ff084497ec2e705254bee1738264a5f3084413252f782421a4a97ac9fd0462282a979d0ef06954b769388662a397160c31d90330b5d43be18590eea31707740be50ff86ba3e6e0ac81769df31a5c7cd4d4d9df23532877c30d00713d3e16f82489df309741288d709b07365477c82571dd527162fe89c49aa302cc2454d4d9db24a4c6c147bd80de1ef2694c11902361a4a5ddc9131db2096c6c14b3786b20d2a3b5c1f10ed52a2650882351775246679986be922709641318d70872b0e5487f482f803a14542ba8b528ff3085c7a747f3a1de122a3bccb150a362c822d3c3df060d0a5610b85a70ef20a52316c26b0c591f8e0ca85508c5b11ac316462781aa034c1ce401da3220072270c57b0c4d11d66b48e551d523adc75f8d291d1900768e58919003a353459b8d51151100763f1801d1a9a29cc31f86d30982154c34c87f2803b1f8c31f869909c2154c260882f08ea1fe400e44e192321f8c6a6863f0d322b3c10b8b43220213823f1cd4d14ca24642bd863f2316027c5608217122617d433382e305361f8c3bc52d785a60e72544c69915be4b745444919a396246281ec21720794ad680d84b69eef111c5ef49199f0e24645e84d4d96a60df40ca8d4d0052407a48ccb53151624645d18b8b097e2b8410b8d4d1762154c8c58f7716d20f7c96b4f7781562d4c48c8d4d1f160df495a8f77032215c42ba856b09523d1c22c8486a317122c1ed90ef89523fea7bbcb5306fa3d9c2988c889a9b0df40ca8d4d06e20dd47bb855d0abe47826a8cbaf0aa62e225e0c37d256a2d4c0ca901f1eee00a407584770aba35425bdcd332316493a5a9d1911782495c5a98b770aa62dec5d24b539782495c97990ef1f0e2edc5c8851b25922d4a979d0ef1782495c7c392f1976e4bbe8318b76a1df2f0492b8bb50da629d43208f87176e2b448778b90a5cb3de41da509989320b1c0664f2fa132168a5e0d191178123662c588d89df70fc42434bc19df62f026b1c63f0da61a6410b87dd1ef620146b14efb95ae4b94797863f0da61a645be8a7b11ba1f747bd88051df53cbe9728ad706fa0654797835786ae2df2797ca7b172e085c3548f2ea5db181450952eb87d613f2974c7db0e9d4b8e34c92dca40f03fc2b249139226168a5bdd2e316f53cbe90390da8b4f20147bd831b062a04a433c85a709f9211e31f8f2e8fe7211c23a87f300392cde31f8b36803b0f5c00e84870ab211ac29f52e7873a0b8416e85eca5cb3e1c5e152e38d063e2a543c6430c7e2a1a8e5c6851f153bee34c8643042e3bec8e58b42a5c3406c25952df820212d296ec2171685244e4038912a30318144ea4869857621a2839c10105823eca0c2c6ab0309138e24f846c89c341cc27084e32301358e6b184e5063548a6321863f14c13cbe35e8f2f24514b6e35986150d994b663588b96a5af13a480e8d6291bb23745be52d5815e06f28dec217237a28e2923c6b3248d169e1eb85a6a5a715ec31452d1842a4b3a183c6d3060d462e3bf880a96f706541be85512316) (ReplayFast.packedGroup 6 0x34ac34f835d063a05644188c3b17b2501c0b981331e523124a2fc51915a9516e3508d2b28be0104a2d545f81f6432403f545d804e00b434286831e8e07740ec8126a8b700fc60e5459a41e482415a5457894a2132a2ac69f06ba333a90cc037004a4862276c4ed087210dc21d8cf117f205cc66744ed884613b469b945527fe337c2238beaa7ff01749ff5455a83210b42238bee89db197c21186850dbe0be4a2a945309160ad431984ed095641ec9978904a8ab337c223844317d633740b98cc4a8a71a84351806309160f1c20054519fba4b1ca27c01708153656a278ec71dd6094c6ca544fa89e096c12a8d68a89f3aa41308d70a6df125c9b754479ec2075c1b74d839776360a42ed2bd04491fde3478631117d14fe26087f70a7d19864e186dd13c9194e99486550cc1149e32f86530a4e1b2c34485750ac215a40ec93a88a4f14cc2938f6b0ac1149e32f8653121e199c015852710ba07640758105288e159c245544790ba0764293865f0ca6511c2b5485d8cbe512423f85330ca6243c333885d1f09149e00f80311cb2149c200544d820e512e02b808aa89314cc2b054478cce00ac2af8f47020a11fc245485d8aa215a4344868d01a61b3431d835b10b908ae20080370455511629986caa88712fc28c84eaa883027404d809906ee1a442a853f582664fd2a1fc5250ae950f61fc9358a657037406c809d01324caaa1dc2c50ddd50e604b802d003e02640dc8144a86f1a2c34785e8a45b48b470941a59bbe398c0d28e1e8a4f037406c92210a4e158aa1ac1a51bc134263458d08a86736d42ce8dc0a863027404d863aa85f068c0f352c589ee100283fcff1081920ee41d907f1b190c669628318a85b0fcc30d848f0b6a3fd4333542ba362122aa14c3f90a194b4631f92d09d4748944d8880b0cde3a8a52aca5524494976301925ca84f0dec15082d306ea075c07554258db64fb630293eca84700e40cd92aaa84311dc2ae854a9cb3026c04e90e487ff0ffc72c541f8b0e087c8ca541d860604ac18b54118d42504265cc6a10d4632e482f8cbaa83350645fc502785421bda794c97d18923ca46374823a04e208aa0dc42f190918d623c8634a83310bc6745417885e3392a0acc47188a03ec89f4f919f2219e42d241f383da07cc18a423f83da094c11f54138d3e1a8c59f540d892a12d25c1cb83042a27ea8c3c9a7042a24ca86bc6ab1c324752812c0fb00fd2e8e4e58ad1042628c24bec97d0a2a15d45614ac980c6435c2004a67a04a461c53a497da81a04cc5338ac90a3a25f48448b6a94cf04a428a8ba32826299a397c72f13fd504e35091c10aea40945c84a678a2a15d4350869f17222e5479786432382299aa08c2a90449503e33c8314a81b1a8c5b8540b8d42015411481fb044a1b7c69b8f3f0565502636f84571aaa34dc15954078d421a8c5bb89f3042a2ada9f8c64327e1501615e823ca8071c2c1ec5081838e22225b7d08101052d1607d8ddc95931a7c5644b178d022c5a557c69f0d462d14557813313050c1e31f830695932b2434f86a316de04cc4c8540180ae40a29ffc6a10d4640a294ec4b10bd1238e350899a90eb04a436f869f0d464a7443a88e2974714545d1857513fd2e8e34f8ba327fb145435086050aea2e429c2c04d27094fee34180dd26ae158a5b5c6a3131e2b0c0998b6aa7f314142818ce6a7ef1adc1a952cb8d5e4b2a97cd0a71a621982805d00b25f14fd62ab87908a8b0f4c2a28482a7e734a401c53f1842e3cba19dc6930be63e8c19d53ef84f23d8219dc2dd0676091a9f6c2151e5d4fae1fc84f8a7d312c42549140a65f07649974d3d80d201ac0378d3c9da3125424c8ed0a7c301a407c82bb019921561d082bf10a9455e0fc915685d34f0c12e82e8a51304340e19288a4bb497428e8a54a66b018427c4f6384fa0dcc1b7868f024635cc31d4e698b124cd26ecd3e11cd23762079c28f01e63d8a9f3c117023615329f2c65122814f8e36f81b6a7c3069c6ec53df834e06846ea53dd859209029edc5bf22b9354e2518d52a7b303bc04053d7838a03fc38f4e218d36155c40f4e159c2a31440d38c009c2b06940d08c029bcb36dc70a81a31c4137666f281a11bb139a60d28e68937b28644e7821713792b66108821315b14f569ea8a93042229029eac2150426289a0ffc05503fd4f0e02093c2a7a7098c04253d1808201fa9e7c24d04920cdc7d153cd8226053a9e5c38103714f26888874ea78f08042e9824885d341241744fc5857e3f129e2c5cd0d2539360e28e4ca787097403e53c18782126c20653bf807a01fa572c6ab0d522b929dec78710894eee29485749baf024c0488dd6a7731edc38953b780aa16b411453b581fe079a9d9cd2b02bd26764b18929046a26729d8c20105ae091a9d7c4a7079a10828aed15d081a004c00c8852a75b10ac259464f894a193a9d5c06b00da0ca2868c329274201ac86853a988fe15428d4d1a91709429e16f824c9e5f429c3358f2ea14f429c35f53a78266155c7fb46fb8df623b29d2c83511d9061634e8184a747124c25a422b80c608aa909c699242619ac3349118a7430c9419481cf029d4e7e77e86530c694db62bd8807103a4db42d1504b86fe412a9cec0630f453c2629e8e7a9a4317042de8f089a0b0af46824d0b9aba3484685914b1a79416e034905aa737))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc695818f0172045408b815706ba05c418e8151191230ec6298c611f9e1ccc3ed80f7208105460c780fb0d461a840a88021006a1004211818f21924f420a8c18f05ee1a7c0ab835d063a02e408b811501f605ec0a88c5d188a3f3c7ab8703088a4f420a8c2f70d3e055c1ae831d017205c408a818f02161a840bd843f27a21bf438387290fb615d45cc815103063134130859d1419060e32e8c4f0932240a0bdc2f70d3e055c1ae831d017205c408b8115031e317c7ea8c491fd64f420abc18f01f6063c3508d2b18fa055c013802d20f2124401a80210d461cc42008c9b1989055e07380b9022a310408b8c590d4234ac63e818f00f200cc34182f102ae077c666854d18ce03dc0be8183198a37740bd86fd03da1ca464b8fcf063a40420c1c0f7006a008435086a3080211349b78cc682f7063c05c81150d4234ac63e811718b2319c07b8c4101220104034810b006a377437e87030e521b8c0bd838b0776068c6638cc9181610847b282a11cd105ee0e4874d03cd055e620867f0d0a0d346618247192e094c0f68d98817305ec342868302ae049c34f81d901721a8c2b881830a6d33669b090828307063c211945a82f702e40c786a11a5600cc178817b02b205ac08e824718ce316463e8c27192e06840e08e1a82f71a84695818f004e00b483c80fb092200d40108183183a00fc0bd84910d421a8c2008c83193710ec8898ddc83071a14341812702161a840c782f1004e00b483c80fb092200d401080330d4601043988401030613b488a418389221a8434f865d0c3e40940c186fd27a241346ee842f1936176466d41838d3e1a8430f85b709221ca43e48cd919c2060c2538486830716dc340867f03060c740a680c70c9933862db8ce1194644fc2ec8cea99b33f343948253226e49ec7ec8cd906d632d2812c5b7189e3114a0a8ddd0bb21bf461e8fcd04a649ea398c18f008212440bdc423222902e6398818f00f21a84695810b05ee32240208e33063a05640bd8c49017205347ab8703204a3f560c7803500421a843518423080210ec66e40b9863a031c05c81cf1c5a33541978c9e9c671a7c7194731831e0bdc28a85750e613ca601f8b6b81f6445a398c0790e612b1e63e8c2714032e644be47318a2a1a84695869f158e2e6487f8c7c831f1a846958021004e00b401982f905e20bdc398808b0846063c32e8d550c2e117c89c8249140241e42488f29133a058408e908927c631f46658c2717322daa794c6a11a56042c34f835d02da059c18e9089173a33946248cf3193e31bc2e082cb01fe070c48a86ee973b2b1c5cc8c3b0a0a32125cccb990d3e517ca034b998d421a7ca038519176e08545084ac78d4225f4561872f183928063508d2b0cfe1a1434f868302ae26741ae816d28ce0d4a4cec6a118fa33146688ccb1882331c64b83b90a0a17047ea8ac7042a2e620c7c2f900421cc404582f70d4234ac013802d0d0219fc34f86a305e2197c4ce865701d6055c794818f0bde2e74228845506ba31f46628ccb192e167412a89f514321464500418f8042022c32f81571e5200cc33f86850dbe179480894690aea51ac1a6816d28ba063ca32946f189230c4677850b16d551be9fe946d8a0a1404625546b80664044013802d21fa0cbc66593fd1882331c2858ccca7fb1a7c4ff93fd172951a60ab867f0d0a1a0c0b9816f069a519e0eb81269e5306fc2db842302165154626831d029a1ccc3e18b9d0bca33a424a8411081a14141dc8cf108b6337a5cec67f0d0a1a0c9fb834f03ae05b4093499d85ee0bc417c87310cbe009c01680330cfe1a14124899d28aa05641a9834f189a43f40b6817319ea30d46788a038a0625f24cec2f10066092432f86a11a5600d4501899d18ee16fc5078c84933b280c178803304920bdc398867f0d0a3ca4a30899d02b205cc1a7499d85ee0bc4019824914060be43988f2928c2197c013802d0cfe1a142ba899d06a60d3c87e816d28ca16fc61e8c9f18422e744be5465988e339461693f912f9518634f835d198e16fc64b4f298cbe00d45074a038cbe00d45018a0f895e1082501c7310d4234ac5078a0302e631f2501c6a11a56283c64282f100660924398869f0aea32245d9899d187614145014a0f85f21cc47948575141d3ca6010808b0d42116c0b9816902de51746628ccd1882331c2ce850b1731283e178803304920be4398899d1e52283c64e499d82c205640b3811d238231646338c97184e06844ce4f299e521a7c5018b9d187a283e12a8a0e973b197c013802d0a1614146778c9f1e8e43f40ec81ed04aa33546cc8c5e94072e743028a029e531a845d94b4b8a322d2a398c2f70042518c0ac8bd9063a1a846958bdf021600d434f86a317ba3ca421184ed0802187c32e81c3029a2fac2db8bfb0e6210947db8bef0bb22f8416581ed04853ca65ee82f728c60c740858f29022a045c5ec8bdb0392053439987db28c1518e34f835d17cd518607f84ba9e532f7407f86a11a562f7c17b82f905e23ca4a2e865d17f61264a3087d3096951865fd8bd7006a009c01686810d0a1a0c1438fed0e1635f45ea82a10c6e2f8c16381ef04e218945f984a91e9203ac2a48157024d3ca65eb8bdd01fe15c45fb88490faa1f5c7ef874d038e042c01081e703423ca462c8be7023a022c6208179071611546634f298d42) (ReplayFast.packedGroup 6 0x12549ed471b812e01c40288d3702e600e41f48460847f2fe46598c4d19d205b404982c3038603fc24a8271186908b633f86810bde1a141a7945528c231f412a89da83070aa415081510cba060c11f8755045a2f7a11fc65d05520a840a8867f0d0a0bdc1a794631a6e1c6c22f9139047e108c4ce475583060a8432e8773055205443aa822da27208fc116475597b22f8c3aa809301fe12640b8886d18a62fd211fc051281108b63b986a10d0219fc34f85f30c3e422411f875508be2e74116475597b22f8c5eb81c3012603fc24c8271821a1bba116c06d1962339462480931086125407f81c3045908fe0b6817108c5060e32e82a9054205445fd80511a6e1c6ca04845f2272108c8448cf3133a05b45ce415181721a7c17b815110460a84600835d063a060c197833104e203dc11f865d0eaa38b43b9c2c3059632d23aac0f700d2324461e87731946024c0e18f57213108fe13880f718020bdc34f835d03060cc4197831d10460a840a8804101720a1c27693d10dfa1bfc3948fcd0eaa1dcc716823f0596094c2db81ed1f6a087465985bf0b3a32d46558ca9095e42e23b9c6a3187a20c47e78c2118aa06bc419427198020bdc34f835d03060cbc18e8823054205446328c63058603ec716418385ee1a7c600835d063a0544020818302d605c41388c69183630e40e7810d029a3d5c381877309da31cc13080828ee7300434f82f7030605ac1388c3902e2306c0868c69039e1dcc1ae831d0cba03ec63a8499182d09c63b980931802060c0b5882302a2010403480f704e2310c0e282c51806197462784991fe63ffc03f8ddd084610bc62293ff188d300e3b98c01030605ac1388c4301ee05440f7828709da4f4437e87691ae909c607b81510ee607bc600818302e2208c14381c3180630a4162827109da4f4437e876904dd09c604980690cba30dc24c87171fe63fb47ff82711bba18946158485185d300e07b81510ee607bc04986850cfe0bdc34f8c0106ba060c0b5835300ea0c744118097008201a405c86a1021a20c43958f570dce1c0c1db807f084613b430f82450bb200e402e8ddd085e336a3b9c6850cfe0bdc34f8c0106ba060c0b5835302e20c7441182a102a201043508c3f1846319441880f71eae1c0c03f842309da187c2ec842f1955060e17b869f18020d7418e88230542054403c80b90d46316462e81771066067c0d7818318ae30fc4408c648307208c03c869f05ee30040a882a106ba316462e81770d4602e441981af063a0a1c0f7877301ee060a3b9cc6918721dcc6284183904601e434f82f718020544150835d18b231740bb86a3017220cc0d7819f063a060c621888118b5060e0a881ef104601e434f82f7180205dc35180b9106606bc1ae831d050e060c6248c5f0ee7300c7e7418382a207bc020828718d635d43b687731ffe1f6c03f818309d931ae0e2882300f21a7c17b8c0102ee1a8c05c8833033e0d7418e81511b4a1d2c7ef8c5302a5317618e8163066a306c6118c29184203dc1628e2c98b30bdc34f8c0106ba0c7441182a102a201e40948177066a31646378cb1193e03dc1618e2c982f024ca1d4c038e563fb46ba4c0198ce03dc0a888230542329c0f78069180209841298ccf192e197403a8cd10932305c37e93d11bba108c2178c031989305e1638093050e1da43ff8271037e071c3128157199a12a46644c0198ce03dc0a888230542329c0f78041050e01f437f87070eaa1f6c10e8c01198a12146648493096a108c2178c03a7fe331a600c59d199e1974668843b1fc9208e0a8804105ee208c07d807f0dfa1ca46008c0b0d3e0d7460b831d17fa31740b58c0310622ffa62ecc1717fa304462cc97d18a715d45cc4c178d3e0d7418e817102c630445ff8575182e300a600c0fb1046300260bcb990386054a606c50512f9208e34f86a1084613b430f865d0dbe054410682b505ee0a1c07d8445085e3034411869f0d42187c8268c170bb24ec46728cc7063a0cd40b88c47185a452c6364c178d3e325c64f835d02e205ac18e8c21187a45346314823850e208a606c5b7182e303c2ec8c0704a641347dd927a981341644124c01850e485a419c05902891cc69d18625031f1f4c3e5846e82a30bc417b815101ee03bc6309017180505460a8818f08461cc41548c8327fe506a398c4230e6210bc2458f4b19091cc62119453091d063e0a880b90d460a1c0c78731180231ac6068833033e069c5f88c2a98030a1c2458c01242e300a600c6a100c608a40fc81eb00521a8c14e921901720a1c62c8bf1242e30246038bfd058600fc03f86fd0e0e1da43ed8271109212d46298621182603246008f490a724e5a62cc6a10d461b7c34f82f7050e067c0dc88331812301c62987d51ffe1d6c042825b182a302c32e905f06ba305c607831d1085314e42484b5182612440ec81568e631a8c6308c83180a20cc0cf81a7183a1b8e0308144831f05441548c83090a05441548c8300ba02e43518c87031e01fc01f8c1d016605120c7c4932225054617882f7050e0f5c02181511f3a0aa421d807f1ffe1c1c3ea818f2746321a0c7c2a900fe1bf439a80b90d461f6c4248c8b255202c40a28d73183a42b462941518086318480b843b1806054489a417b983235f45ff41578d421b7c17c907920f6025c8154151a6ce1c3205cc6a10d3e)) (q (ReplayFast.packedGroup 6 0x40424a806f0ac91f069078db885db0b04080849500de10b456388131ba2096412f8dbd1b6e36d47e88db31b7e071417691c900261592176cac71026374412f8db51b7a36cc12c8db71fa236fc0e2810105820bb4143849500de1f047f887fd1fe6366c0498621110a36e2409c81304b2097c6de8db71b6a3f446d983a11b7d204e2dd842d092a204c2068ff11739204e216849510262e763ea92de90270ee46e0801900120b040808ac705d60a1c2dd842d092a3ffc3ad8813010208f43058cf71b6e165402b90931b6a0a246dc88850c42366c3e487d125bd2b1e21684950f121f6c96f499f9b7a238e0b3816b19ee10cc6e3487f9b6607048e28db09087059c6de48318b9e486a411c44f113d1d56212842f1b3d1cae6ec8e1686a30deca2342f997ca0e845f4415782ae3abc15f8eb282af0aec1628eb882a303ec85893a28173054405c815717b905ee30f865e82af02e434f82f702ae0d74633415782f601c405c867f0d0a0be40b98167183631bc61c882312fa1414281835318da31c40ef815685f302e46334157895a055a116cc89187632146068c1c82f702e40b68c668173054405c869f0d460be417b817b063a0d74a31822d00a6058404581451882108c0cf81c301fe4ed4154d0d90e9d08b617b869f02f60c741ae8c27050e08b46058d7d0e1e1d340d3815128c61a841548c4102d238cc2ba8ac7276a06fc9d942a9834e01140e18df2845b0bdc34f817b063a0d74613815128c601c417c82a1055234dc0288ca718fa422404981ef1402012c719816908aa116c62088e3198e331403581c3021a330c07f849507720b147e4417b82a20bdc143817b06a21d54a318bd9045a05d45eb832f229a20c45f48bd50e560a841548fed17c6210c5ef422d8cfe1a141a882f702a21d54a31822d02e20d345ec817b01721b7c43f9459048a267c02f9144933f05443aa86df17aa03fc1a88bd9050e2f7c15a804706d602945ed81a3208921fe0e180ff0d4620cc0d7819f10fe2f6a3aac22d02de05ec3aa822d02e60d4436f899f276240446208c7d184e0ad465381eb00d60434418804b1a6e024c395845508b61b9c66383b91989267e0bd8755045a05cc1a880750cfe1a1417c834d11c601444cec057091d261e2b8853691c705cc045908908aa116c22f865f18fa238c66786a11882331c6628ccd0a16426a471d0fd03be4fea3aac0550e590d46116815102d20bc2116c57506a208b40bd875502c2332ca0980870e5a2b1a3aac351045a05ec05c86a302f2014c0a280b30e5a19fc34286df056a06e49d8836b069908b6116817c86a305ec0a886a10d3e0bdc1ae833506a22fd40bb915717be15d4397cb990e5e2b0a1a8c16d02f60bdc34f835d066a0d443aa8c3086a305b434f82f702f60d741978335050e208c624835119aa20c415082a90e5632c46448fed108707bc6ba482382da0bdc34f835d066a1d5634f86a30aea2cfc043872d173a1c6e38d8183895e060a396c6a1212d060e9b085e5006e10820bdc1510cfe1a1434f82f7050e05ec5f08183193e325c1ae816d02ce0d4c6108c3d12fa45342828503180e32746508d3712121c6e22b865e830705cc64b417b82a205ec0c1822d05e305ac5f3422d80e60bdc0a8946302b6055c248869f0d460a1c5fa8575167e108c07f84b917ce1f4c0b1870b17ae35f45008bd505522f7a0c1c17b02c2059c613817b05ee05840b4857502ce05441788ccb0dbe0b8c1438a0118fa405c14e81bd1816329c07881a71afa011480188e30e1a1d6c7da8cf90bf634b4961417b850e060c38d817b045a05cc620914d02de05cc613422d82e6302a0bdc71b045a060c05c82f7050e1cb43aa817b181e311c8a68c2c82f703fc11f87d50fa63f7c385817b0ee7070c28281528eab1a8c0b68053028a067c6058c41198e070c7ad8df28e5b19fc3428e3306a205b41a7471b845a060c0a8867f0d0a0bdc143946317b22fbc5ea834f038603c48a68bd702e22fd4282815309db1ccc12ac7db047f12549d6422d830601b40a8867f0d0a1b7c34f86a305f20bdc1438077045a0d741a9825517b22f540e1808f01e245345eb943902e215d411f865d17f60b2c24c9296847f2fd432f8bf921fa08fc5fb42558d0a19fc17b869f030608b41ae835302da05cc14383510dbe06f434f86a30aea09545ff8c19034e25f44c38519133d095607f857500da0a1c0e184ed17fa095432e8d55186e00ec165872c84ab15d403b82f9050e197c257907d02ae43f40eb825489db01dc35082f9050e28048a6897d180a140c712908d1826115c0ef8f4686a33044624914d1861095612a810d229a38546f48c1284ab30d4619823f8a064ff2116c1510cfe1a1417c82f7050e0d3ca318c0b18824534613805301161144247418382a219fc34282f70552060c116823f069e518ca2a8c7d1a6e095484489d6847f1a1434082a90542082c33f869f05ee0d741a9865f05f20544154823f00ee0a8405c84af02ae075c2768bd917c62fe45ed825506a113b603b809700a234dc2288039079a121a11fc077012e2f7c61d8d3708aa05b46448c1d0cbe25f428190fd191508b60c184ed0d0a1a0415482a10416054405c867f0d3e0bdc32f822d06ba0d4c11f871b04aa2f7c6428d3702e62424844946f19111c6e38d8bd917c62fbc0e182c301fe) (q (ReplayFast.packedGroup 6 0xa45078dc30a16372487e90250211455e1008db903f236d401b802f00520b1c6e68d0d21fa37242858dc3229b17945074d0d858e373415d8dbb194e409266cc1db02bd31466288db88b170c7403c806f092a03ec66c86fd1ffe3f2c7e6914d22ae36bc6868db7065e483c6df858b1b71343621a825b0b7e34328abc07919b21bf47e5914d086a17d4201833502d636dc233825b2685336621780fb27a602149e88dbb04b636d46db81f91f560cd466c8daea29b125467b80fb0b6e10bc412800922293a5e9d88db899b303ec168842d20fa01d424a831d065e0cdc19582491b7e16dc0e7913f1b8233646da93d10dfa3f2c3948825002e053266cc1cf17fa35f4031822302160a7460b8db88b17073c6e840879b5e36cc82f810705a241f418e8075049216dc35b80870116108c66c81791d2e11546e08dc30772125420687bf1eae3f3c0a9814d1b62142c0858dc9007207642c5929d1c2933661688249063a05cc6e38db3226a33646e1513581fe13b43b940879b7a372c02b8dc102e6371c21e805522e250cc0438b60a25f0b44904824d1b3236d2896c075067e1a4c1e581211e4a136288bc493077611ba87fc04f077203fc24a806f0faa1f6c7f8939324fa10346d785010b6e372490781dd1b72024c0f782c70dd21c7c085905f02bd42fe15e90b18cba36ea852c4230882106c1e28dc09c2f385c6dd50658b6e0b5c6dc82d11b760b7c6e6806b05724194901509b874207a284cc2d71b72024c1688dbb05be373403582b90202126438e4fc1839e01ac1918fc11fe63ff43ad801504853f0600780111f81424e16e9083902636da4d9c25d1365417e0e181c51b4736bc1a08dbe994f024c2f28dc300de174c6e580ed01ae034c06a80cf1b4633dc70a8db31b76125415d828904be3ecc17587890fb6329a6d1c5e51b86174c6e580ed008210d413080811b461bf282cc2bb05120baa6d1cda3092a12646e185e51b99368e6d980ed01a61ca47e580410b6e024c5fe90591b8610bc6d188250106005c381874d20be031c16282c71b7e37342ee85e320d636bc285814d1b920c746af839f03d141ae1a0815f023e4bda82fc069109a1ffc6d781c1038a36c46df83412389416606b80410bb2372c22380830b6e083437e87050e0e3f3440a87db208236dc2ec8dcb04c2111c3058903286645646e3504183de0b0c129823ca04b4104076810719ee36cc8128db701aa417c6e190590491417e0838cf701da10bc88993d0a0b300dc06b8420a083124c24a902b9b8a4ebc6e150258126070c16182531c5a2134960831d092e12646de8dbf1b923734801c3ab1abd3f562858c749f93071c6d94fbb85c63acc0844f9d892e15927cbc1df1eb718cc75cc5510ad53ace08384570ccd3abe3ea87d11fbe4c8a719c4570bb2471c20d4e178cba372a70ac071020e03aa6f9cdb31b3601a403c80ed1b8e05fc19a83311b6e36fc16481c50ffe000c5b54de9838a0afc3ff4dd181260b147f94d9b9b3637446ecc16b1b79366e0b38073092a124c24c8dc31b8a373404e83cd275e3d2c6cd86b70bca021c9794dd189222ff467b817f066a0ce41968db71ba2096c6e584950932370c6e685d1257d374667b831d017a12446e38bfd02fe0ce419683311b7e12542228dc3010a4afc37e85b71f9a4f726cfc23b1f7602126cdc491013a125424b84991b8637246e683cd0832022487e4d9984a636f419a8db69afb0f2c8e74ce19b7a0cd46d74ca9820210946be46479962191c6708dba994f070c6d7823f194d191e07f83c1092601c40838ca91b92191c0e281c3038236fc6d78db102d202646e390fd275a37343ea8ff1081a17048e283411b6d191e07f83c10926191c2068ff11afb1f549d14647985e03fc1e0806f092602549d687d30fa21f2c3ff846f0c8e34b632e8dcc995303fc24984b30faa3fc49c7850b0a0232a2679c7d11091338667081c3108636ba670ccb500de025424980ff0ffe1f4461480ff047e371a664d12f119d32d615c82bb057a0b046dc8db7278e3732659c2bd092a01bc08084b1095637246e280951b66071c3ff87d1281a32c62158c2e995336bc653c1691b8d328e20685bf1b95326e6dd825d02020b0490782eb051236e2643c3ab1b7931d60af8dae98d708040fc8c6386f60ad2158c20103f20ac47cb8c6a8e3707e40118db518c61c6c0454c6b8306197a634cdb91b6a36ec158828918d1318e10282011b72083406b81071b760ac41448c6308ae11446e585b1286631a612f89b898c700dc20c4c5f88aa317620c80d70115316e87e921498b30a2485247c982021f243e884a3085e12e262bc3351b79310e211842d18853156163925e98a712a42a24c51a762313e1978dbc98873d2c6e14c3f9f9e36c261ec451289530de036871f10a61f3c00c847297ab024c85f48138b82128c0808c2319ee36f40b98dc71b6608fc21587d51fe2103420883c1102614046e28bd51b9130be6e38c2982e636f2611c1010596095c610c42f1aa530662de82591806304e04980911b7230361b58db0980f18843244c03857a01b442990071f6607ac0f887fd050e36e4324835f06d618841b3901e9803000c008912c97ff0254249871497f73d2c6e24be9810a33da5edd06b1b5d2f560e181c11b5e36c49c4837d03792e766d88ac7838236ca409c0130582) (ReplayFast.packedGroup 6 0x1c6c1e8840f1c66021c33242b182f2371c6d780291b8614141588dc302a60cdc195832f005203940ec84130402483c940840f0b6e16246e682e90bd1054e07282472762080c0a981df082707641bb415380524ec4072824704061c6c6e181531b5e36f40b98dc70a0a0ac62b989fe82a7076c0ea8376805300a46d7884302a500a601482b102a500a69d88db9012603941238023049a01ac0698153011636cc21184130bca00a46e68dbf058e126407f911127ad104e07282470046034c0a9808b084636cc9d88db9012609342db81bf1b8636f40b98dc70a0a03fc24a841128a21efc1628f571b7e053c0eb91da85630ac42db80d30826174c2ec8dcd1b860ba60698f3d1b820c746d984a3077203fc21282e9081a36fc3df81d703be3d5c8ed90c51b91104e122831d028e36cc6e580871b76097c6de8db500aa423411481730b02371c9db84510e390ac66d980d301ca4804124824d1b6a008c01b831d0116104c6e5825f1b7a36ec0b9835505fa371c158871da26a370a209cdb308be3cf47198dc71b82370c3b98f592725054e0728cf702a648041268db51b3236bc6de832f0825054e62f8dcb19ee01a40df85b70ba617646e68dc30946054c6d781db03aa36fc6d88db3059a024407b871c82a7317c6e585d31b9a17646e184a319ee1da40a98dc903be104a3b4cc5f1b96039412381f91b6a36f43b4861506b91da667b8dbd04ba36ec1d584138ed236ca0a9cdc30a1637342db81bf063a054c39987c310da104c03d8013002e1bbc16682c718a236fa62fccf701ca09846da8dbd1a760cd41978c68881f039412485d326c2370c2078c5e98d336bc05d8db2881f372c072824702b636bc207850b1b92077c6d98c290175103e072824702b636bc6e5831d049216dc0df81530e663d5c3e18703185233dc21a80830012103a62fc0e50492174c6e593611b86091c18e85b7037e371c218815b1b5e14140a987330f861254208486d8a161042426c645063a034c0728247276209340fc8db91b6a024c163884d18d2317c67b484d863a4ec46dc82c70126039412381f91b6a008c12681bf01a636f4426808b0e3605cc2118dc31b8e128c28280ff28a1213667b80bb109a372c25185d91b851da605d8dcb19ee03dc6df81bf01ca01a43b4831d1a764ec41268db51b7217642e98dc31b9a128c6e88fff085e4f423b4c0bb1b9633dc07b8dbf01ce2ff40f08db504ba36ec6de865d1b9a0ba46e185d91a210ba60df82cd09460ba42858dc903b236c48ed854581221bba174d2c710da024c0098db9082616dc90741e18176372c67b80f701ca07e493992011b8616dc2e98dcd094644fc8e98dc0817733dc07b80e5017637340f082e904c236d469d920924360c742db8dc3086a48646e481d91b623f3c3998f570f861c0c60442e983c202ec6e68cf701ee36fc0df80e701ca01a45fe82e9063a3eac6da8041214e091c9d8807d0b6e178c2f281eb1b721bf47ff8fa31b860b146e8876922aa12846e28dc90a8a0e3e310827285d333dc07b81bf01ce0ba46da80411fde01f46d886fd0dfe076439487b11b92054c0a6850b0a06005c6e18dc722b221cc6e042e98176373467b80f72436370c21a9219010a372437e81d90e5230fa0f0c0bb1b9a33dc07b8dbf037e03946dd82bf0742098c0f0831d216a3f9a0f0ccf704c636fc1d082bf01ee34ec6da804105d20a1c1448db904023cac79082851b8616dc31991551b8902ee67b80f71b7e06fc07280bb03c236ec131838f108a0c743c28d3b1ffe4f0c6da41e199ee03dc0f08db103b2372425280bb037e039406f80d900d22ff47aa82611b6a36f40fc8d3b2432482418e83370656370c2ef8693024a35f46e09043241a4c8437e4f559b9212947aa831d1f5636d492fc84d206f4ec40498db89eab36fc6e484a501ee06fc7f387fd1eaa16dc9048893109a36d21c7c0f70742098c81b838ea43703942f29200a43303dc9b741e1817606fc67b809103c2370c2dd84a3086a1bac90c826103f236d20f0c1470302078404880bb01ce191467b8bfd243600dc10281f9040236d421082610bce21347d1849f239e371290dc0bb19ee126490cc113012206fc07287188177039467b80bb058e0b341608db91b7e36ec10081db03ae36bc6d892151b6a01041308fef242f0c74123521587363eaa68cc8530ffe001c68c500980ee41f407582d3201236ea8b8c2cb0922193288ec03306823362014c24517fa17942ec85e71b9a317c6e58fa319ee00a49318dae805307e46da804104c208046dc82c701260b74017802918d203ac24884ad1b92074422380fb20b531a60ef8db328ae372262fc20103f20b742c68037005e008c04591711b86176462f841508a2372c88f85b1286605e4158911d18d145c6011808b084608046dc8dcd058e024c12281f905ba00cc2db84a322e2104490a8cd91b5d48566d981c301fe4b1a8b8c03319b236bc8b8850b03be37220a4c2011b72024c0fc8db51b5e455c16e850b1b92077c0f585b722e248540a48dc4a42b0914100820305ba077c8488549117d473e31b8544a2e336d46d785051b8e142c6e481eb005e00a407584a91b8a0524653cc2919ed05261e0806f0082417437987bb02921b9a62dc2011b7207e46da802f005245c42f28ca718b6370a8b8c2011b7207e46da8037005e)))) (q (q (ReplayFast.packedGroup 6 0x36dc6aa82cb048633dc7e686fd02ba37746e0844f1c2f3d2c2454d99806600a40af4c43806600a463a849902ba16dc0358d111b3236dc10085d91b72372c04982c7200e1ffc3fe87d10c9218946e28c4309693666688815d03d600bc01482cb1b32024c04a8db91b8a0b3c0fd84a71b6a385467b8253047a3f3437e904c9b330b2c035849902ba07ac0148ff30eb6090c1918dbd1b7e0b4c4384d11838636ca680c2c51b71051e0e78fff00d605746e88db90dfa3f2c0a3800f002e1ffc16482bf1b6e36ec6808cf7241e16dc2f288251b853406100920f2762174c04347c1839e01ac0ae8cfb07961bf47ff8fcb0e520534007801718d237340c18dc3092a20946e885b70f810f2e0ae8bfd1bba37041e5807f084610bc2238dc31b96176420e4cfb839e01ac0ae800300120014020814d1b6a1ccc7ef92090f8616dc4128dc30bca3734634c499059a3fca62fcdbf038a36ca3f6cdc308461fb42db85bb0b82372c6db845f2412371c6da90ff10911fb66e183b9092a108c1d6c40d1fe21f5442440659b82370c1dc849500de0274211815d005212a462f8dcd1b66019403881071c2a41c483d82d31b6e36e46df85c1038a41fc6e84065813a12a462f8dcd1b8637040148bfd19ee119463485b70b8236dc90482d120e20eb46da8065241e34c41248db9006640948e787ed1b5d31a624a815d227d317e254802905aa38549bb4c5b8846057425d4c5182ba4e8c6e24c3f895e00a416a907d1c29302615e80fd03da08f43ac8fb70f6230246e4849724ce2fee04a8bfa981312bc8738d41083217446e083b710e6372a12acc2f02ba36dc6e181ed01c609543b0476981ee01fa38ec7611f9a1f0c37e840d0012020a38dcfc9085e0574251806f058e024c06687ff0e3e3d5c37e87c30e361c742e08db7241234c46da831d008202048978daf0a16513c862471d81260b1c251806f02ba1c7c3e187ff0dfa10bc604471b80de057438f87c30ffe1bf421785b718110ac604982891f65076e963840a83ab43740dfc3cd078a122206cc02905720b0470a8dba8053036467b80290846034c6de81731b8e512c21b8dc081b300a406c8dc301ce111421d871d1b8d02ee22a8f4a805300a46db80bb092e37240ef8dbf03ba36bc0ec91db02ba44dc86c8732817706fc6d980bb1b7e076c0eb81df1b5e476c6e481d51b8e140c0a787690e6507561588ca68177057405d82b119ee07540148db700da06fc164871b1b5e07747ce8dc88e3700a46db806d02ba07540df82c91fe61d6c1918243002a1bba0eac15d01b2370c0148db701ce025404880c11b8a36c41e681d503ae07646d78dbf1b923f04281841908aa371a158c15d005236dc15880910006003c6d881d503ae36bc6df8d01226d0ac66d9815d005236dc38d8dcb04b60ac46e480850ee71c1c3b4c7db10911c6e0148db70e36373485f871b1b9a057405d80291b6e06fc38a825721611c6e0ae80d91b8600a46db806d037e039c1658ff31ffe37746e08239878a43520facdbb03c334b46e5415d81fe36ca05dc5b701b2370c05d8cf703c2115c2288dcb1b82057406c8dc3275e00a46db806d037e03946e283bb09661f543e987d10f661f2c3ff887308de0b0c15e8db50c4236e46dd81fb053a0a120f0c0d91b86039c20f40bb8b6e03646e180291b6e01b40df80bb03c246c46e280950ac902ee0148db7059208e41198dbf0ed202ea0f0c5b701b2370c0148db701ce07846e387731b82448c6e5825b0e36000c0fa4773805236dc03681bf008637740fa86fd046a1ca43ff8091001e36c40a681d51b5d078606c8dc3005236dc0df8453089a372c6e0825b0086416c0aec09502b903660148db700da06fc06c8daf03b607540ee8dbf1b6237246d982c9012203fc0f08cf7085e3e72276c07f001210320f0c0d91b5e07840b484ec8a8b109487c44ed81b236bc0ee8dc91b8e15cc21585011691078606c8daf03aa36c404881bf005236dc0368db301fe076c6df82c903ba37242118f9c81b312540148db7037e36cc07f80d90a1637240ef81d91b7e36c48ed82c90646151206ccdb3092a03fc4168cf7185e36cc07f84ed005236dc3b980d903c121364218cf68ed33ef4042471da2b2370238dc0291b6e096c1588dc90892021437e8fff0e5236a46df81db03ae36bc6d8850323b64e1a0fac0291b6e01b40df8fd3012236c40ea81d703e9104e2c486330bd50ac60148db7037e07740ef8daf258236fa0facbdb1b7d07861918dbe82bb4ebc6e24153888e078206fc0fd1b6503660df81db03ae077c6d791db03ea372205dc1db03ae30fc6d74029817600a467b8c5702a500a606c80bb1b6603dc03481dd1b92076c6df8029037e01f47ff80df276236e424b8dd081bf315c05d40d98176039406f80d917fa01040218db51b8207e412482470d6e0cfc0ae8d7c81770ac405d440f989e36fa174c5d9049102ee6d780bb1b650ac661482b083c3125c82d40bb99ee00a407b81e11b9a103c0fc82011b6a36e4020807d0dfa1c14394878705d236fc05d8cfb1c2d0ba60df81d718b6476c0a741e199ee03dc01481bf093221341748003000a01043778db50582078490a8dba85d300a442680f7037e0ba403e800f24150ba60348029037e03dc4268fef1fa636c416681d71b7d0ac60a9802917fa05e419583370562) (ReplayFast.packedGroup 6 0xb40138029068e03ac07690070ffa033439d862f1b8a11cc6e6810b006a063429c8c07090518c62398dcd0ed600b40138029068e03ac076840f1b6e04746d880c50b82128c45f462f88e6373424f846b005a009c014834701d603b42078db7023a36c409080c502161f3c75c8dc888e71dac01484731b7e103c6db811d0242047c0628bfd133e188431786930c621fdc6dc831d03e23ed43ac8fed04e518be1a38bfd0052047408f812108e636fc4cf862f1b8a1dac016802701d603b46d880c502160d14327839d073e3de46dd82ef0f061cdc6c6873e8c5f18bc319864f0d25267e3b5802d004e00a41a380eb01da11cc6df840f1b6e048408f811d018a00d45fe93110b6e176c4188dc31b96267c6e28d0126ca0c7424a842d096a419c120499f8ed600b40138029068e03ac076840f1b6e04746d880c5093622fe563899f22b91f3e0368091039a033439d8d8c8ed700b40138029068e03ac2398dbf081e36dc090811f006a2ff43b78dcb0ed6370c427845719ee095c3e7476b805a009c014834701d611cc6df840f1b6e1dac6e688130f9f36ec6de83310756189a3b5c02d081e36dc1a3876f1b96048408f8bfd10621dac6dc865b0cba18cc6dd8dc504ae33dc3238db28ed7047408f84731b7e09ac01488bf0cb30cc46de464f868a22fa1a3c15d068d179e2548dc4868f11cc6df83471b7a0cc443f43478922103c6db806d023a36c404880c5019a401c39d87fd068e37342f384a70952370c2e08c071209179e08e8db101220314248840f1b6e01b4066873b068e37347f98ff1021637146c68dc9095a370c2e083c1133e10321a3c10b068d11ce08e8db10216193c32c873b08e60d1e25884ab068e3722239c6590e76193c0ae811d1b62072c1c2840f1b6e0244090811f018a00b4019802917fa11cc2db85db1062370c6e5876f071e36e42f3876b0c4218cc6e48dc5094214f461b438f83960314085803503e22f547ec818d09361d6429c8dc51fda0e3c241476f8052096412d8dbb1c2a33da3b5cf5b0bcd11ce32c873b0c9e057408e8db10396103c6db810b006a1dbc6cc84731b8a1dac7a48539031911ce01a864f1b32283c6e1815d023a36c404880c50396103c6db806d0ede1c7c3e783c10cb600a431084730a7215aa6ccc64f02ba04746d8840f1b6e00d4090876f0cb21cec0858dc9068e36c43b58d018a9a120a3b5c06d0c4218cc3b58db89077283c6e1476f941e12546e146598c9e057408e8db10396103c6db806d0122048408f80c517fa033424a84931b8637142ed93ae8c9f05746e6876f023a36c404880c50396103c6db806d0f761c7c3e790070ffa00d441d8dc90c9e17042de8dc31b964ebc20e8dc5089e14f44678dc08c9f031432786210cb120ee3dd803521d2370c6de840f1b6e1704036811d1b62024406281cb1fe63ffc7f8816711c613b467b47bb8946127c815476f9b9a103c6db806d023a16dc32c84990c4216dc6e68db103960244062922e8cb304746d881cb070a103c6db806d023e031401985e71b7207c432c8d751b7a0a1c0b38cf709322f54129915b1b69196604880c502161dbc7f6873b0e2e0634251849f0a72370c7b28dc48bcf49fc142440f98ae1eea1a0c5df0bce1a4a062c2b900660314123883b1b9a103c6e18341018a032c085802917fa0c741868d010b6e174c32c8c511b96048426b8daf0ad6372486287330f8610b44364d01818a0ae401982489077031415c8033048e0b346808dbe881f031441d840f018a00d4166914d1b99340662780c49077031415c87bb8066091a1a0c0c5057200cc1a08246868f36346e24341818a0d046e682cd081d05561a381548683031415c810b006620ec25784b10956370c6e48dc50f76093c18e8d55068236bc28590c5068f3d649c743418066031415c87bb049e2ff408e8121068e0d046df93631a0135562178cb119ed1eee41d84af1b8612ac6e283c10962372406280cb021600d40108027005a2ff42db85d31b9610b420687bb0e6e4a846c68c51024a36c2651cda11b5d20ee01682b9004e031401a802100662ff4950883b049231462ee9346907700d406282b9021600a409084d7024a36bc2418db11b8a196c2db85e51b8620ec49ac56b1b9111c693f888506ed031615c8027005a00cc0148db7057a0b0c6dd8db9018a11c483c828488e336dc1618db9059236fc1b580c50596373401484710e7f37247cb84d70ad511c66db82c31b720b2c6e686331b8a18841648dbf06d636c4065810b0a7a363439f87cf08e103166db82cb1b9a12ac6e284af1b860f042588dc9004e0b0c6dc82bd1b760b246df80cb018a03040858035004200b4950836b06be36c429e8d8d0e721cfc7f887cf08e6233c3108dc1126a36d40f686e9008233dc89c8cb1194516c60e9887f066236fa102c069092e05743ff87d11095063e24c8dc518a218941dd818e82a700dc21093af141e107424884ad1b8a373404a8d551b6e08041028db90c7a18940a98457089e33dc6e083bb031e212a0a9c2011b720b1c0fc8db5040a37240ae8dcb0b6233dc130804102a607440e98daf223a36fa2d8cdcb08a211542b985b128662ed26aac095095a3724211815d00da0b2c6d987a5838e3e723b0c5bd0596096c11e87610f4a45c22f5c64503d6008c2db858d1b320c7435b82450bd6)) (q (ReplayFast.packedGroup 6 0x1ac0628491095612c438f8dc51b921f0c1e0850b1aaa102a1a3c0df0bd2373416c8db7024236bc0e480bd1b860314085802901d20b8416d8dbf1b720c8c1a38415031a128429c89348bd30b646db80bd1b861cf431782d91b6e04846d782d31b7e0c8c0ae85e88c5f057405e8dc305b236dc317873d902636ea317c1211b5e0b646db85e91b7a0c8c6df862f0e0300a443845e9817a17a46e1462f817a370c25181211b5e072404880c502160c740ae86ee85b300cc16c862f01be0ea46dd462f83020b6431780330e7a1052317c0bd1b860484013802d006600a424884a3094237346e482df049e03ac186812709ae42421a0cc4f048d0b660ae82d91b9617342e98341017a370c6e685e9894610560908daf012207241c7c10b018a1bba1a0c0bd1b86373425181211b5e0724048806b018a042c01a803300520c743278dbb01be091c9d8871701d21cdc0c685390c6e120c6e28d8d12690b6605e8dc3092a048405e81810bea0b6416f815d0bba36bc0e480911b8601ac062810b006a0084013802d006600a45fe80cd1eae18bc8628dc9096215ac26b9309048d0b669a794370bd21a3409340bd824236bc68881211b5e1c041a08db71b7a0c8c6df838f19ee02f43ab85b7063a031401482d9082a1c564388dba882b0e3c67b80bd0eae16dc062803501be095c20a84af0832108c6008714882b031406f80bd0eae16dc1c78cf704ae2f546dc81211b5e1c041918dbf1b9a300c0488c0c85b30b4c16c8dbb1b72037c12b8bd486831c0418e803320224ec41238dbb1b720b7406f83411b7d0e3e3ab85b70e020c740908daf006636cc0e18415071e36fa20ac759024236bc6d981c3017a1d5c013802d0052105422b8eb31b9603ac0ae82e105a60b746e68dbb183236da3acc03500423172318c0d7083102f631880bd1b7d18c606487570b6e1c0418e81211b5e00cc1c7c3231b6e426412340bd817a33dc2488027005a00a423980eb05c20e3a239ceb303aa125c6e440bd817a12443ab8701063a00b401980290c6203542398dcb04c6096c6dd90711b6d18c61238db704b6372c239c5d1071d02f623980bd092200d4318447380f212443ab8701063a04846d786fd1f9a126424b8dcd1b9211cc2e88db71b960c8c12d87591b7e36f480181088eb31d5c2db8701024236bc013802906463f646df91e11b711d5e01a8421024236bc062810b092212b42538dc91b8a074404a815d1fba05740908daf00d612442568dc903a203142538dc5012a1ffc37e80350a0610746e3844d08aa37046ee8cf68e031c042568dc9024236bc24881d102ba042c06284a71b8a02543774701806a106438087330fb6316a39fc081000e08ea380c1211b5e34440908daf02160532375c5e50cc9177e12d8c0110a10d0604981211b5e03140858033039e0d046dd85df1b6e0b4432786ef093237342f282488c9f0b44317c033242d177e0908daf039e024c03580c50646193c24884ad095e03346e48dcd0f3e49a21a0c1211b5e073c049806b018a00d43758dc5068236dc19185df0c5e124c7f945df892212b425792031b921cfc6e643418bbe36c40928123024236bc0e7806b00662ff41a0870101d2124425684af049e480c6e48dcd063a1cfe3d092688e032ff42ef8db1024604941a0873e8dd7177c6d88125024600d45fe84a70e021bac6db4701894e193e0908daf039e031401a83230c5e1e741c8462f8eb642cc67c45df821604846d781cf0c5e063429c864f0bbe36dc1918035084216dc67c875d0f3e451c6d9464f895a129c6e4853d1b89177e06281211b5e073c035826b0c9e480c3fe80350e02373439f85b70bbe477c6e286250c911cf618e824a8c9f00d4248864f0e031794210464f8922373424f93911b8918be0908daf039e024c03580c50e7603341a38db708e7124401a84210bca0e3e24c8dcc868f1cf43d087710e721d6c0f883231aea08ec17390ae824300d42398dcd024220ec1a384731b9a0b546dd82df1b6e0e3c1708dbf01be03146de816719ee238c04287011b650e3e12b884c82430d1c2398dcd05be36dc16d8db903e20b546dd80df05c236fc074811d1b62048408f80c517fa16dc2ed88311b86372c12c838f0ebe08f2239c62f068e04746d880910242047c0628bfd08e636ec16782d11b7236dc32787590eae16dc7ec884319ee096c6e5876b1ea6370a3b5cdb700da128c0ae87168eaf193c1a384731b760b446db806d023a36c43178091018a1eec38b884319ee03dc6d9473f806a1082327c11d1b620d1c2398dbb059e36e41688db703e218bc07480c5021600d47f6873704e6063431086250a72120c6e24473868e03a4090811f006a2ff42398db70c9e370c375c3410841193e2398db701be210c67b84a30066047c090864f1b7a04746d8862f012203140198335049616dc47186ea8c9f2ff41318dcb1b7a0cd412585d7278911ce1a380d5004211cc12b881304b233dc6e187571b9518c60428423083111ce24c806d01be18bc1a3811d1b620244090811f018a00d480387871f6e11cc6df88451b6511ce07480d505b236e40f880e308e6370a317c11d173911ce0148bfd2012372c7a98420868f36cc2398dcd09320d1a207c40f1b890d1e08e8db1038218c46e1862f1b8a0d1c207c5b7275d0d1e2078db700da04746d88091018a) (q (ReplayFast.packedGroup 6 0x36dc03680651b9641f4038802904b211cc12a80ea88e701946e5825900da370c2df84431b9a36cc16d82e11b7236fc38f8fd8837f110c6e6907d1b6601c401482df214e483c7a7920120be36e40118db5037e03ac045842318d636cc2218dcd096237240ae8491012601b46e1806f09723e743eb82bb0e9a36ec0f4839f264906fe049806d1b8601bc0328dcb01da041c6dd82bb0512097c24a8fb280db06fc2218dcd00da12bc759841e837f01946e584431b9a30fc6dd80df20fa01c401385b70bca36dc15e8259037e1e143c4875b0fb608f40f581ed1b6a015401c83c5079a37046e28439274506fe2398db90886373461f8dbb00ca372c2f28db704b20af42db806d01be36cc42182eb1b5e0a1c7dd873d1b6a30240df8dc68e7b015481944738886373461f8dbb00ca372c2f28db704b20af42db806d01be36cc4218daf038611cc5ea406d8886373461f8dbb095e01946e5907d1b6601c401480eb05720b7c16d82e11b6e36e46df825903e201b42db823d0e3f1d6c3c2884480db36cc2218dcd05c236fc0e282db1b72024c61f8dbb00ca372c16f8db704b201b415c80df108a1e043ff84931b8a0f34507464785823fca221c64500ca197a0eac2bd092a10b42df92df0faa3fc43ad90ea837f06fc6d981c3057a01b40328dcb01be41f403884431f3a37240ea8eb30c8e12646e690fd18b636fc9de87d88c8f0af40368564837f0af40328dcb012a030c0088dc5079a129c0df8dc708864b7c3ea875b216608f20dfc09501763712032c6471b9a01946e18457037e227a032c0651b7632d44218daf1b660574617864f892a070c21585050c9e004ca28464780ca36ec65a815d1b66210c6d781c300d612643238dc31852371c11f85051d5d193e215864e8c8f115c5fd815d0932210c6d7806b00ca36ec65a8db303864a5a06cc4570bb2471c20f4065a0fa03646e680651b7903666d98029187e1c546e186471b89019683e80d9227237046d984571b861fb43238dc900ca371206cd1391b82210c6d781731b8e036428285031b8607546e440d99b8e10dc6d9849902ba210c6d781c3169215cc0ea8dc30c8e0ee40ed8dc50952036238ac4ab05aa3852327c1c30a0a076a2f4c495084a427220ac49519624b7a12acdc31b6e17a46da84151b9a308c12a8cf68bd30af4037815d0922035c01380291026373425584b11b8a372404a83c11aaa3f248ae90070ffe3fcc2df8fb70dfa3fc46e5840b1faa140418e8dc70e7e44cc67b4415857a12ac6e284b11b92355404a815d092232cc67b80411f92416a158cdcd09623724037815d092207e41008db51b720aec7e482b0868f36ec06f84af094e37346e2824903f208046da8db904be3f8a174c1d103a6368a0a9c15305d10d0625684210682371c222815d006e0edc1e68dc50926483c7a78db90e6237321a0cd410682439c6e093af08a6010c6e28dcb05b236ec13181508683108c2238dcb0bb2439a16ccd3105af36f40c6c31d066a0cbc19b832b1b5e1f046df412184ae037c7ff8084821736bc0e78bda818b160c2d940bd878a208a043c2d1068100b60e391f8804f02f46e184951b6600b46e6834702ba009c0908daf018a042c0e18fdc805b0b646e4818d02ba009c05e8dc3024236bc062810b005a00a40438dbb1b66070c4168cf71c2a12a46e280951fb9021e05e8dc3010e420a0c6c027010e36dc05e8dc3024236bc062815d031a37342e08fc11b7e0b4c8498dba831b009c0438db7024236bc062810b05c20b6c6df8db9039e0c8c842402782ba04846d78d11010e36dc05e8dc3082a36fc01382d305c236ec4098dcc804f009c0908daf010e36dc16b8dbd063a10546df80bd1b8614146e3806b018a00a47f98fff0c9e063438a82570bd106360438db7031a36c40628bd50e330dac6dc464f846a10240428ca6882b04846d780871b6e0c8c16bc2d7024236bc062810b0dde009e16c8dc9031a36c4013802d005202546e284a90a92424407542d785b237240c68db1005203a416b80951b8a0e3e2a4856a85af04841c78dae810f021c16b8db9012603141688dbb01be04846d7806b05ba36fc0e787ff0e8e36cc1d081cf03d1021e0ae818d1b62049409181211b5e0314085803317fa105467b8db30386021c6e68c51068e093c18e86ee810f06346d88125017a370c09080350042009c016803317fa091c12493090b9a372c04382ed1b7510560908daf02ba03140858033082a1c640e78dbf00660d0220ac0bd1b8610bc001911485b3057405e8dc3021604846d782d903a2142c06288f31ff90b6616c8db70c9e36ec06f831d024236bc0e880330496419412342d9817a370c20a8dcd0b8204846d7850b031a36c406282d9012602dc6dc8fc106d636fa16cc15d05b110560908daf03a202f46e1850b018a042c0ae8fdd068f06346d88035012602546dc8dc5095618cc0cd848285b304846d780c503a202f46e1850b02163f720c6c0bd1b8604846d780c501220b646dd80df031a372425091fa831b02f46e18495005a0b646dd8347004e00a406f841501d604846d781c9012201ac062810b0e2e1cdc0c6862f8a7242422f4c17319ed0b662f48dcd05b236dc0908daf0392024405e8dc3018a042c0ae84951b7a47ec3778dc9063a0c8c8018dbe882b17a46e681211b5e072404880bd1b86) (ReplayFast.packedGroup 6 0x19467b8029240236d4020825d031e1c143c38c9b04920ac492d40e18bb2054a036c06519ee36ec0368dcb037e03846db85d905b103866dd81bf00ee00a419b80e10932124c6e68dc505aa027407540e19b7601b46e58d2d1b7603840f78db9058605740328cf700d20e340498ff30eb633e418e8337037e01dc01380290656371404e80eb05a608146df432b9b7603840f78db9058605740328cf700d20cac1c6c33703de36e40f88dbd1b7606fc03b80e100da372c01480c918be0b4c1d580eb0cba0bf404e8dcd050e37143128c54866f07bc6dc82c300ca33dc6de815d1b7606fc0708069092212b425384af1b9237146e6832b0b6207446d7432b8c4a024c91741ef80ca33dc1958dbd04a636d40ae8dbb037e01dc0368dcb00d200a483d81ef11e212b425384af075637046e48dc51b9a36cc6df843b012a0b2c0e28f9c865705746dd81bf00ee03840148dbd066e41ec1958491095a129c2578db51b9237146e681ed012a49ec1658fb7075a214a19bcdbd02ba36ec0df807701c201b46e5806519ee01a40148db901260b0c7ec875b1f6e0e3419b80eb092212b48038dc9075b16c49338dae866f36e404e888f066e37121c6cdb9012605740328cf700d20b541698dcd1b7e317c63443378b96174431e8dcd0c4a2242195cdbb037e01dc0368dcb00ca33dc014907b11e2129c6e08dc503ab010c0a841bf9b8603840328cf702ba10bc24a81bf03aa371212fc31d10fe36ba102c32318e907366e8875b19f106fe0df8029013a41c46db8dc300ca33dc0368dcb0cba373416581cd04a636d45fe86e1054e08942d5848e83df0b3c94a41d58f7241720e6c06519ee057461041bf9b862ff40e681bf26490736143806d01c212446e5806519ee2ff432e8dcd0dc20a7c1538db91b6a07bc38d8c551b9218942f341bfa23636f20c7c42f0105054621d815081c301b46e5818f0cba37340708db70b82370c2db81cd2362371424f809500ee0b2c0328cf700d200a40ae81bf059e41ec17e84ad053a37246da825300823f247e941bf82ba01b46e5865d1b9a03846db85c11b8616dc0e691b11b8a019467b8db9037e3ea46e041bf893e06fa0e6c0e11b6e01b46e5865d1b9a0b2c2278dc1039a00a403b907b1b7216dc9d7849902ba019467b8dc5037f0eec312846f0f9a3ffc6ee418f81c236dc2db806d1b9600a432e82f31b9a0b2c2e08dc300ee06fc211844f1b82073483d80eb1b7202740c741cd895a129c6e48dc5012a07320dfc15d005212641cf806519ee01a40df91b1095a37146e48095190e36fc0e980cd0f3e0e320e6c44f1b82019467b8fc9040906fe03b80eb0062106a070c5b7037d01b60328cf700da16dc070825e837f019416c8cf681c301b483e80290b7a16fc6e68dc305aa41ba036c06519ee01b403a8db704b6223403680e10d6e01dc03a85f51a1201cc1a78dc300ca162c67b40e19b7a01b40df80e10e0106fe0328cf700ea36dc12d807302ba36fc164810a80db41f40328cf7004e00a45fe806d04b609846db8db51b7a41c47d581f9066e1244195815d1afa37040df913f1b8506fe253848880db01b46e6907d0bea019467b8029037e07546db85ed039a41ec0758db902ba0b4c0498fd91b7e1d6c7e686fd010a019467b8441089237046e38d41093236a46e441d5837e01b46e6907d0bea00a483883ad1b8650dc0328cf7086a41f40138bfd02ba07546da8fab03f21adc6be8dc10bd2010c5b743ad8922009c20b83ad00763d441228c42875b019467b844702ba49da0dfc06519ee06fc12fc2d91b6d09667d1824883ab019467b843500821244013802922aa02046e286fd09523f2c6e4841110da33847ea41bf80da37340328cf700520b2c0e6907b1b7205747ec8fcd0dfa07546e184a3037d07560328cf7214a01945f441cd8596019467b849102ba06fc6e184ad094e37246e2844717fe1d840e681d303e236c438c8dbe837f10d4372406da0fa019467b802905aa03ac0ae8447095e12ac6e18dc520ba1f0c38381bf03aa45540208db5241201b46db41d580ca33dc12d82611b6e48246da41bfa0fa019467b84ab1b8a12bc6e1905d0f861c1c2588dc9088e05740368db70bc601fc0328cf7004e2ff40028043008237046da8fab03f235f418e833f194501b60328cf704b60212032c02900e241f42218dcd037e07540328dbb05aa195c075406583aa06fc2db806d1b86110c6e680651b9641f40388029092a10b412c82df01d612ac20a8dc50faa0f0483f41d5837e16dc0368dc3088637340328dcb20fa01c40138bfd01aa041c6dd8495085a07546db85e3075a097c6da8dbd00aa34ec0fc832b007231446be83b707a637042068dc51fe232a21d6c1bf088637340ea8db70bc617740328dcb020e36ec0368dc3085a12546d9802917fa0eb46d792df0fb21e1c422906b1b7d0eb60ea8db700ca372c0838dbb00da370c216849501da06fc2db806f1b6601c401381c325be1f543ec87d11fe21e1c20685e90822211400983c11b8236fc3ff8dc500ae455c3d141d580da370c0328dcb020e36ec06b80d520fa1dbc0ea41bf80da370c0328dcb20fa06fc6db83ad01aa035c083876f03aa36ea1d6c06d1b8601946e581bf1b6e16fc2218dcd20fa36cc038802904b236ec16a871501d6371424a842d09620f041d68dc884b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42400a8db7001e009c6d7806d019236fc0088db91a1a36d40fc8086802303246df80151b6e00440138daf00ca33dc03680ed04020dac6d88fef007601046da829d0445032603680151b6e00440138daf00ca33dc00780cb018e03b41668cfb1b9a01f437e81472561005600a8dbc80530d743648176802b003c1648dbf057a36ec1d582c31b720b2c6e6806d0022009c6d7806519ee03b406a802906d636c432e8dcb073a111c18e8feb01090046007806d01ae035406780111b6e0af4165876f03e9004600780cb00ca33dc0088dbf057e36ec16b80e08023003c065810a801f0194007810900d9003e090800f092a370c06480271b5e01b407680d701aa033c0328cf70932373424b8493002237246e28db7079a36f48018dbf002a4b02090c00f092a370c06480271b5e01b407680d701aa033c0328cf7063a00446db8499092637346e283cd1f7e00563b790d31b95004624a8dc300ca33dc24b84991b9237342f28340801f003c00a8db70022042e62780271b5e01b407680d500ca33dc123824d1f5a36d41308dcb0bb236cc6e181491059005600a8011801e304c0138daf00da36cc0e180ed01ae019467b80690ffe3f4c37e8043010a431c0088dc0802b003c0138daf00da03b406b80d5019e019467b80690ede372c6d981c318261ffc7f986fd1fe2377400a8dc1001200143778235104a08e46e1401580da03b406b806519ee377403f8dc1088a00462178dc722b2370a007c0271b5e01b407680d700ca33dc0348dbf039e00446dd80151b6e0c8c960825b1c5a372c0078db4802b009c6d7806519ee00446dd8db3002a36fc7d58db524be03860328cf71f5636d4020806d05b2009c6d781cf01da01a413090112762372c1018db90bae37447ff83ca802300540328cf70022097412b810b1b6a07e46db401180da03b40328cf7004e36bc6df81cf00224b046db4011802a019467b8011008236d40fc806d00e703541234011804e36bc6df81cf00ca33dc034806d01da3f4c00a8dbf004e36bc03680d50126000c0088db900e636d40fd810b01c21bf47e681211a7636da090c3230475042e03680d500ca33dc12b82471b6d038603680ed00ca01f467b4073802a009c6d78dbf00ca33dc12e80731b6e0c8c43e4073a06e005600a8db700ca01b4039810881a307e46be407380ca0b5c67b4015863a009c6d78dbf039e01b407680d700ca33dc03492c11c5a096c12b8db51b9636ec007c00f0ffe3fcc37786fd0eb6001400a8ddd00fe090c6e0842f0b6e448c6e1400f80da009c6d780ed00ca33dc049800f1b7205344788f571b821c0c6ee402781be009c014815f00e619646df407380e6370c013802902be366c18e80d11b6e03842e085bf03c1038603680ed00ca33dc1648e2d1b6a36cc0e2842f00d244fc2ef8dc11b9623c40e68db881a3009c0148c5702bd01ce6ec8dc7004e00a40af8d9b063a01b407680d700ca33dc5fe844501a237340398dbb1b6605fc0c6833106720cb46db8dbf257e0b240e285b70ba2177c6e540d181a2037e0398dba81a3019467b8dc7088a009c014815f00da03b406b80d1019e2ff40bf8339065a37cc95f83d10dfa17ac01c803b00fd01ce032806d05c60422036c0731b86042c03684ad1f923722036c0731b86019467b806d01c236dc12b810b02a236bc0e78dbf005201dc8f08db9057a037c09086fd0e0a3f343c38fd905d631642db82871b6a3e9c210415180e6370c03680e11b6e0af40328cf704ae009c014815f063a048437e8fcd0476090400385b7275e42e46e281511b8104860398dc300ca33dc03680e11b6e095c06f8083010a370421190cc8217042c0398dc300da03846db82bd00ca33dc12b80df02423704021843b20b6300404a840e824305546dc809b021601cc6e1807700da03846db82bd00ca33dc12b80df00d200a41e281211fe602546e284a701d60b6c6e681530b6e30040aec4231e95054e0398dc3012a371425380e11b6e448c48a85bd1b9504860398dc30242106409080731b86129c6e28095083a16dc0a94155821601cc6e1806d01c236dc15e806519ee095c06f806901262f549018ff30b6e1ff47ff80831b820f1409091b124ea37148f18dcc8243019467b806d01c236dc21181208107010c21d808282a7042c03680e11b6e0af40328cf704ae037c0348d188217125c6e4806d01c236dc15e80df00ca33dc12b8153021636fc0398dc300ee12642498dcd1b8a027487e4153804e00a46cd815e80e7100c03680e11b6e0af40328cf704ae037c0148c2304aa10bc24a8dcd02a636e404d82db01d601cc6d78d1110b205520a9c0e11b6e019467b806d04ae0af424a80df085e1b942db8c231b9a100c12a81f102a636fc98881210c421db4139415580d2411a0a9c0e11b6e07c4049849500ca33dc217806d057a095c06f8069208e019467b842f00da03846db82bd04ae037c6cf81cf04bd038603680e105be4012070c07500da0b8c0328cf7005203846e5907d04c6111c0758153068e370c1768dcd056212c4255824f1b92371418e82e919c2142c0aa938f000a1f0c383818e82a7372c03682e302a61bac6e141538b6e019467b844700da037c1768dcd0956371482e87c30e0e4f4a070c06d00ca33dc0708dc3092a054c2db85d31b9a0b043e4864c82a703846e1806d05c6) (ReplayFast.packedGroup 6 0x2a424546738db219d436b937924fe2ac4339898497f709f479181208ce704cc52c867324812fc61be937b0fc52fb628c8b4c97d300ac7c58e590b061b8406f80e107fa0a0c1b08b42821700ac9d4819b02152f6e3498bd5805642aa5e2c32f27612e8e0158097106600e47928b6387d613e2210c6b70841242e1dc83e28057242c0154b5f84a22f82485d08912150f0e2a28ac7078613a2263c559098d2ab60898aac958f12542054aad8a72061a41dc3011075299e2bc82428df7146437d86c78aae1b1a50ec55728851cb676185c11d911b1e28c88ba8c6309746bb45dd86da1a4a225c44b0bba2f143038b628bbb18042fd8b5e889727b450c85f914390ed61fc86c6875319cc18b86750cf63dc219fc5790c0e112a114c5fb1e3d088e029808a83b7299c5d141a5a45a06940d381a11ba5049636f83b481b320fc2004073878a1144318407180aa07e41d4808b01aa035c900807101b2433456340718752015404580d5240207e4039924700e201540fc872d075201cc04580cf01aa48040ed85dd0452174c5638aad0d6e0cfc11183ed21de00e44bc9309168604945ea8fd124fd2f560bc9091130d2ab61f79306814b029425b433f867e2d0c89641db80aa0ea404580d5240207e40398aad00aa0ea404580d5240207e482a4013a8a2004c0ed4bc981223fa25cec37b06dd2d2635490ca94f3124c25980a5a0360292528cf2509f90ea65288a7903f22b1c0fc83a894a3186c5284b438d262cd626b84d500712b1e02a82290b024eda093c68d024d0ea61d48f4f0cc927fe28c89fe955b07e45f68228950f073c60b4a7983f201541f9822894a3015484b44f589ea3d0a3e2cbf10dc616ca225c8070f8a20442d2844b04a6171a50ac121095645d24e6c05b045122fe3aa9349117d072e0e581c90386073c73541cb939a07040e58e50939b393472349c58d3a155c0998d24839b07341bb499f8136350a016c49301fe00b47ca497f885e3412429c579042a214a039c073011525e6038805327e525ce8de893593a223c61098215147123a656585191581238e258866291b343bc9a948d187d24c2a45fc03f01ee01f2448c09305763fca447c093011e3812446c6670916041443e487f84fa4e0243ec48b03ca121a438ca87150219045e4486da2c2183c153866690b311fc8a048538bf61692428d3eb0d1a4652426c30d2129210e29691ba860f1a6418342a5854a0ab42d984850c7520ee3558e40905f1474361482d92fe15545a748278d2e3dd23f6c7ed155a18244e648238d4e17fc35f481394f2269a3fbc9810bfe24923f6c5ff13891f3e4c6851d13091f2601a80250289049e09388d88f832c8c2ab89728f7739fc7338e791c96209c6a447b99e262cd2162c2c9058a3b5a3d1cb8524ca269a06ec11f19b101de187852d00ee106406e87a108320374348807703ea4a823d0c13b028600e231ec1c10c791e760e093968c9f03fc327423f81fe08fa29fc5530a7d1e2e1bd8f628f13024c9f0478381f24f4a3c0c595105d00762ca801c8edf155c8bc476b839637f23b0c25723ed1d7e24d92a284bf1a0412f4545892a151238ac09d0e291d7607793be8eb300f49ec47578a024e523aac1a127191cfe0478dd68e7b01c49ae47238d36458a38fc69b0f151c6e1be93408e331a745a14701893241ca339c69b0ce51bbe0e188e88923124478646eb8c822342372c63f259d19f63218d3e87b718841ed46598c06285232ac0a91d4d19361bc92aa8c8f017c7c6463d81e250ba312c1c9279917b62a48f488bd70b6c31991668bd317a421587548bd33c5c21b84451b39097e343868f04bd0b7616e824c8bcf14b48cc452b8a561a248b445e58c0e1ac42048579046a171a2efc6191b5517663598ef1251a20fc16f8d3a8b9714b48db42b587020ad22d8c2450415169e7a584868b4715e4965458b88d6121a239c601046a3bca224c40100ba122a079c25101e5110e31f864314a11106594813312f110d61f9919e885b0184962441b8506082a20bd031237d105635584138d2e403a208c04907c64ee4051440f8c86085c401878f281e168a1e9c0e10d1a4ea21e8cf79004d0f2e855863a875b3aa475f83231ca90e3601b926a8373077c0dc84b1032a15aa1a3c49510590d060e181e683730df40dc43378af21ab433e432d8c7e169a06fc58301c2031492981fb00b60a8c06f432b8ba6429a176c3f30b690bae2fb86a71ff10ba61e8841885b300cc01b915308010b5e02e90ec856b0d541d742b18c3645ba14ed38b20021da214ad3b51f724302139c49d23d1098e3ee86710b41098608b819c84bf0f4420e425593de18145b0424f8c860a52123c63b090a0ad2121c21503de0c6a120c59101c108ee7b284131cd108e613e8c62840b18648d680632219080e328937c8403195487b41f587f613f20f8c65123e907be91a85a483c3085450541cd9a4e0dba0dfc379075d03467a7863680eb01d4068418d852642a418a41558e4604d20a9c60513fd0546106919482934bb45dc414783be15a2090c27d0c75042e01c85910506038623f863a81bf02d406a8f6b0509032605783fb0919021e79a82fc80db3fd479a901680cb03f4323402787020ec200ac0ff2241004602e87a2801f004418e80151b6e009c6d7800f00da037c7d58db51a1a3a5a008c06500da)) (q (ReplayFast.packedGroup 6 0xed440b44ab876a09542fa866710c6197c40b84ab125124ae02d8d3e92530bb41f98ff50911248679d8aa0876b0ed48448254876b2d4c1da491d9aea2bba45bc8b7148218fc52148b78c82190c5854443888622dc59d47f780be00e238cc6411795141e29691b2876b095445a8255076a141c38c86051282155c52f943f14e91c6648e8557136a50fc4db450784aa1c6430285070fee145479388370f1e47bc4ab85571572149456847f78bea21b42ba8b4b16ed141e03189650aae15542838b0318ba2bfa38cc2550e321fdc49585570aaa27d45068c5d14111fde12a87f70a2a438c48f8557138e14944e547f78bea15d44368791925227ca38cc25500c617d449085570a0e275c292886c876b095438c8a33076a1e4435587f70c0a25044968515229e2394094884314bd24b62ba8a748fef26ec4dc43b58c82190c1da8a1704223cec28a857517691c6638c87910d5609542fa87ed1fc214542ba886d02a51e460318a410c0a26ba38cc2550d2e17d43f687dd1ef61c6428a857510da1fdc3c8860510af47bc568479193a2215c1808791125604cc4fa47f7876a1fdc283486d87e23bec8db886c8e33018c7f086ab0e3227823fbc6d300c61fdc30293d5152627144b247f79382358c4ec471980c618149ea871915251fb6369903f18b5141e031918115e10ed60318b0b0c0a277212ac507076a0952283c9f10a0e1fb43fb89f68fdb141c3f647f793ce4c6c49689810bfe274c28387f6930324b44f3850713024c6c9d349e7925a141c4f34b558aae04cc278492d925a27c692b8254925b141c3f6850713ee141c03186090bfa14744ed86ab0d8220dc3c7937512591fde6d387f693cf279c5aa45078bea0954283825522c208345f68d8d168e18244f84bed9aaa14745f64d5584aa458410680631aaa18249824d5580c635544f04d8d80c635f65608f3b15e928b656f8641145924a62ab89289aef155c4d049f18a3627c26bac55712c5355679d89d096db146c28e8b6c93a7018c4e94d4987f216d26a1c3ed0b5907fe90781fe93ff160494683c524d525564aa8ab693d30fcc247490f87f216b2436cf6508c10926072916683ff092416882ae829327fc4f94063829217d412281490bea018c32f890f0cce07fc17e88b524e2160c21a41ff8bea05240ff80628caf301c3d0935a854f157c2b84063829217d403182458d42197c33382450cae12ac431916f054e1b8232bd10509150916350886d0dc1018e0a4925713d245847d3890722c2018c2c086b70d4241f42fa926b1852091432f8667111a2d0c32886571fea3fea068d20f01a12c8e5958519164534fe05a8ff5266107fe21a86870d1a0fcc88682ed116a1a849b5865f10c607fc2578e429a5b283c32f4d27970e4e9c4d44d19981a0ec2686c68f1a1934461fc91b927d5343695e85ae876b41f42fa934d07f20ed42d68d098b0e1e82682c2d1279d27a6996930091af483c90082ae902f205c50d85ff178d205e2fb8605143d196632c88d70cb2205c4f449bb8c7e26ea680c0d3257133ee1f8846099f304bc5d5414984aa42240a44cf7a74e269a670c6510cbd3366845834a996b27f43028b8482a7054c4f9860516ed054e831851902a532ce1cc839b01d532c61a5834f0732447a654cb9b0c0a281a653c3c524c1328e1228ca309f613e41f587a09947134460387a107f613fa64dc56903b2154263ac48b0a9602a459a49cd855e273415942d7890e0b5c245425584aa182463a4c8781723f0a63ac603143528ce5198ade98d74cd427d49558aae2552631c3090726404c47f41bf872606fa62fc5571e29265e2ab8553132d317629291b6861b0c349a84c5b8da62f2a5a5c55713350a6e1bd9368835706ac14d4b4196962d0262ccbed168d315e31f936c913b4ec444e4c0198024502238c30903ba0764238835298ab40341a94b5d85f6198a40bc5ff16b92006400881725a5313e9198129238129461eb905703091d9e1c190228453084c69982e710161d9c114402b805629424cfc02b133d2d0e0158b42966b00ac59a41278056049a323c02b0c8d1e8601587a08c9b00ac32648d9805623621e5c02b07950b6601582d887a300ac1e8420180560802008c02b0021310e015939c987f00aca134c378056508a617c02b22fd2d660158b588e3700ac38d439580560e52614c02b21dd308e01592e4984300ac95048e18056238260fc02b20f5306601591e0982f00ac83c4c13805643f2606c02b1ef130260158f4681d700ac0754039805600e2603c02b1e49300e3218217138930067a585f297e30e047c24be9842a15e418091891ddd295e299857483770e0c059935f037611ac92a49eb8c8618fc52b48d78c0a17dc4f546738daa1b4c46b8b5116ce19cc478c6a111e21a245f448f1805611fc2c1863b05064ea45ff8f6b06ca0ff41f694228ce71b4c5b386d516a2235c339878b899e3dac1f583fb021519ce0158b610da62d9c36a8b5111ae2d1c23f878b0d061a34348863b255e04841418a59166a19cc0cc8bfd040119ce36a8b510da62d9c23f88f117e219cc4c283d71562494c099821700b2016c60f48f186be1b823c5c6d316ce1b545a8847f168e2d8446b918d27521f8c0cd898517fe1e2c7b589ef044a2ac437188f10266307a5ffc02b2752066c8c6847f06d60f2c31c90fd17fb) (q (ReplayFast.packedGroup 6 0xe2635581530d7e20dc40c89f30f010c9e355884714aa013c35f8837103246942bd863f106a1e643c786d3060248cc1079149030a27d49d587710992132c85e421d82820dec99989f70f41052e1c4814b064d07ce46993bb0d56054c35f88370f1e07cc53a8857141907ce355863f0af6076c798412b8da618fc20a4111822218b436986ab02a61afc41b878f21c204ac10e864103e638844a591ef12450876514893926ea2922095d3bb025507ce41e8811106e1e3c3558a9b16424754106916105da07ca096d3af08c5044610e862d02a61aac35f883710061e3c0968443022211c45468a9a88e31de450444438da61aac35f88370f1e04b422189b10c7e1bb437884e70e4504b6551897526ea2c92088c28708461aac35f88371032200c41a86d30d2e15ec8d289b125860f5c02784430222252c54e88a5153604b425f83dd090e1bd423583050fbe138437482c722ed044635589b10d7e20dc40192c3009e20648d2857b0c7e20d43cc86d30d2e0c041078415275620ac3ee84dd022213247b644438fc238d44a58a9d143a2a6a1edc37b13ed0876095862d02a6087435586bf106e1fd429486d307b604a492684fb09fe12f41eb89b1165a2a8c58e8b2f12ae146c8bd81850c46131c2b643db8d561afc41b878f0da61a5c26692330c7e26c44a5881f07ae15548d98a9e843b1aac0a986bf106e1e3c3698697108604a410e84cd088626c440f923307ae252c2838555153d08761bd86ab0d7e20dc3c785290252050c26689b1149a0f5c180850709f2229c4fb8c0683e72c545938a3313c504ae1ed862d02a62c6c4c0821d0f821aac35e88350fd620f440888370fc204ac54e8a9915361ee47b4412b8b2a1aac35e88350fd620f440888370f1e1b4c34b923323aa207c106804b0c824584238937502562c5459088c9164e15f420481f3136d11c64b5896f12da0c844bb421d9302054c3558b1b0d7a20f4408821d153a2a641fc8907154a28cc4e1421d82a61aac58d86bd08e220da0f9c5c7099208d48ff81f30ea608724c0c1530d562c6c35e883716662a840a98b1b13022cf21edc62d285a18b4355815307b62c8c35e883716671f045998b0b8da61a5c87a43db8a5a172c7d28efb09a23d241ed49f7861e09e41ba835104c118b692b862c93cb0d7474d47b987ae0c844838aa48c5b1ee40a9862d13ee422435584db0ef227924fbc12913ed2a366c38a9893ef1aac0a986bf106e1e3c4fb92330dda2a8c28c801c93ef1aac3c7881924662a8c54e851913e51ee60a9862d21121ee49dd87788f731aac3dc89e5a3821af441b88030f1e2792490c02102bd1ee63558129028235e454d462da4ae24840a986ab16461af441b881910062ccc3dc857b244a4b0c1eb820d0c5a0072490c92125922c6a490c9f7028250a4106892093ef054c35586bd106e20643c7880316661ee42bd922525860f5c106862d13ed2756546942513a9292e3698412931f263c2aa8b8c8ddb2a7452589b5165913369198aa280371aac35f88370f1e48cc86b804b106a1e6418093ab10321b4c34b863f0af646944d8820f1616388420a882b283a15541de86ed003613343db851b07c52c2e02586bf106e206436986970af646944d8820f105604441de90bb218127c635f8837103218fc2bd89b113e23cc253fc21f0b65293635f88370da61a5c2bd89b110560f5c5264a17942e47bc53f4aff970227044fc4a9587da4c2a4e0c21523a926be4ec89af27e22702528c1c12185293625e923894873d244824a338afa28ca520c20d285128ce11a84090b8d11c63c791d508e248ca176c61b05d9282635586bd106e200c961863f106a1b4c180821522f613744f149e59412279452791ef1545282696186dd8dba19841098a2893ef2a848eb8a4c93eb18fc79388350da61aac18084dd22911dc68eb853a8de32c9452491d7153514ee02791a50af61b4c35583012466083c0c293ab077a044437886ed0ee2133429d84e10fbe0b1c13749f38c7e27ca190c4bf0d560c824f9c8470af629544f8c20d07ae18b2289c0ff25110c862be8ef90812171c190851293cf2be49f88a3c88e30834094942887370e6c238444b8cb2112a16cc1011fc900be01782d88ab7125c2ad434781ee0d1a27ac37b17f50f261e484f4867b16146a140dd867a03724f0c4d125d503ce15e80f284c71a64131473189261cc24e9c06923b1271604b8c3e8bb318442ec43378d320cda16cc02305b103f607e8de8802b071c00a455b838e156a4ddd441186d26e61658d52936f1a748c44767a54e2d62316c7670c5a4d7a4dac3010dd5260636188370f1e200c369857b14a2489226ec6970af626c426e86f492bf316428d851d16e1255e4ba8555165d20165c48e2113551f765908e2112dd168634b87dd0826201433586a90d56168457c41bb87ae06ea494c95f0a3225821f4d1fd15e10ed61808b5484ab05fc08a817c82a7054c12a85f50a5a21b20a9c25502a60ed495483f507d235442fa936b00c641f41c18c21120a17b44944153876a17d4122815290270664409854f0d224cba409c1990aa11fb605c86e082a7095484487ed00c62d240a986c1106e204c65a8ca9274e388437d859915b524b6482854e92534cbc8da46959bca4f7ca1a8e6489571aac54a43b5876a12ac12a85f505da1a547be8434876b) (ReplayFast.packedGroup 6 0x2294a1843cb807212041e548a78af21712423cd7716f911c62388557108d154e2a985570aaa296a452c68d26ad04b609684868aa724ec2a9893c913b0dd43ef826090c3356c21d8e2690af0fc424748478aa62662406c36f073a1f7e1b781d706e91f7628b898a8f83462c67e47b981d242da3c0c6d516e91de634c91188ee311f431d4753a55a1532391c2d124dd1c068d89275231d1bc601a84008ddb19449f2889d1cd119de12989b88b7f194460045bd8cee35c22ddc5bb0b7a16fc78545bb9dc616ec77646c79e96143233bc42f1dc518c631b8639013a2f52316d01123ba0ec2311c6231b1235b412b8ebc8c473b743188eac8bab35b42178ecc8b970184200407d857a01f2115c5ab04550b0e16182cb1b0101f607c825705de412403e42e98baa0ba22d0c03f007a003a2cbc0f703d11436286929e8b1711142158d8e8a771844922450d9b5a3c62271cf0b1dda16fc78744e19aca3c446b044dd901a1afa265d429287a0fe499c848f00b600aca0f80b501ae120c7b74471931a15545ba444392b6155456743e987d2254c2a9894e87d3155c2aa8ab48607256c2ab8ac08357265c5b985551311054636d902105ce08440d5401b82a2006c588415187d2054400d838902a6006c369815107d2138c3208303126e28ec5138c5f14790c0e870830287d3495c1814151a77605421c4caf50aae25a2181c30309950cb69f889368607006c0a98303088620dc401847125850c0e19686db0da6006c0a9838907d20c0c35484e11c722bb49d3896086070e24196801b02a60fa4143857b0db61b4c35f89b11e6220dc41a83d7009e20644ea855707ba13744a488610606162c0f943e9969227c21c4cb4902a6054429489b107ae13e48d984d1263215b2196c15300360e24369832d09c618fc549896515e20fa447244e38826138471f432d82a6006c0a883890da60cb45498af915e20fa47fb87230252470445b432d8da618fc209908906591386354866f125238e49fa8aec865b1aa434b8ae5065a2bb21c4c01b02a6054429486d3071218fc265c01b16190e2620986a9151e209c09484cb09fd0546271815100360e24286851507f213848d989630aaa2bf21c4c4e302a2006c1c4850da4ae24721c4c15300361b0c1fc838916a613bc1068a9112c62e9c2aa812923422bf2277d43d2852465409d8143185d0e26a1e83f9106e1e3ca0f83890f4204a42c29195041a0c6c54844e382a21b6c00d8b0315224fb44eb44e1a5922b9a0a8c15109c2006c5778a9115ee317c92b896282a3006c27081510a2a2b9c30d8d1082a3006c270943d07f21b4c0a98e3f0c822a4451f941f071204a409d8143174e30bc0a8438987121432270c01b0da6054c581863f251e104a265c3d70b4111c69ea89ae88871afc35489e71c71006e265925700362b7c18081530d56110c72081290996435c10694290d7e20dc3c789ab026611c2266c92f026627e2265c6ab02a61afc41b878f0886006c56f90d70996133427089a526ea4eec5c044e18602054c3558e4102521afc41b878f0d2e4fc44a1937514c214a4926935b09fe29c496684bd07ae155441585970b4113360a986ab0d7e20dc3c78781142d132e00d844315be2ed40a993f114ed098e35f88371072200c1314443a1c2006c56f830108861aac0a986bf1c8220dc3c788d3099604cc57f44cb934a1aac0a986bf106e1e3c56f89c1125d132669b82b6898f19dc277444380361aac0a986bf106e1e3c6278ade874b50a41fc941f0713088401543278166123c8e085751aa20f1c21641bba44e08c409481ba864334dc6b841f3a34a13843ef82c72399012e5d285551335006e00d804b03e64c6c28a814b20a2344430d8aaa83e7012c00d815321ae083428a885105da257a025c01b00960c8426386ab02a61afc41b87e121c2110c0f9890707ae256c56086c7159507ce35581530d7e20f440888370da60e241938e210c8207cc517438995760e241d2857d0b8d131e0a990d7041a0c04190801b00961aac35f88370f1e45848708d271df211c49d384bf132511c653291ef13f9110e21a82ed0b0e3f5c4f443a5938e08d455d438995662aa42048aba864f0c9c4a64321a4ae006a0f9c6ab02a61afc41a87eb107a20443208a2d146a0c8451541859a6e44e415b404ba776012c00d86ab02a61afc41e881124ae07cc566818515850c9e4a889591466247a0f9c6d30d56104c32086a122be28c20c2c3f9120e172c5558ad31466272a025c15300361aac35f88370f1e48cc0948a4121ad006e0a981f30096006c474414ba32e2ada00dc01b02574bbc844811196da2d02025c1f30222054c095814b00962b6c35586bf106e18fc36986ab21122b04710925d1299012e0a984710d561afc41b878f2466435c02588350f320c049d588190da618fc2bd8a55234a0c9c4da820f13ea45240c2941d0aaa06a429d84c9074a1ba41c3876d0f9a09bc96984e30fbd052e0a5838915b5052e35d812b0d56054c35f88370f1e48cc094908906fa06dc0de91c513c904ae0f981530886052c4aa812b15a1052e22181f30222054c0a5847199ee2e120a5d0d70d561afc41b878f246620d43cc8301275620f440c8a55234a0c9c7a289b513ea2c2c0d4853b14ba0e9c0a582e306f61c0462b444387122b4435581530d7e20dc3c78c4f16a5)))) (q (q (ReplayFast.packedGroup 6 0x298c0998944882b214c80e8ed28827085489344059db6347a1cbc643072d0e0628b838087a312fc28b8808872f085c3bc4381897e1ab438f40e1a31a4abc07093a91a0207644cf42f7904e23c2153c2a713d50bae2ca86dc832334dc4ce808a806334dc247401f803e00c42009358815f0394073865a815702ac0f98595027202cc1c19299015e40ea09cc0b91e6d02ae055801d0b2a006c2fa8ce1102d02ae00e801b03e6165417585712776422483e837d1f1604e40c882f70d0a1a0417d80ab07010e5602b840087034cbc10040af815e3aaa17bc48b091e06f423e85ca836f1b1c243417b86fa3cb40bd4139832604e40db4149980e2f6a013c14927da052a00ec1f3003a02cc9e582f720960dac928401d803a07cc0138b5285f7216c31b82830071064609f92d482f711fc3f1402783e63dcca188381004e0e5c0bd80d701560bec0848c2302da06f20bdc39728620e541008634804f0e043708685004e4de417d81911ee650c4100863507a100760f9857102f60072153c8b7245105ee059904b037245aa00ec1f30aea14542ca801d0aea15c491883810d761b84342932f21120a9c848856b04024fa40bd42a7a2e60a9a1eec0371e010bd617a871a875f1bdc096432d8c8624e2153d2590d060de45ff83ae8437085c4db41f383e6006c1538651230a086a153c21b0bee0a9c181d08917790a9e10d85f70c062d9211cc37b04fa101411c858f012e02c461087670f722632131c2390cd202c4610421b83e6006c10d837b04fa457c58b86851019095613e880c843707cc00d82550436098c53d82a726561e2a131c1f304aa086c00d83031ed60f5c53d864312ee35dc13142f585061d9a12ac6ab137238e210dc1f30036086c83e878b04aa1a6435f82a7106e20d451c8a45150a29cc3c79233060215e436a81290cd61bd2153c6bf27e220dc22182f484ab19449f282a70cc5086e0f9801b0d76165410d8255060711c435f88370f1e0bd4532894714a628e217ad3f1132a1b54567425583e226d210dc1f30036095410d86510b124f9433192af054f11e499d42558aea14545588985274e2d1a10dc1f30036086c23886bf106e09544ac851d04df2654532425584aa28e453293a7128d095632193f123462b0210dc6bb0b2a26d20f9c1f3041f054c30286030b2a27bc0f8881683e7083c947820f03e60a9c10d857b0da626c41eb86bf106e1e3c34c905710560c04583421b95ae083e0f986a322be0c0c0f982a71c7218fc36989b108260f5c2218529236507ce153832d05ea13340f9857b0c7e1b4c57786ab1e721e4420a41f3850e15ec31f86d30d32095435583010d7e3cc44d88837106a086c10783dd103220ac3cc91a5098213149d586e903e61db43e6846d0196127c137862884ab18fc369891d04aa258a17ac32d054e18fc36982f5099b0a9c369863f065a2a44355895508250cb619684e7054e2bd496889fc865b139c153832d12d215ec355863f0b2a461c798432d865a1332273cac1054e38e427385570c7e292a273c94f24ba42244a644cd87121f3a196c6ab0c7e1b4c20a8d7909ce26c217ac2f527e228fc18093f514b90bd619683010dd624fa153c2f50d463d7415342f5854e23a417a8b110d56435c6bc8215099923a61538adf05eb379c1bf86e10d0a1a0417a4303937246f486b42a79e360a9c175cad727e229ea153c303054e2c44175894314c2155c8d7866c85d71aac207883711d10a9e153847105d6251c532898b21122962175c40f106e0bac3e786ab11d34c6c35e47cf95ea262c8448aea85d7103c41b821712d21aac18086bd05d61f3c0f889a8860738e451c864311d22b0418186bd106e468c8448ab0854f0de4370868320fa0a9ca108bff1a3126e69f88a4489eb1eb47ca412188fe048427a868d17fd0bd613e916d142a0bd41ca49b794de155449f49b588fe3dac446895b0c3d25fe1ef894a88370c3c20d4935861219a2335c4bd26b519a68b68f990809167e099831b0b3e393a14dc3850535098e34b82630cd619a490848f1926a484a413d1bd242519d641386690cea39023b8ce5911e1168e2fd85a28837164420d458d84ae25fa185c58d0615163e2c78770935f13445b149a5819e31d24cdc05917450a962c182a48f4b03fc3d2473187761cc24cbc69d17d107260e48bc892ff12544bf406da82201b24c6c1051389262e28e866c93132fd465f825d191106fe1aa81be93034cbc2b44977a7e22b024bacd6908523b0a4b7d2e91091153e04c809d0a9d0c36343830d185d25b607a8a7892cb1a843498d0909f523fe5c98b56888311045534349a38623fc907834892c325845ad46959a521f122d8c1a51bb6344c94d8694869340341a4430b861616c2471c8e30ad1258628d8b9692b711642ba466d826619b472986bc84ab04cc413417f88ba11640bf82550dc5029607a80a4848f0dec13e824692b31e0428e867292af315493f4953a2724b74a254927897e249a4a8d329205d252e28e8230929317d48b78152927724ec5db493da36249d431c493ba24e2efa400c8012585199630b8664824f1a3c093493984261de2265d19d099524de80c8b78925305245084473881211ca491cc0726b5247e2fa910d02a5239601180b4831f01040c748c9a61a02d245bc6db0c7e190c7698a6a914b0274067887c8903) (ReplayFast.packedGroup 6 0x1bfc383870b0fb610e407680d307b2028c2598e310926257a0eac8b31c6101ce006843901da034c0818dfb1d2601cc77081d5033e069c0d18e311cf622cc130862f9dca14e424984f5119d07560818dfb00e63b8421c80ed1b0a4364389407383aa01cc77141d5892a3a4c0818dfb005a3b9c0068439047e1f543e98ff10f961c2c1ec8e3103aa002420585eb8a0a0ba60b08e5683ab040c6fd81d51d2508ae1308e7a83ab18bc115402d85d207546fd802d12b23b8a174c1d51bf600b41748ee287cb37ec174cd71092a26c2115c0ed01a60f64051875f12e907560168ee3087203b408181051ae23b641078ee100ba07540c7807f0f0600fc7758e3108b213dc056822a83ab00b40ea8ee284e70e141d080fd0766231a107c1031ae23b8c21c80ed008601fc0eac7070fb612544ce40a78cc21c1a016c00d0872035c64b8d411dc200b477580a71bf6040c0828d711b063b648a1870503aa205477293af0b6e182c107860c814f00346a088ee81074e8c772402d88a60ba4873400d9dd20034771802d1bf63a4c047806f08721e940418497136e35c40838ed9057e0aec76f8ed7133a1f4c3e5870b014e3b941e082730ec1029e07680d50c6634547549167050e0dac4da80a6844f10e411340839dda020c76c8107136e35c2113cfff0eb9020e047806f08720b043d28e92805b0034771806f1dd210e40828ed91d26020c7728095005a3bb416087a4805b3b941e08e93020a3b640818d7100de3ba421c8645005a089c770402d892e010c38d8e0b0faa1f4c016891304ba1ecc3e582bb07ca200488b42279dca025474981051db201bc21c82270b823b5a113c05d020a040c06a85eb031e0a8c8b382270b56472a0c7cd711a9a063c7544083810617ae38387db0bd5020e24b843901da020c25c45eb8872125c4ca40839d26040c6b8843901da26340828ed905763b5c1608eed0206020c6b8400d9dd2125c00687591dca1fdc6fd8103020a35c476c82c1057625dc7768ed70faa3ffc041c0ad090a17ac7708d4d01051fde774849708721fdc38687131ffe1f6c4bb8ed9020e253a3fbcee9001a1d6477283cd019e26dc6b881071db23a4c16082bb1dda3b5c3198f651a2a0f647548e3127ce07ec3fb49b7892e26c621c80ed222626c24dac1a31cf526c621c875c8eb3125c21c899d0faa1f4c7ff87b30f961d6476c8105020e253c6fd475988720afc16082bb1dbe3bb476b89b11bf626d477080bd0eb201cc6b849b5919e14f43b0c36b1cf51d663b08758936310e40818d7113621e0c77549b19dda10e42fa80bd1dc2010c04183bb222e0f9412e8800933b10e44cac0ed096500367748497001a37ec08181051db225dc6b88e93087203b44c6c0690faa1f447ff8015000601fa4bbc43925bd0036749808f1dd2125c21c80d512ee1eb400a8069000200346b881071db22634772896d08de0a1c147828b0c423aa48b38ed6931b01a46b880891e9525de21c80ed1f2910e606b842308723b9c21b842b1dc2433477149759c62257e4598ee48873035c4af89751dd610e44bb497592be108c3bc895f01ae3bb44ba8977a2b23b824bac49901da10ec6b881031bf63a4c95a895492bf16f44af8ee292cb05a472b495f820637ec4acce9312aa1c4c3ed849501da12da4aac3d902de38c2459c19f034639ec08b88b2929f1d746b848dd8fa2240a276c49501f612cc3ea8ff11ffe13b2423cc350dc11fb646e88470fda0a1c4a647a98f5234ca4a1d24b1a6524fe03193f08fdb24fc5e1893f14f6250c4a788470706255410687ed2531255636d8f2f15ad253e5e18063108e495c0558bb8929b05ec5a949458d6a2cda4a1c84724ae2ee249fc69f0dc2211c1c18a7a8d3715449418b348d3311e424543a98d360ea21e5c19b0795131e3f384c68b830aec3d245218ba60b7c90044e78a02109c3ab87bf0fe21482071c69909cd006625185c10e3a038c00c800716de103249cc093220d24766cb842f1e1523c63a487370226061c325c5390ac1110e2218a3687270b34252864b24d10d261c98355069123a64de88e915b2488c51b48e994322b64540471998b638fc38c8a828bab175427d42478b06091c06240e98b021844359926b1a7603a416f84191de122de8f782e72015167e3f0878f1c42155c2cf487f885e21fa2eac4d30d1a13fc1fd82fa84431754222842b1ad5087e110821f007121fe2d0807e904f30841bb480d90ba0dda404c0f701091f3e07f84b88baf34c42eb87228de301bc04a849b1fe503ce0f680f304a25012330c7db0de10bae17586611546084452747cd9b22364c29e8d4a8ddb183c37647679e963ea424342e186f6160c43f827d1cba163c3b38c2105c209523c8c69d1a491e2e2fd85790b8d1de62e891f28edb257c9a5471b8926212a378c425281912863948fcb0a161284a27838a8dd30cac33146dd80421bc2363c6b50d9d19ae20e8f048c6b25d476046299c320c6a1e4c4f30792118a301c6330cb517de30b85ee8bcf107c8f9923e86df483c98a836e8b0f161c53f43ff8d1a0ffc603457b88fe472a1e7d0e7275e10741e7854a87df186c9b985e7269a342212fc4cf236631ac1f78c2912c907e612f8fa90b5903460fc80d08a53269c56d81331709139e34d869d15711336100865e893f28942fd8bce86930d2435b8c628887)) (q (ReplayFast.packedGroup 6 0x16ec16a806c81bb35c402384230ace076477280dd1ffe1d740428dfb1b0636540d78ff481bb41f400087d50de20ae407584b11fca3bb2067c1651cae3a4c0b78d71068e142c7748495080603fc0238c9519323b842328043168a0ee489f85f50dfa1bfc7ff8729019e39ec2b38486819f0d1c284850f038601a407f809102263f3c37383050afe20ac3a8879b18d20c92045c0ff09421d1c1a0405380da365201ec03d2211011e749808b02de35c40238ee100a63b845a287070fb603dca068ee31e96020a045cee700ee2cfc0238ee10002022c11185610a7235c45a286fd0f5a233c77284a9231615a2045cee90d763b9c0238ee10002139c7c08ee3083a107c367802501ce1ad40458cfc808f000403080cf1dc6037477381191dd21404023411981ba01dc7738b3f019e3b8c2158b4d0bd61b1c3e040dd80ee3a4c0b28e5702de35c407b8537019e3b8c2de8495068e142c77480dd0b960f1ca248ee50a7213d43af40dd8a6e18648d58527096214ec4314047969a10cc02340cf80c201dc64b9029019e1b8c7d485811a521acc59f91828007046c08c83c5192e000a067c07700c2495c814407780ee0374067817c80e72d1438387db0e3601ca067c0cf0002088a06ec0771dce0374222814182c235c206ec077019e037477181b902823d2c0c741b9a1be46cc7af418f9dca3ba48be8b4f201a3c2206ec0771dce10ac5ad80cf80ee3b9c06783f11dc2063c77184630bd603720c7c4571ae22d1438387db0e363b949d785d11dda126442540dd80ee0fc477080cf08463b9c26d818f1dc6115c6b88b4501ba1c0a0c7c3f11dc2108c03b8ee709b615143df80dd8fe2147a067c07719f601dc1f891b3019e3e94344823b090d033e9d78efa8143125c5b540778a5a13dc770805309b605bc6b88043168a1bfc3d8890b07c63b8c1dd80739e963b92029c43b02de35c2023c08b1ae100b664b86e080231254003c0f50021000e7a9841c8003001c6fd81031ae2041476c80011dd23a4c21c802d00063b5a016c06901261702001c0071bf6040c6b88069020a3b640008ee91d26071c24b80030d1e1a2c34880ed192e17741b38e7b1dbe02441d08fc4800f00047748e93038e125c21c80ed09661f5c3a681e7005a38c4749800701a6067c0d1822a805b00047748e93092e10e40768045034e004697080a2800f000400186910a9a0004774849700060da476f836d03a63b5c0038dfb020604146b88ed91d261e241d0874d0b2d001e00183691dbe0db476b80011dd2074c24b80ed000e3b640838d7100d2089c6e8400780060da476f80011dd2074c0768e93000e426a006c7fb0fae12e2003c0011dd210e44b74001800603b4749804700023b840068d71168a1c0c3a681e7212200446fd8e93005a39ec0d08e31000604640008ee1001a083c6b88b450dfa1eb40038539119e3b941e6883300ee46ca016c0011dc200346b88b450dfa1eb4003800301a6048c0ce8d7300e500460008ee1001a35c45a286fd0f5a001c749800301a6068c0ea8e7b1dca048c0ce8539119d003600380011d26000c06981031bf600340d181a71cf638c4091819d00a605140b791b2801b000477081031bf6000c74980471b0a1c2439a800d01ba0da48488e57155a39ea006c107000e10e40448010800f3e7c000c0031d26011c21c80ed001a35c4083810300ae3b646fd808f00023b9c6a0845b1dc601bc24a8007019e05bc71881b5008a00b4050870904e61ffc76f82c103723bb2067ce93001a35c402b81031bf60004773800708b6041c0018439002203741b48e571cf641144aa40119db23a4c76f83b320d9001e0cf81a3034e39ec71884f71cf900060068d71020637ec0838ed900063a4c023843901da034c00881a303aa39ec772802d092625b41b68001000e21a476b4011801a35c40018e93008e4ed43a787db019e00441e2811f847e3b8a067ce930006011c9da87490e1600346b881031bf603b40514047838a070c76f80dd1cad00460818dfb00061a2c34880cf192e011c0228ea91c62046439e400d9d26035c0698079023e395c0e180111dce063c77183c50832113c00687030e0e1d343ed8da503fa3b940ea84851bf507560d381d483fb124c4ce418f8a0a0d1a008ce93023e395c0e1807900d2000c0768d411dc612541f2810500ba3b640c78fff11223b5c10381fd012a02447728e7b024600420fec00300f23a4c6a08ee307ca041476c8069023e395c0e1849501da01740c78fff11223b5c13083671dbd063e03c8003031e00340fe91d084c301e47498d411dc60f940828ed9092a047c72b81c300d20e8407e87470b2d047e00180d3023e0c240af40738a7201ca016c0030d1e1a2c3488c97051600b2039c8cf1dc900b62ee8ed6801b35c421c875d101237ec0828d828007182c771849504c237ec0168ee700e635c474981051db2003421c80d70c1a1da400186611dbe15d40a3466180d203f446e460d8c163b8c24a802d1dce01cc6b887070fb6240a305c6611dc201cc6b882611bf63a4c0828ed9001a10e406b83c521d210642db844f1dd6360c3c187050f0e2054422860b0c1a3b7c031801d0c4d198601680731ae209846fd81051db2003421c83d7041e2d1438387db05b21c6c7768ee5079a3d2c87485d108d1098674980731ae200f400684390ed2) (q (ReplayFast.packedGroup 6 0x2d40cf80d91d2503760018e311dce1394026843700a2016c6b88ea9168a1bfc3d8872107ce40f409b40d9800638c477380111cf6043c0e082948023032c6fd809d0002004477484a903b203ac06c819f1ae600cc0108035024602d42f6916d04ea0dec60982d304ee273206ccee7019637ec2428ee1000638c4272804d01b2395c2898e9281b3004477480cb1bf64e2498980cb1bf6004477493891d2606c408e84a9090a3b840ec8001013a03ac773805101b217b414082f5182618c206cc437000638c4272804d076e0f341f18ee3019f1ecc00bc7d5047d004677380171d26071c07f81e70e9e1f6c0088848802f032c6fd801700a23b9c24b809d000638c4000819f090a3b8402684e5086e033c25987d51fe21ecc3f7875707c60f9c2918ee3076e07cc2538421185232c2067c0ff1d25032e0018e310143001c7494047800638c4003c1a7000d011625680031c6215ac04581d90e9239ec74987372159005e77380031c6235c401f80a0802310ac0ae8ee2800f03d40018e31008a001c77380111dc210dc2728d8508221c3400b8154802303d40018e31008a033c008815d0002011c0018e31008a0032008c0071dce000c71880451dc610ac0084007819603d40018e31008a001c77184551e96033e7728493256a028a003c0031c62011424a80cf1dc2109400340cf8196000422d944a8197000c71880451ae200346b88d7b1dc203d42de844702ba0f147758491256a47aa04cc5010a162594773408b800638c40ee81d91cae3a4c73d81a10681020e5a290530e3501ce256838e80a73b846b88b4500e61c1c23487db0e363b9430b93ae8007001400185748093010c3b4402d847e3a4a004c4851dca124c2118451089e35c477580fb007a1f543e88fff0ffe021415c80531775000e0248003005a385a001c0050092000c29284f70b4d000e00280490006121c2988f4a8007020c004805900920f1422686e31f52000c06c4083800200247658065992e433a024c001001205bc6b88ee3005a16f424a80fb00ca3b8427684b30b6e1f547ff81190eba4f446fd8ea91d9616ac1568f850c3d00b62988004801300246fd81b30059011e61e8d70807b12140414009800a067c0238ee1001235c4749803d0aea15c46a085bc80133a4c00280471dc201240b78ee7033e15cc03b8ee30856125417481c306821414004874680ef114486f4047808e01260788e92808f011c773816f033e35ec6b84047808e395c02481411cf610fc3ae87030e9a18f47494049808e395c0cf80771dc6109c024800d028101de7498099008e395c024819f0002028c387874d03ce071c0e28ee91dbe12b465991c4808f01240cf9129033e1d341a08e92802b052c56a400d8eba03bc7ed4005801a3b8400a8ee7008e108c749800508a205847718e570a0a12540e180090fa208fa004cfcb0e52102c00b814e800b3a4c07f80771dd2003477080151dce011c2118d71000a00246fd875d007a05f438381dd0fb622cc041400981fe000404b8ecb090a3b9404a849309661f543e98fff0f961da49e880091d5211bc7fa82a324923b6460986611dbd00166b88e93002a011c211819f007a37ec002817c807b03fc01e4005833e35c403b8ee9002a3b9c0238423035e39ec0e093b50e961d243a78fff0e6e1f6c3b48005030e14e47af811e80ef011c03b819f0116395c0b08d711d26108c4b7938a811701dc0cf80151dce011c21181d10a06022c6b880cb0e52053c74980050539022e03b819f001a3b84023842308a23b8c0458e9280ef01dc74940cb884603ec24b8f9480ef00540068ee1008e01dc72b842302fa114477184a119e501de023842302c235c4424805f838e03fc3ea87d7131a3ffc3a6875d010a4f442cb8dfb05ca3aa47fa8ed8801b005477380470846017c77484971d26003472b81611ae201965a287070fb6212a006c4970a06156c07f800c80bf3a4c1eb8015008e017c72b81dd02c2118c256856880bf03fc023842300ca017c73d811703b235cc317819c80bf03fc023842300be1f5425d405f80ca01dc00a8ee70c7a37ec0c080ff1b16017c6b88ff127263b8c25681471dbe0e8476c902722560dca03bc04701fe108c15440658386067c9da87490e1636146fd81af11e239ea02fc0ff008e108c8648b44802b011c211851502de05947498d711cae0194771844d08a63b847758b450dfa1eb403b8ee900be005473d4077968a1c1c3ed84971095017e256856703b233247724015968a1bfc3d886fd0e5241f40218ee3038601a407f8001192e325464c8091022618947e786b100ee00543ff8ee90932124c7768ee5182617841e68edf063e032c37381eb0072017c4398ea881970ef41df904e80ef2d1438387db01961f3a032ce9302ca395c0e1816f1ae201a407f8047084612541a3850b1dd2033c22c907d01ba39ec04881190e1a3fcc0328ed900ee443c6fd40658002019415f8eed18263b7a03bc16f1ae201a474981651cae070c07f8047068e142c77480cf08b2037473d8091092a108c08c8ff305721ce40898eeb07ae142428785350a2a01dc64a8c9900a6202437e8fcb0e523f3c0c78ea9008206e42428ee483731fb41e093c113a616e4182871f0dea4e944fd418f9fea067c8f341199dd6100c6b88ff11ffe1d7403f80851bf600246c18d95104a) (ReplayFast.packedGroup 6 0x1a241b0809b01ae041405486670cc600e416b82831cbd0196032848a80e72f5c5ef8a0117e9019634187e30aa2066c010869f013621f424380d501ae0414054866700ca4f9414180730071019633386630d460a1401b8e5f080100861bd80650042204c37080b900ee0adc15780ad133e198a03bc02106f61b84915806500ee0a8c245407781721a141bd923d05662e740568c130cc501ce468861e80a30d0c12c402180ca0dec2a4847700421b841bd868501724cbc93f8375183202b4028402180ca11ec23b8549013a0dec0198021062226ec99783751832305c05682b7245634aa032c54f024224141bd8f2d0a9501461bd82b3056e123c13c8c42809b2644204898280934c947e18c1e808f13040dd403d8d4e13742e2402da6e2365a00bc33d01d1004622685d8801727241098a2e80133484271400180023a4a001c4b1262100060238dfb0012000403483208003000407f80071dca12740e38095252e011c6fd80171dc2002400080ff000e3b9424e81c7005a395c01e8003194e3bb416082c71db23b5c11b819f10c9000e77180030b7a10ac0054003800e3b941e08fff1fe203fc0018e31158e00449818d70807b03fc0038ee50faa3d02016c0031c62043400b8ee1000203fc0038ee5093a071c25b87d50fae3f7c3a6814d263e0e2c0f4831d1dce3b8c1cf838722b21ee476f40178012011c6fd80071dca020c1904009800203fc0038ee5093a000c7188423002e3b8c0048ee1009a0eec04184b31ae21f5422a87b327063b9a004c0171dc6011c6fd8001038e001c772809508a235c40348008802f108c0238dfb000203fc0038ee5078200f4770802d1dce14045638ff1002d00f60038ee50782000407f849d010612cc6b887d500223fc4563402d8846011c6fd80ff08b6116408c80178faa00f2008c0990001002e0b48ee68003001c772849300223ba401680491dda005c76f81c51dd2001c7728095000638c4000800b1ae200fc07b876900ca1c0c162874d0116267a005c0491dda005c76f80111dd2000c00080ff00160144162899f03ba05e2005c0111dce3ba40018e3100d6002c0378e571dc601dc77084e500fd014677480491dda12c400b8edf038a001c7728095000638c400090070f0e011c6fd809700a201cc0cf81a1016a39ec14381d901d60b548518ed880e707140038ee5012a430a024c049008e37ea032c06900c901260088ee9005a005c76f82cd038a001c7728095000638c40248d7100d200fc07b80659f621da2024c0491dc2005c76f82cd1dd201dc771806f000e3b9404a80ff27ae1f6c01e4049802e3b7c16681c500223b9c0038ee5012a000c71884e5009235c4032806b0016395c3e38dfb00e601fe0038ee50776000c718804d07c61ebc3da87ad0e4a11b409a8539033e06848068e7a80cb001c772809500223b9c00b8edf038a0b340248d71000638c403280731bf603c4a01871680e7108c69b406580223b9c00b8edf01fe001c7728095038a0b341dd80031c6213940268ff30f660f8a024c069087e03dc7d88048802f004477380031c62005c7948d70802f011c6fd80111dce03fc77480031c6200b40328ee3002e3b840679384802f004477380011dd2011c6fd809718263bb401680ff00ca3b8c0038ee50782005c775845d00e5005e00b91c880e7011c03940179fe2005a032c001012e304c77681df000e3b94256807f01d6306415c82d31dae3b6416c87d90e621ff47708649078a1144879402d9dce108c21b842b1dc2437c77140119dd200b40328011008e01cc2de407f800e000448481df18324922039cd371bf50046774802d1dc6000c71880111ae200fc07b807f0e0e1f6c0038ee5093612d2008c01100ca0004a2540658022108c0038ee5005a3b8c1e0849b00de000c718800108b611646b88eeb01fe00fc03f907d02321bf439c8fcb081a16ec6098edf038a374476b899f03b242b473d405f814e2d12022cc9b0ac100b66a08011890e001e0018e311d2600440038dfa80233a4c0228ee9038e0114050819f1d2601147748497005a3b8c07f801100ca3d2c259845500be35c2022c02d1dc63a4c07f8011000638c47a580730846115473d8d710f3a14e402240a19d2603fc05d81e680e70764039402d9d2600b477080d91cf602440e080dd01de0284065809d00020ae407581df1dbe0b3416282bf1dda3b6431982a111ca0a12077c00301b2144206ec425092a01bc90340d9819602840ec838e814300b47708425092a3a4c07f8ee90176071c0f384b3033e1f5402f8ff1014235c2065c02d1dc2109424a8e9301fe000c71884a908ee3ba405d81c703ce12cc0cf81a10fa239ec250900d1cad02ee0168ee100221d2c7ff8b451ae2032c05d8ee2819700b4770874b1ffe2d146b88ff11dd2028604c854480cb00b47708423084a3d2c7714053884a12541c5850b0e661f0c87c402d800638c424280a11bf500460018e31019637ec77384851dc200446b88b450dfe1ec49c280531dc500460658dfb090a3b8477380031c62004477193850f661f540164011819637ec06c80b3000638c477384851dc21394026843709fe004473d810f00ca3aa406e90c112f61c9c22b87b71dd616741f340dd800638c40d08e9280cb032c6fd806501b3000c0658dfb090a13fc77080011c62004473d810f01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x20c014805107fa0fe454a907d005e0c2418e922b0d424964176925722c2008429c8477120a46c42f6848518a6218c2d489530d2600341af800306660d14659800101da01240308ed11ce23a346f786ef1ca901861298e2d13de0b2c48e40499b1e34e46a582c3092a0722006c31d104e423c3319291009200cc07686e30b62018419c81cb001a079c3a587490e9e3ffc39b87db0312019403f8d0b092a12da03fc0411c3643c46ea40659ce621fc6a3400d9a7a0c742d8807f001a16847318ed10122028a006c04100ca3a546f0842f001901fe6b38d591a5e3514166849903910196129893280c3000406c806125163a7c6ab86771d39018618e80611a3a352c0658d0680c338b40638e1a80a300a454a907d22c2121c2d9848f08ee24142f6868707364c3465980eb1a464184589402f80524584010802f0052495c8b08021010500be90786a107aa24142f68c5316260e640284029805e026c050847b120a17b46298065005201841848b1306860e64028869318a2173432f406180ca2414629806125f2199c39185e30cbd01862eb86e880530084014803b92e6286c541821115b500a6056802f01360284482847b0bda01946298477004201fc4528539017600a41848b13196603b403086670cbe218c08385db268a15a42ba803b1672059406c403b863a0cc48448171034a033c09380dd0076034c68b8e1f1102383a030c0ad01760084017809b00fe229401480a1120a11ec2f68b13091e11dc659806110ae19540454061805e026c010807f014211dc23d89050bda314c03280ad00522c4c05d88a5091e018465980ed06121cfc427861f0d6e20c419d8663227215a4768831d0aea10b40d280d9066234f4093803b0146374c7318e1322963922051d2b5014637e46f58ddf0596294206cce8d1ce237bc71580cb83822222030c3090c3a1ad474586150b26008c7c790ec805302ec056802f01360284482847b0bda019492c802100fe229429c848f0196357c1bb8827062200ec1fa806100ae00a460481a501da033c06e80d31c52036468b40dd9cde351c06cc44704b62492069c10f03161cec38780a31bd6377c67f825b117d033e7178e911cee37dc3aa909f07b100a60af80288197198c017809b0142241423d85ed00ca496401080cb0c4e4792065c0bb091e02b4017809b0142241423d85ed00ca4964010807f114a0ddc413831107ea0bfc32f848f0cc644e40af80cf06ba032c30a86c9285608845b040cf875a39c475f8eb11d9239546b4811301f6126454340cb8bea0d7430a86c92856088406540bb815a00bc04d80a1120a11ec2f680650042033c05d80d30cc60414490926c81a7019492c8d5f263a0dda067c0a1005e026c482847b0bda019423b802100fe22941848b1319664c34054810506161adc5a186670b92198a05dc021005e026c03f86f7014202b4482847b0bda019492c88a5017604148f880291811032e52c8ab10dd62d9a05dc021005e026c03f86f70142241423d85ed00ca496445286670cc6357c4138059005300a40ba40ad805e026c050890508f617b4032925918a611dc010807f114a03942af81df03ba3f0c589837700361a2c347830f24de199c331865b0c2a0d7447480ad0dee11d2056c0ad104239c475f8eb11d6e1dac6f740ad8e56076c4bc847481430084017807f114a0282053c8e918f902862458021005e026c03f887d020a198c33380830ba602842a5928313490286245848700ba00bc010809b00fe21f408286630cce020c2e9869b0336173c30b85b7017a03b41eb86f70a8e028437080a7104202b465c8cbd194a324c5f2849b04a610bc38e9040815b02b46488c9d17c20a2421789b2815b09440f682bd047a1d6c3c282ef20b231945f18cab195a078c37940a797be31ec642858d18ed028636f836311c1026e23f848107a6090431c83cb03322ff4100408389164c3443e407f832a3e2c032c6df0d0a0dd2017c08306f20d8436f806508fe01fc482802f004211dc04d80a11f864eec2b440a188fe11dc62986631062423a04dc08306f20df4032847f00fe00bc010847b08ee026c07280d31f860a1401180b51cc2008c200848e8137020c36f806508fe01fc4828c53005e008423d847701360b3c71e409b81360a1401192051dfe03ac3318105091e022e200895b0ad1020e7d0806508fe008403f86e10d0a407c13f8905265e2f0423b837118323e14017847b08d609ac045808281332b6c04bc5570cd9022e342901f004600cc0a285f50116123c37b8105119215d433186170a2a191404b88e9183a320c5ef843b155d025e36188370fc2206404b86db0db218ac40240978e320a9c17b408b92b61002041c685130101fe2a48904805f0084032847f00ee09fc1048033110a11dc04d8905005e197c2af8667211e267c38a8c0d020a15d424791590bde4d14359839d02be006c1ae88e91b2a0eb44ef402f8042019423f847b120a314c03b82070046221423b826b0cce197c4318645005e1d4c0a3932f03ba193436f93f7240a006c3598871210e4adc3f680e3105220745e892d3179900be1718209040e0084442826b0ad200844a6802301a64cbc0ef81dd016a0de49fb926b091e006c359802f15162b841278bcc80ef0a149488e8280cb122c01080651f1621f403286e106ca154426784d709aa) (ReplayFast.packedGroup 6 0xb9c0038886829f1ddc0a6808f0126226414982e71105052e3bb814d011e24440a58899249e220a0a5c9110eee05340478093029619f4927887a8297225404a80910fea405444d8741017e023c3b7817b10bd030e3a08091011e030c3bb814d011e024c0a588a925fe220a0a5c09501221fd480a800d000e23da05fc14b016e054c48b91a5103620e405f414d919602dc024814b92220034486414191864754458413587aa016a093c0070691030604880950181030e44a88990ede495c42f40c19152405445640bf804e1b0a05bc1271196053409a8895029a04d44508135029a246c05b80c3017e030400688a3248614cc44b8f81060221e448a89c1042a17ec11a86af0af21e4c3c688070eca20443cc915110a6099c2e383290dae10a43de8509132d04d6449813504222b5c09a821104260034458413585ce04d40a78091011e024c149877d0e8622e43b7815511824eec45e4135923640b40a08135042e08444454141828204d42ca814a826b21ec0478135122a2dec4584135923601e456f887b11620b9c09a4141829a0574112891b0d6a053c0a68141012a023c7c78359248e3e2463f8ec51bde46c424286f70c6a23346018b6082bb40b448d41558602023c04982e7042206320a7c14110ed05361bd8f851235052e4588145801a2b5a0a0cf87123504de04680eb063a0244049873f1d02040c0828331065e1eea09ac641011e024c10991a50eea0a5a093d13d1235048e09191910fda190c1ab92e315ad048e0f9806327e22b5a08fd039056d046601c8c2127dd044e9bf8c4c821f15e42fd832c81eb309c37040f18bf6105a005c0f100162b12078c21501e103be5cf8b0f170e26a45b284bf0aae145c3a240e9935204cc5c3406180c21f92025cc130761009e98d804b004e4bbc35d8b3f0a2a0fcc45a84350c3611842c28d2c804f012c49b863f004d012e4b0804b0a2a46dc1f889af1df63e8443688570906185c096912b1df9012e28a804b02a603bc42188ff01d20c1c1eb84fe81e3084453440ef8a2a0fe427f404ba636012a071d43f16c1012e07187ed0a2a054c077898f0d52146c56b882d1f4a0fc48dd811b02521afc41b878f0636083424788511336012c1ed821a81df1fb428a81532442469c8d9812907ae03bc47f8ad710762b9c75180e910a2097c10686a50c5103be8db87ec81d347b45b040e392c24b243f640dd8c2e0eba06dcf1b07f2443400d40d98af20e5a069c66f019f018c35f40cb8af2270410a85fb246d031e2fd82e70426250a05dc7a9074502b609980a9842a0c6c12184c70f29028e40182151f21005e2c1890e8023241c008801681431aa492e409da87a0e9204dc45d0309022e695819c810f2a2458240838fda262c5be40178c2a005c8b0407f86f6095203cc61519c101de35686010b8501d63088f81120e176422683c501d220fa032c78f138101861ef833e80b7001c521405187ee247a026c3f70c264432024c1bf003900be09983a880534c9c2d740258612255a010d0690cc5003692b800d0ae200848b090e1010600a498684a9016a00940038482805315c40068028804315c400680210053001c3f94021a45600341568ff500c2199a006c00d0b064cfc35086e100420aac0368105010e16cc1fe80b4804300342c1933f0d421b84010802906f20bf2014c6a10dc2160c122829f0cba18da010c48b08fe42442b8400d8cc60034010848b08fe18cc2c185b307da0ff42b8939f1cb242442b58c1303b2209a010c6a10dc2160c00682a524ae16cc242887d0ae2001c848400d8cce495c2b886a10dc216ac7b5848f055a016c84880b4801302a4247400780420024026822522b61a849158771285a001c2a78905125a152c24383630d1216ac03a89ff0105001e0048021009a089400384870b5641dc333400780a2002401082250d4249643b88fa7013a11dc2f680290c1e18640038d010ad2092402440078036343c006835d179e00bc11a8006805300a40a3880c80a30084004804d044a1dc47d3805100ca17b4482406580420024026822500a250b435092590ee23e9c496855d0abe1064629806110ba00a4431880d1c464b9a030c5ab0c1e123c02d88c880a322342d58486809b06541be817b0dc21a147b3404999662c4a014c1fb00ed002601487710052495c8b08021001201244828082809345842a48082805f006c582400d80362842004c0290d424964006801b05da495c8b0892d009a0d745e7802f00f2014434686870b0a01249cd930f0002002403285a90a1a27b2028d1610d42496400d892d009a2f3c1ae82ed0b5e46542d983d707da0ff4987805100c201940008f21049a0b7406d882680cb094c396406187ae277c51089ed1262273c4fd86d30afa0c042ab83811409014603c832b0cba000494989df13da24c44e789fb0b160ed2017c029001a24b4017804d8d42496477a8049235500be49680290d424964006801b05da495c8b0835d179e00bc1e7804d00521a8492c800d06ba0bb48b080510b5e254c2d9404d9aae352c6838d8f03460132028c2ed22c250ac350925900362f3c346868700924e6c00080090b52123a017c02922c21a8492c801b179e495c01086f7005e352a024cd5f1a4500be010802924ae1bdc6ab82ed22c20f3c6c7804d034234749868eca801b00a492b91610042)) (q (ReplayFast.packedGroup 6 0x2d4447e83f70b0e0ffc843403d83c200445a8805921ae2dd45809101019e20dc01e85f08023024c50580111762182436188371082200c3d58061175601945808acf042a17c420792c3025229cc5d78309009209f48c98b3106a2022c334406580c22eac50580111762182404986c3012220da030ca0b00222ec430480930d8620dc3c7806100ca08348ea8ace80cb282c0088bb10c12024c0328ace80c3282c0088bb10c12024c567806100cb495c4cc809709de2dd2030ca0b00222ec40498acf041a01845d686a71c8a2cc486d806502520b9c539925713324e9c04e8b7480cb00ac50580111762182404986c3107a1d94132823304d201ec35388350fd6204447d8fc7074e1be433c867b038a0e443cf8b8f019a01dc2528f9280c32c0430785810d6e282c0088bb10c12024c361883d0eca108c47e85af041a39145988acf1f8e0bfc711806116ea134c268926b043e08bc97d8a7280c3282c0088bb10c12024c567809724ae2662008c06100ca14bc5ba9247002201645d540659f0201860498423175a02545d580651602490c1ac8b8f0812018429789af0cd5018620486ad1416024c5ba87ed00c10196505809517562eb45678065101e02d2030c0611da502d62f28b8e812b2eb450584230c3248ec97c8b01171e07e4239409381262ec428d8b8e8127282c28a808d1602023c5d58b8f1f022eb42f2880f01230194567408f801a2ea2046d243175101665678a0b09b601640478a570fd9016656784db0b2a2ec402c93ed0c8629cc04683271751023e505808d16a20f7c0478b01248e2eb420a8b8e811f282c303821513821b943c98baf100e01e44298bac811b42245d4405996ea2664567813308e22ec40f98063220219d435f86d70b3e20da026cd6f085e3b3a01ec129108500e62fd9150805702dc0158837007a224c0158837017e02dc4118915118a1aac79386bf0c0a182448888d5001a01341ab402b805602dc01e8039041a016405f814d073e08e201cc039011e01643c780bf029a0e7c05b808d05c207cc0a04039811e1e3c92b8038811f00ac3c780b7019e22bc45c405980560164049808f0296053c0aa80908127083402c802b11ce052c048c0bf016e2524158882f11a9023e015878f016e22548ea831501a6225a02cd1910056016405b88a10246240404789150d4e033c35f85f501b5023e015919100b202dc4508123266e240202cc0bf016e003402c808f122a07c45b088eb0a3623b2047c00d016e1a9c35f85fd01c5016605b81f3007b033c35488f2807302dc0558140805722e406180c1005600e41fc8224807303043c7814d0056083418d8129062a19ec0618777011e024c8d08039007a226c97e8886807b1fd43bb8091012a023c04985410db6155414c885e8073495c112402b818202fc06186a30f1e00ac1fd80c520ae00f423f8f8b0fea1ddc0488095011e024c01c403d8f1e0fec82b87f50eee024404a808f012603242468059234200e601e867d113600e442f403d8122025447c886f007315542a0402b818202fc015847d07d6121a015c08d0f1e030405b812101861fd440180bf0c42024404a808f023a19e433d830100720a0c603803d285200ac0b783d700c6042c05a800f062616946fa8dd311f218cc1b585431bf20e4c6f840b5811a02fc01c82830056024404a815d090a38741898e74807b02340908039011a02fc14187a080730c0433c80bf011a04e409b80b50e7e045c5ea8039232a00f40b74137817e0234048809501263a1431d811717a902d605f808d08f21214062816f007a00e409e8117016a3ebc1bb80d5026d05be0bc80b682730c0433c80b7011a50a409c816f090a00ac01e81798156230a0b7c09501263ad41898e368273023c0498ded0626003a01ec0b700c602fc04680330836164418582fb045e2454322803c823b02dc060883d10221e3c05f808d062e04a4a14811d0d1a134c60382fb0506106c322822f0272018c18589150d4e229c4884139816e02ac488411d81821e3c18b81292852030c09c811c82bb0d947d04139817e0a0c09c80b7011a02ac32b8900827302dc3c7831500c624449f88d34823b03043c78317025213f41f880c30d4620d408e8f8b017e1a8c04780950126381c23c878f029a0c5c09484fb09fa0234090915902161cfc700813917b62f543188039033a082c0eb85e31a0a380c6f183a11bfd04e6049808f0e7e40346e7888f0066065c6f18093011e38043c783170252023409c850b1c12248c2b14139811e024c1a381731a05047605f80b70d2e02340488095012612146578e850c7615dc2c48bd51d32245449e8193023a1a9c77b86f71cb61bd46bf8509068d048634882ff062e04a44f081f51841030e0a680c110821eac3c780bf011a09f42c78263017e0dec0468121018609f4106831b062a04a417f91930fbe022e8e0808a8187091c106831b02520272060c0bf029a0e7c05b808d01860304090813911be160c92b82e1086a22a4433800d00c6020c4664139816e03040558063018621043d588db11521fd43c780b7012202540b7820d062a3cbc33d86db0a81030606187f50e8202fc0488095011e40540ae80c10ede09f4435813924a105be05f80b7029a24d4055415d817e023409040c38186052a0aac09501221fd480a820d0eee053404780930526) (q (ReplayFast.packedGroup 6 0x331c6688c7d04a60062015c095019601cc05386a12112021c22980b9044a197421183ab02d634f401d8bdf18ee31846408c8f01f600aa043c6a10172089434f86a3017e02ec06992f118ee007404340a780e6032c350845f211202e411280bf014e1a8406580b9044a117c22b816702da00ec11640a78d421a8c0538ccb003a4bba05fc3551996034c63e40958c2e032a048cc4918de327c66a8ce518620c8c07f82c9092a0252047c2f300e7032c03982d108461a8405c865d044a031c17e902f01da041c01d8c6118fa2f7c6028c8f066a0cbc034875d187632047ff81c3012101ce05c80cb00e61a7c64385f508460b8c3508225018e0bf481781072112340432e80bf070a023c06982eb115623a2047cbdf00d2318463b8c8b191e0b2c04740bf8cfe1a1436f834b06a60dc40ac8163037a001c0ce4073819617d421186a10d0219fc342869f0d460b4c99480b9044a031c18e834b262e33641a9908902c61fb403980bf01a6009c49d40d38d421cba065c0d708461b7c06980db063a018c06c8ccf01c6032c0b9817102d62fe46398113108d038e64384cc81b742243518b490d4202ac97786c1106e1e3c56b8b03141a47bc05c8a7481a7034c2118107020a422423384650a2a0f5c06d8b4901561b0441b87e10d461fb43508b7d11762e4206dc6a30fda018c0308ce917f2305441b875d16fa1f8437e88bb1f960f0a06cc355199d034e06c80d319c24ebc85c848681b3108c36f80d7004e054c6678cf108aa11340b8816b18e62fe466f8847189a2d149bf81c30e060c743a69455073e165a06bd0890d3e2f0a069c0e701ae1332065c02702a633c2064c6850dbe4cbc66640bf98de327c66a8c8901ee0b2405f40a78d421a7c11280a6818f1a7c1ae86a1044a030e01d8c7c817f07b41299125226100ae16581c5005502ee350822500763222058c43b19bd00e601c8b65017e03045ad4039817e030c558869d01622d9c05d86730c7e00e441440b1818e19cc0588b6101922c7c0658ab106f60c24069898501b219a43d3859f1f422d1a06cc0d3018e0dec065827d1d763d3406480b11a56001c88140d39f0e02fa065cab113de2bac35780b116c2031c4e087930f1a20443cc85a31f06191414d40c98192031a01cc807007227ba064d0a1017d031e4f780b116c2031c51580bb0ce6043a063c9ef017e00b405d867316c217ec06c8a58817702ec52380be8177031c52c8ab1063a02ea063caeb13de1b6c05f8ab10196030a05dc9ef017e00b45b08d3310161e5c93c82ff0efe1eac89e8f8506fa0324069896b0176031c1c2822f1289034e05f913d02a215540038b1881932b8c0a8895c818700b45b040bf81622d845b480ab01622da433980bf130a2d8403088371562167c5a393bb16b502fe5b480b1017e29641c180b31e6e02e494c811f037a04fc8a240bf80c220dc0318b61081e2ac2058c00d16b500be2ab802e815f04cc5818a0d22ca2eca04dc51d16f901d62a983e927e206aa036c9970dae032a02dc6ab0d4e2bcc255896715d2147404b402d805a016c2ef8619238a4a1c870835b0d9a1a1c77a915b0b5a2fc437180c905e601b4006872b1341016e0168619250e4384368835b0d9a1a1c77a915b0b5a2fc437180c9017e05d2016c6192476032487093250c3201d44318619019243841028fc325ae45bc686915b206615ec0e6402581862b72002d22b000a16ac156848e800b0034067860f0c320094123801b06f600142c381ff06ba021c0004025801a033c92b837b000a16cc123858500b61a1c346860f0b0e07fc30c921d000e186c2fa80251ede122404f8d37016230bc01687ed070a0dec7cd884d0a2a06041b582af05c62f0c36188370e821f844558b29088206b49138970805b00142d9837b243a091c2c2805b000e183c2c381ff24ae1224058861b1a6e3dbc3478619001a227418682a102e2198c44f80da800b0dec90e8247000e495c30d86190c1e033c00686a10b520fb41fc83fd0136308407183db0f8a046c73e811506de0dc400288d901a605f2002c37100360d748da87b9179e001405791230e5a00b41298a2481c7003492b837b0136001c30d861901c64034069817681c70034067837b243a0ff41f68c210136186c30c8f6106e2046413a80e306ba101c0ba40e381a63e6a06dc5e913de2cfc3118f4f0cc5034e2778536819f0dfc91540cd85b63bf430140c98c32199a061c0e901dd03062998f80817f3cfca2685b4816f018441b8697103e1b54024406180c61b0c28a80cf0d4e1aa435286bb004e23d45cf81f10eda328c03040b5824629ea04ec6a10d2900ae015910a812b00ac1384093805603f2048c02b18d1023e01587a4811b00ac868408b805604c203dc02b0ac901de0158fb280cb12c40a340618b1216fa02cce6922de112a028c31b0db61e4c4038038807b21044114011807a2ec40088b510a562dd402c808f1755012601e808d176100f6567803d14e601240288bab127e07ca028c049133200445a888fd00a2019403083ef16e901960088b5107e6247a028c03d257629ca024c04924ae2eaa024c03d14e604bc9f8403d807a012492b8cf8809300f4031801116a226640f98bab123e01441eb8b750df62e3a01ec03d175601245ba92571332025c28c8b8e80c304cc18d91011c31012601e8bab0022) (ReplayFast.packedGroup 6 0xc35086a32801002e00180190cce15d422f800b198e174487385708017006433380030aea117c01c8cb702021a84351806f092a10946628057080215c463383c7096e122c3e889090126330a001c6830006002c00c86630962004c84480448007010400c866300260054340867f004217dc005803f08fe000a01fc03f0016006401085590cfe1a1436f869f11c60ec40ee835306ba0322020c00b0ac200fe8448012805700643314021802a004c21180190dbe199c33186170a42346c90782af00422f7c63d8c8501f631e463e8069092a0aec19a832f187632040e7807a80431a8401d4015802a004c00f845317ea006436f869f0d462f742ba802107620be438840218026007c22985750032198c032800a803f0064333401580260064333844f08a6185c07d866308461a8434f86a3007a060c9d783dd0056013c04087070fb600542ba8928802b004c21193a319d9004e0098039088a004c01c80190cce198c215843717de02f45f54013802601045f78039002a10945f5401580262fd400a82f117b1005600980150d421a7c225861f17f1005635086a30026005456480190d421b7c5ef82b7007500562db86a10d4600645f2805d090a199c331840117e6174c01f849307ba2f845ef808b03862f72009c0410072004c21d80150071004e04a80190cc632ec35186a1003e00e40058c6d0026338c1e384850b96019c0848c0f185a506c60981a704ba010a009c00b18da006465d80f90d421a8c034846b09263d0422487d30fa20edc3e5809308da334c29c81df0041002e00580130032199c023804901f601ac624845308b2311c02f8c4480d7012400c8667008e108c035845902d633146668c670ee62d12035c04901f6011c2118013199633bc24b8163186212e482993028093002c0098bd905e22fd2023c0130032198c333869f0d461de4023898717e9011e01c869f0d46261ca0b401599b610bc5f5400b8026006433186670bea1a840058225002a281c023869f0ef5011e3508b9b0c8a1a8c5659425015601845b880971326006436f8683106e20f43f087f518ae2e848c680470091005600c86670cc61a8400583dd007a08941438521002a2fdc6608ce719420af4217849504ae4e6200ac06b03a2142c00a403d895e434a00ac01919762fbc64e803f092e0af412b80768017004c00c86630cce1a8436f800b002a013c2e9920f03060abc01d8c8b0a16321200ac0150d3e289200ac6a313fa006433386a1002a1a7c30f803d2276006433385f50d463ccc35e88370fc2198c36f87ed024626fc45d82af07ae0334243403d8d42286a00ac0190cc6199c2fa86a10ca2185c01c8a1b0d3e1a8c00a89fb14420f442b887ec802b1a8c4fe80a11445002e00c86630cce002c2e9804f140d002e50380190cce1a7c350861f00d6004c33186df009e483c0c182af002a11640058bdf191631ec63c8c85190603ec0e8849711223fc42a2400b8d42002a00ac0191311004e00c86630cce1a7c35185150ada00f459f84230c2e24a4069801518fa322c63d804f03a2140c68d920f065e060c0ab84970202004c64240158a2a00f4351856d0d3e00643338b3f1252185c00a86a125e217d433183dd141e118c9fc83d7173e25f4533403f803200fa01ec019007a00fe07d810117c900f628a856d007a2fdc03987d70e9a021a01ec03d0032199c2228039007e01cc3ea87d71ffe1d345a293d10eba4c0c03e80851836058c61c4085838e165a03ec6a10d46331463e8c0b02fe02cc112403f9896006433384450072185c28a856d010a333400c8cc102c60d546198d1b007e01f465040858d3e1a8c388403d80321a7c1cf803d1982312c666835d066231c41d08cd6807b14542b680190cce17d456b80730faa1f5c7ff874d010e111401c8617088a1a8c5be87ed0d421a7c04293d1168a4c0c18d80a90f2e2edc01e8bb2810f1a8c5be8ad717b22f9c0b18bdd17ae071c09993b480e7125c25b40598a3225f2027c04f00b22f7c12b8c7680b309745af404f80322f9463d82531925010e00c8cbb19a631b442a8c0e8057010c5f5804f17bd006600c80b9011e1a841128087003200ac020cf4b00e6385a015c02b003200e4350809f088e33a405c865d044a33ac642805909320104052409f80320256217803880571a8414382250055010e0218041190500ae00c802b011f041c0c8402b850e00ac02c86a1010f00ec5ef405980b2006401c8087085e385c607408780321a8434f865d0c3e041400c80390d421a0433f86df0d4610bc04392a50be6079402e82d1080240bc01b8cc707560ad4316408780323d2c039d3ff090d016600c803900b2305469b941917f24ffc0584059803200e4350869f00e601640a988e9180a34dc7bb402b810e0a1c015807300321a8434f86a30aea1fb459f8bd319120a4471f88e8810f021c35082870056027c06180190d3e1a8c29b86df02e215c40de80190d421a7c32e861f0d0219fc34286df0d46385c247848b0be61b746b98bc506e1021e143802b00e61a8401d8c8c80e7006435086810cfe1a7c2fa844b19c24a44442838c8057006404f88ef1c2e00ac01c944d085e2f8c1468bde805732141468caa803341f403981bf019600640478617049900660658073012a029c3509089010e114c05c82250cba108c0158be70002)))) (q (q (ReplayFast.packedGroup 6 0x2c003800f0072009c8ca83f909fe466c068803126aa1a240279317206640d400486991965009e031804a8037003453d400b804e006c02b801903e2002a013c309003207c400c86b7004e1624023801b00521624328885910b6198c0df84d912a21b74247402980321adc2c49431004e011c26986510cc63c6c17d895120e9009e1018018803700642c491610c1e39a401482032065006600d8019004e033c02280591ee610d200dc02724ae049c00cc06700ca009c00c90e10036018441b87e1001e001c01c80110a3a489c02f89470c8226aa02fc13304322b7a00cc02700be00645be4067a4ae009a032c01b00ca001c05b4065804e017c00c87ec80bf0034013c02102a6015c4d3805d170a009c04c405da776015c5dc405b80ae286c0068a1280b3003c02240578026165402b802103e6018c030883700b2001c3c0807504dd01669dd80b480af008405a81f300c220dc3f08007002225fc844803880ab3c7400840539472274454b8aa704522b72001c0032209012600182d6808f000c349403d80060fc42969285108604ec27c81430d121a3434880492862052442b8487007a18cc13d86f723e21994096403d8092215c42181430a5a26bc1f884f90276141c9428631008e1bdc1e4803d08d1012602383f1250a14b442b80dd10d9011e29683f109f21a444d788430a0e0872022c01d00720034022809b0fda495c023815300a62b7c7088e3f0c820122029c1530097020c4d04049a1c228e2023c01d21c20074023860f009203140229257041a00e4006809b0bea016c35e88370f1e2b5c8ea808312c5012601c801d001a011404d80470c1e495c2fa805b0d7a20dc3f0878f07ae001c008823125ea29940248ac123aa2bd2024c2111581011e00e86ed003a011401c800d01364acc8b7820d221a0f5c00386c1002220dc3f082311af9011600e8049008e183c0228583232a3e9c38085ab256617d435d92570072037c01886b9009613fc27e8515097a1af441b87f5009e40d499e404f801a0044872846b080a21844d081a103521502025c00322b63e9c72c864709e617a2024c01d008a495c02484cb1d964cf2024c01b003a011c307927116b9011e001801d269a011492b8d49243e456c00b80470d1a1a1c32384ca808f243c00e4045a1c20076055800b803a2c34010800a8083002c586403f80061b8200ec007003a010478d803f0f4600fc00e8f1b008601040888529002200742b88559212221f4235853f1d422bc2021c0031eb9010600e8ada807f000c79a402b8a1a00e2010c0031f15007e1ef80388033438409a8f6e802b000c92c40138006457a007c61b05da10d445a83f30b0624ac247400b863a07cc4d3800b0b6e003c41b878f15b64dd45dc91a90ae9003e35588170d7d002e18e801b001617d4670831d03e62f1a005c31d03e6002c5e3831d003643ec41d81290d5607cc35f88370f1e269c2949375235219442ea400b863a07cc56d40038056000c005800f02ce05cc0b680150032115c22e9465002600846248cdd19de043402940138016000c0b9816d02ce0054007801908ae51942b780130d3e51b45ca4019803e0054001800b0dbe05b40b98167108e33c46268a0319e90056001800b0dbe0054350822500aa45140b68019023e059c0818e2500e2003c33f868518260d4c01f4015801e000c00c801508be199a00ac015001e004c00186a10d3e1a8c00f80430082115c2288c8d19be13945c18abe80830054021804112f9010e00f8013002a21d4094800f0016000c00c86a10dbe1a7c6448cf108ae11746728cdd11d20adc157810302ce0b6c6378c49038604340298cef182602442e988d6808304a4007800b0006059c11690891731007e2fa801e802b002c00a8021800605cc02040158a2a002c001816d183a15d4069400f8006006436f80150992003a00ad40b0005003e0018d370006002c0b681730072004c36f869f0d4606f400a800f004231846028c89034e1f744be402180261a8434f88e8801f006460e8c25051e003a00ac0390d3e1a8c53184431862145c5364013a0fa004c00a8129004200fc00580030112059c258867f0d0a1b7c609835305be4cbc075403f80060224005816702e6006436f869f1cda41f402540218d4200840a986510cb1008600a80390042002c00180190d421a7c0b98cbf19e2187c69b940b0b6e174c6088c8901e6327a010c51b12f9005600580030d46005401c817302da30c42ba809a802b0054005803f18621a8c2ba8356802b000c22f801e8027002c0018013002a05cc010404182da30c200ac04300061b7c09481bd1a6e002c00181730846010c094819f0026006400a8041197e31bc6778101038e125c9e481e68087002c00181730016004c351802116fa2b5c09989a080831a8c2728b7c804300fc351835718610056351802116fa005402c8c2a807f05b400140158006006400a40218006006466e801588ba199a009c00b000605cc2b7400b8032002c009866700061174662845f1996115c6638019196e1b7c34f86a318ce04945be84e501ea058462089290c9e14141728b2a8027004c66780150ef2331a00ac039002a1094662401580061a84351805708020f1c69b848a8027002c34f80390d46004c66384310029004e005869f00721a8c0098cc5087a005629b8cca8027) (q (ReplayFast.packedGroup 5 0x93412580d500463a22043c0750035021658187e91721018602e8045152e2c341c4805a808f01cc00dc0610aea00b2002c5f50036011c04a800480b31f2402c85ca8053019c03e40058052001200dc01b0009014e91d8004802b0054029407980f2001203fc01500fd020ea22800481030054992407d9f12001203dcf7f000901de1ac800480eb14d400240738a660012038c6cb000901be362800480d71ad400240678d660012032c6c90009018e00a8b3c803b166c00e406184da0012027ced51ade013c767405f8a5e0012022ca1314ae0012016c005005a2ee4022804b14250116002802d17722b5c02f804507ae14bc7c78f8109f2284c5838bbd097a01b2022c00500be2e5c56b802d177214bc7c78f8114262c1c5de80a325b2011411a880f0f15017e0028ad7005a2ee43f68b7d003e284c0568021134101765be89fd000a005402e8af5165200b40608b85170e08a40098a6480bb00149218b7c80b7007c05440598b52027201cc01f09e100ce0048ada8063347404a8e3a804f4b6c0024007800e001200ec5991d1d0066126824b01ca00cc0af4017846a2ef2007c615000900367c08004801718740024009805a001600b93bb0042005c009800b001a009c0028031001200743c88671001e1fe400c401d803a001432180130031007600680168037138401c8d5c80231f3404a8f071d0e14f4781400f8daa006c00e801127c90026007800b02660022003c05900b6001c50f405b805a286a02cc02d009a012c5e3405780ae001c02689d880af276c0258b08807310ac01c404f886600e2026c6010071012e3038038808f111401c4045881200e2008c47f0021010e3578f82808306dc01c403180624eec00b4031801e155c00440299d3a1b247524005800a2f32013c00511d10076002849e8037001495b4019800a2a2a00bc0051785003e0028b8a801700145704009800a26b2003c5f90071001601080190012160c21a8009000e0014004800d00b600e430480190012005c0058919106e1f8404d87ed221a0f5c2c1800f16f900260048043000d002600480570036018c00e89a7170a04ac04b401d91a6001a00dc057008100260a2805715b5001e02b8009000e2b6a007c94b09d2004425e80e080130514003c00b00b6015c35d80070012003c03185ff0896268c5bf9089015d003e003801b003a089402d800f04221aec005861f1d8e0d5401c800900ae044476a81730bce013200dd0890012001c02b87a2801f0024003800b00b6015c53e894114be17fc04b851914d1002602e8007801a006400d805b0422016403088370f1e0c6c09483150cf61fd418485831cb2) (ReplayFast.packedGroup 4 0x1f40078067010600043f6804b00f22b7c183801f00b90016000805c8007012c02d400180060004033800480030064003805f000213ea003c03d000600243b3801300be001c01d8225009d00660018689000b017c0384003800a01f401680030ae9005e0f791d4800305b4000401180ee0002002c06f0001000e0328001803601cc013801b00ea1d9c00b800102b6006400284a911c6122c0018080800b006c00b816500ea000400880310056017c0358009000a1214184804880330004008801b00ea00ac0358309002e056c2b481650062017c002848500120122002c001003601d40298005003202546c990811a0d006678390811c19005e00d807500220104000801b00ea0044029805f00d605d402c803f0366006c03a801102ea122c1e380090859004600d805f00ea000403581691a6e0c241a7834d262a00dc24780090729000600d8075004e008c00d801902d2059402f8035008a000401880550111000602280270046006c00c8001238a05940b4807300be00d4004864b002206d4044801700ad00460158485002100d620e841f006a039c0af40238042006c02f8009008e1fb401380870046015c02e801b0a2a2b5c18080390109015e02b80608047021c013812900460114044c0010112017454b813312d1022611a80248047))) (q (ReplayFast.packedGroup 3 0x353a005c0010fda0c1c003892f16aa0c0400889dc800b000400f87ed009602b420989aa8007004c00880450006001c0048a8300c62c3411a88b7009a42245dc4003800a004400380030266003c01089688007001c022800f042a03c400a82150dae190c31f800306361e543cb87e70016004457d400b801612fc19b84eb05fe145403d806b0d0e2c44522865300fd005610a8050801f001c02285790bf6085400b806d097e130c2628235042a17ec35783010af20f8426f8abd063217c43c680690ec61e6c407826500864e84194808d0b461e2c07c8fdf039e07dc2518938800f01140198013000e004400a400780ce) (q (ReplayFast.packedGroup 2 0xa40018303000300240108005134e0044000800500ba001c09985570006002c58693750f2a1f9c27584bf1735002e28a800d178d00160028001000600440124005801a01cc000805d00021fb4006851500f2001c00f80050016003c4978133003a00ba007c001003e1fb40068515000e1b4c31f802f124e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35219 : (runProg 6 (evenMask 217) (s35219,get4 s35219 0) p35219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h110 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R Z5159 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,Z6038,Z1762,Z1762⟩,⟨Z2676,(R Z6972 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z164,(R Z4150 u84 84),Z164,Z164⟩,⟨(R u93 Z1064 93),Z5301,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1914,Z6366,Z1914,Z1914⟩,⟨(R u121 Z2951 121),(R Z7333 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4651 u48 48),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1239 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6718,Z2194,Z2194⟩,⟨Z3353,(R Z7741 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨(R u126 Z1542 126),Z5775,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),Z6828,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z5188 u84 84),Z909,Z909⟩,⟨(R Z1817 u107 107),Z6118,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2719,(R Z7069 u80 80),Z2719,Z2719⟩⟩,⟨⟨Z268,(R Z4227 u48 48),Z268,Z268⟩,⟨Z1105,(R (R Z5345 u48 48) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6438,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7454 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4906 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R Z5608 u107 107),Z1355,Z1355⟩,⟨(R (R Z2267 u12 12) u48 48),Z6741,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3413⟩,⟨⟨Z653,(R (R (R Z5041 u48 48) u63 63) u127 127),Z653,Z653⟩,⟨Z1614,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1614,Z1614⟩,⟨Z2581,Z6861,Z2581,Z2581⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,Z5216,Z942,Z942⟩,⟨Z1834,(R Z6194 u28 28),Z1834,Z1834⟩,⟨(R u62 Z2781 62),Z7154,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4343 u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6522,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7523 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4931,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1384,Z5666,Z1384,Z1384⟩,⟨Z2320,Z6760,Z2320,Z2320⟩,Z3452⟩,⟨⟨(R u7 Z707 7),(R (R Z5073 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5849 u48 48) u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4061,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,Z5273,Z986,Z986⟩,⟨(R Z1865 u104 104),(R Z6294 u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7274,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4570,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2147,Z6626,Z2147,Z2147⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z7589 u28 28),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4957 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1478 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6789 u80 80),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3506⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1732,Z5978,Z1732,Z1732⟩,⟨Z2656,(R Z6933 u80 80),Z2656,Z2656⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5166 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z6054,Z1773,Z1773⟩,⟨Z2686,Z6979,Z2686,Z2686⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4162 u48 48) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1077,(R (R Z5309 u63 63) u127 127),Z1077,Z1077⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6386,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z7370,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4666 u48 48),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5494,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2204,Z6723,Z2204,Z2204⟩,⟨Z3372,(R Z7752 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z623 u29 29),Z5015,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1559,(R (R Z5785 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u121 Z2544 121),Z6835,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5195 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z6134,Z1822,Z1822⟩,⟨Z2741,Z7082,Z2741,Z2741⟩⟩,⟨⟨(R u102 Z286 102),(R Z4275 u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1114,(R Z5353 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6462,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z7491 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R (R Z4914 u48 48) u84 84),Z440,Z440⟩,⟨(R Z1365 u28 28),(R (R Z5616 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2281 76),Z6746,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3422⟩,⟨⟨Z665,(R (R Z5050 u63 63) u127 127),Z665,Z665⟩,⟨Z1634,(R (R (R Z5822 u48 48) u63 63) u127 127),Z1634,Z1634⟩,⟨Z2589,Z6867,Z2589,Z2589⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z5237,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,Z6218,Z1838,Z1838⟩,⟨(R Z2848 u56 56),Z7174,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4431,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),(R Z6546 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3117,(R Z7530 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z506,(R Z4937 u90 90),Z506,Z506⟩,⟨Z1388,(R (R Z5673 u48 48) u107 107),Z1388,Z1388⟩,⟨Z2336,Z6767,Z2336,Z2336⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z6898,Z2640,Z2640⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z996 u28 28),(R Z5279 u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1870 u104 104),(R Z6314 u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2938 57),(R (R Z7297 u28 28) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4594 u48 48) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1203,Z5449,Z1203,Z1203⟩,⟨Z2157,Z6646,Z2157,Z2157⟩,⟨Z3321,(R Z7594 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4965 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1485 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6796 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3517⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5132 u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u102 Z1739 102),Z5994,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2660,(R Z6939 u80 80),Z2660,Z2660⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R (R Z5176 u48 48) u84 84),Z875,Z875⟩,⟨Z1790,Z6086,Z1790,Z1790⟩,⟨Z2694,Z7046,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1095,(R (R Z5320 u48 48) u90 90),Z1095,Z1095⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7409 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4691 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5505 u63 63) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2210,Z6731,Z2210,Z2210⟩,⟨Z3378,Z7769,Z3378,Z3378⟩⟩,⟨⟨(R u93 Z628 93),(R Z5027 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5796 u48 48) u107 107),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u121 Z2551 121),(R Z6842 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5201 u48 48) u90 90),Z922,Z922⟩,⟨Z1826,Z6154,Z1826,Z1826⟩,⟨Z2758,(R Z7097 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u102 Z292 102),(R Z4291 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1125 u118 118),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z6478,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z7502 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z458,(R Z4919 u84 84),Z458,Z458⟩,⟨Z1373,(R (R Z5631 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u76 Z2286 76),Z6750,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3428⟩,⟨⟨Z686,(R Z5060 u84 84),Z686,Z686⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5837 u63 63) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2610,Z6885,Z2610,Z2610⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z5243,Z971,Z971⟩,⟨Z1848,(R Z6234 u80 80),Z1848,Z1848⟩,⟨(R u120 Z2852 120),(R Z7193 u80 80),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4494,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z5397 u48 48) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z6566 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3123 u128 128),Z7551,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4943 u90 90) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1392,(R (R Z5686 u63 63) u127 127),Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6779 u80 80),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3477⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6910,Z2645,Z2645⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4102,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5288,Z1046,Z1046⟩,⟨(R Z1895 u38 38),(R Z6338 u80 80),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2942 57),(R Z7310 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),Z5467,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2162,Z6694,Z2162,Z2162⟩,⟨Z3325,Z7614,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z588 76),Z4983,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6808 u28 28),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3524⟩,⟨⟨(R u1 Z823 1),(R (R Z5148 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1749 102),Z6003,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2664,Z6950,Z2664,Z2664⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,(R Z5181 u84 84),Z883,Z883⟩,⟨(R Z1813 u107 107),Z6102,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2703 120),Z7059,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4215,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5340 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6411 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7428 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4730 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),Z5590,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2245,Z6735,Z2245,Z2245⟩,⟨Z3385,Z7828,Z3385,Z3385⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z5035 u63 63) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1590 93),(R Z5802 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2572,Z6848,Z2572,Z2572⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R (R Z5207 u63 63) u90 90) u127 127),Z935,Z935⟩,⟨(R u40 Z1830 40),(R Z6174 u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7121,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5376 u90 90),Z1129,Z1129⟩,⟨(R (R (R u40 Z2055 40) u48 48) u56 56),Z6502,(R (R (R u40 Z2055 40) u48 48) u56 56),(R (R (R u40 Z2055 40) u48 48) u56 56)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7513,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4924,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1377,(R (R (R Z5637 u48 48) u63 63) u127 127),Z1377,Z1377⟩,⟨Z2295,(R Z6754 u28 28),Z2295,Z2295⟩,Z3445⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5067 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),(R (R (R Z5842 u48 48) u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2616,Z6889,Z2616,Z2616⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3903 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,(R (R Z5257 u63 63) u127 127),Z977,Z977⟩,⟨Z1858,(R Z6254 u28 28),Z1858,Z1858⟩,⟨Z2863,Z7220,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),(R Z4554 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5406 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u107 107),Z6598,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3182 62),(R Z7578 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4947 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5691 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,(R Z6784 u80 80),Z2401,Z2401⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R Z5096 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,Z5962,Z1714,Z1714⟩,⟨Z2649,(R Z6922 u28 28),Z2649,Z2649⟩,Z3694⟩⟩,⟨⟨⟨Z141,(R Z4123 u84 84),Z141,Z141⟩,⟨(R u93 Z1054 93),(R Z5296 u48 48),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1900 102),Z6354,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2946 57),Z7320,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4627,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),(R Z5475 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2183 u110 110),Z6714,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3333,(R Z7695 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4990 u63 63) u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5770 u48 48),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2509 57),(R Z6819 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3530⟩,⟨⟨(R u65 Z840 65),(R Z5153 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1755 102),Z6022,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2669,Z6958,Z2669,Z2669⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5160 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z6042 u80 80),Z1765,Z1765⟩,⟨Z2680,Z6973,Z2680,Z2680⟩⟩,⟨⟨(R Z165 u12 12),(R Z4151 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1067 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1923,Z6370,Z1923,Z1923⟩,⟨(R u121 Z2952 121),Z7336,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4654 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R Z5488 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z6719,Z2196,Z2196⟩,⟨Z3355,(R Z7748 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z606,Z5000,Z606,Z606⟩,⟨(R u126 Z1546 126),Z5777,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2538 121),(R Z6829 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z6122,Z1818,Z1818⟩,⟨Z2725,(R (R Z7072 u28 28) u80 80),Z2725,Z2725⟩⟩,⟨⟨(R Z269 u38 38),Z4231,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1108,(R Z5346 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6446,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4908 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5610 u48 48),Z1358,Z1358⟩,⟨(R (R Z2268 u12 12) u48 48),Z6742,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3415⟩,⟨⟨Z654,Z5042,Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z6863,Z2582,Z2582⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z5218,Z943,Z943⟩,⟨(R u40 Z1835 40),Z6198,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u62 Z2790 62),Z7156,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4347,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),(R Z6534 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7524 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4933,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1385,Z5667,Z1385,Z1385⟩,⟨Z2321,Z6762,Z2321,Z2321⟩,Z3456⟩,⟨⟨(R u7 Z710 7),(R (R Z5075 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),(R (R (R Z5852 u48 48) u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,Z6894,Z2634,Z2634⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z5275,Z989,Z989⟩,⟨(R Z1866 u104 104),(R Z6298 u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7293 u80 80),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4584,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5431,Z1182,Z1182⟩,⟨Z2149,Z6630,Z2149,Z2149⟩,⟨Z3317,(R Z7590 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z575 76),(R Z4959 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1479 93),Z5700,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2449 u107 107),(R Z6790 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3509⟩,⟨⟨Z761,(R Z5117 u84 84),Z761,Z761⟩,⟨(R Z1734 u38 38),Z5982,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2657,(R Z6934 u80 80),Z2657,Z2657⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,(R (R (R Z5171 u63 63) u84 84) u127 127),Z859,Z859⟩,⟨Z1787,(R Z6062 u28 28),Z1787,Z1787⟩,⟨(R Z2689 u56 56),Z6985,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4167 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R (R Z5312 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6390,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7377,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R (R (R Z4670 u48 48) u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5495,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6724,Z2207,Z2207⟩,⟨Z3373,(R Z7753 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z624 u29 29),Z5019,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R Z1574 u29 29),(R (R Z5788 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2547 121),(R Z6839 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R Z5196 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z1823 40),Z6138,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2743,(R Z7085 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4278 u90 90) u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1116,(R (R Z5356 u48 48) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6466,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z7494,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z446,(R Z4915 u84 84),Z446,Z446⟩,⟨Z1369,(R (R Z5618 u48 48) u107 107),Z1369,Z1369⟩,⟨Z2282,Z6747,Z2282,Z2282⟩,Z3424⟩,⟨⟨Z667,(R (R Z5053 u63 63) u127 127),Z667,Z667⟩,⟨Z1637,(R (R Z5827 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2602,Z6878,Z2602,Z2602⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5238 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1842,Z6222,Z1842,Z1842⟩,⟨(R (R Z2849 u56 56) u63 63),Z7176,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4467 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),(R Z6554 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3118 u128 128),Z7532,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z512,(R Z4939 u90 90),Z512,Z512⟩,⟨Z1389,(R Z5674 u107 107),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6769 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5859 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6899,Z2642,Z2642⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5281 u107 107),Z1023,Z1023⟩,⟨Z1871,(R Z6318 u80 80),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7298 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4599 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u56 56),(R (R Z5453 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2159,Z6650,Z2159,Z2159⟩,⟨Z3322,(R Z7595 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z582 76),Z4979,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1487 93),(R (R Z5754 u48 48) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6799,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3519⟩,⟨⟨Z811,(R Z5133 u84 84),Z811,Z811⟩,⟨(R u102 Z1743 102),Z5998,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2661,Z6946,Z2661,Z2661⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R (R (R (R Z5177 u48 48) u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1791,Z6090,Z1791,Z1791⟩,⟨Z2695,Z7054,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5321 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6406,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7413 u28 28) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4702,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R (R Z5508 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2213,Z6732,Z2213,Z2213⟩,⟨Z3380,Z7780,Z3380,Z3380⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1580 93),(R (R Z5798 u48 48) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2556,(R Z6845 u28 28),Z2556,Z2556⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z5202 u90 90),Z924,Z924⟩,⟨Z1827,Z6158,Z1827,Z1827⟩,⟨Z2761,Z7100,Z2761,Z2761⟩⟩,⟨⟨(R u102 Z293 102),(R Z4294 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1126 u118 118),(R (R Z5373 u90 90) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),Z6486,(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨(R u121 Z3046 121),Z7503,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R (R (R Z4920 u63 63) u84 84) u127 127),Z459,Z459⟩,⟨Z1374,(R Z5632 u48 48),Z1374,Z1374⟩,⟨(R u76 Z2287 76),Z6751,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3430⟩,⟨⟨Z695,(R Z5061 u84 84),Z695,Z695⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5838 u48 48),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2611 u118 118),(R Z6886 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z5245,Z973,Z973⟩,⟨Z1852,Z6238,Z1852,Z1852⟩,⟨(R u120 Z2854 120),(R Z7195 u80 80),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4510 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5398 u48 48) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6574,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7561,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4944 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1393,(R Z5687 u48 48),Z1393,Z1393⟩,⟨(R u62 Z2354 62),(R Z6780 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3488⟩,⟨⟨(R u7 Z725 7),(R Z5090 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5939,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6918,Z2646,Z2646⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5291 u63 63) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1897,(R Z6342 u80 80),Z1897,Z1897⟩,⟨(R u57 Z2943 57),Z7313,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),Z5468,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2166,Z6698,Z2166,Z2166⟩,⟨Z3326,Z7616,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z592 76),(R Z4984 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5762,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6810,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3525⟩,⟨⟨(R u1 Z825 1),(R (R Z5150 u48 48) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1750 102),Z6006,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,Z6952,Z2665,Z2665⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R (R (R Z5182 u63 63) u84 84) u127 127),Z884,Z884⟩,⟨Z1814,(R Z6110 u80 80),Z1814,Z1814⟩,⟨(R u120 Z2704 120),Z7061,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4223,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5342 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),Z6418,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7437 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4731 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5591 u48 48),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2250,Z6737,Z2250,Z2250⟩,⟨Z3386,Z7830,Z3386,Z3386⟩⟩,⟨⟨(R u93 Z644 93),(R Z5036 u48 48),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1591 93),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2573,Z6849,Z2573,Z2573⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z938,Z5212,Z938,Z938⟩,⟨(R u40 Z1831 40),Z6178,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7130 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4322,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5377 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u40 (R Z2056 u38 38) 40) u48 48) u56 56),Z6506,(R (R (R u40 (R Z2056 u38 38) 40) u48 48) u56 56),(R (R (R u40 (R Z2056 u38 38) 40) u48 48) u56 56)⟩,⟨Z3071,Z7515,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z470 76),Z4927,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1378,Z5639,Z1378,Z1378⟩,⟨Z2300,Z6756,Z2300,Z2300⟩,Z3446⟩,⟨⟨(R Z703 u110 110),(R Z5069 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),(R Z5845 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6890,Z2619,Z2619⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3939 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5269,Z980,Z980⟩,⟨Z1859,Z6258,Z1859,Z1859⟩,⟨(R Z2877 u127 127),Z7232,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4559,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6602,Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z7581,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5692 u48 48) u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6785 u80 80),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3501⟩,⟨⟨(R u71 Z748 71),(R Z5097 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,Z5966,Z1715,Z1715⟩,⟨Z2651,Z6923,Z2651,Z2651⟩,Z3696⟩⟩,⟨⟨⟨Z160,(R (R Z4127 u84 84) u90 90),Z160,Z160⟩,⟨Z1056,(R (R (R Z5297 u48 48) u63 63) u127 127),Z1056,Z1056⟩,⟨(R u102 Z1902 102),Z6358,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4645 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u120 Z1228 120),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2185 u110 110),Z6715,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3337,Z7705,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z596 76),Z4992,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5772 u48 48),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u57 Z2512 57),Z6821,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3531⟩,⟨⟨(R u65 Z843 65),(R Z5155 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1756 102),Z6026,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2670,(R Z6961 u28 28),Z2670,Z2670⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5163 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z6046,Z1767,Z1767⟩,⟨Z2681,Z6975,Z2681,Z2681⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4154 u84 84) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1072,(R (R Z5306 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u102 Z1957 102),Z6374,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2953 121),Z7337,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4658 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R Z5492 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,Z6720,Z2198,Z2198⟩,⟨Z3357,(R Z7750 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5001 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1553,(R (R Z5778 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6831,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),Z6126,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2735,(R Z7073 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R Z270 u38 38),(R Z4261 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1110,(R Z5347 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z6450,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7470 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4909 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5611,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2279,Z6744,Z2279,Z2279⟩,Z3417⟩,⟨⟨Z657,Z5043,Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5817 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2584,Z6865,Z2584,Z2584⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R Z5221 u63 63) u127 127),Z958,Z958⟩,⟨(R u40 Z1836 40),Z6202,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2825,Z7157,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4367 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),(R Z6538 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3106,(R Z7525 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R Z491 u90 90),Z4935,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,Z5670,Z1386,Z1386⟩,⟨Z2332,(R Z6764 u80 80),Z2332,Z2332⟩,Z3458⟩,⟨⟨(R u7 Z713 7),(R (R Z5076 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6895,Z2635,Z2635⟩,Z3656⟩⟩,⟨⟨⟨Z87,Z4082,Z87,Z87⟩,⟨(R Z992 u28 28),(R (R Z5276 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1867 u104 104),(R Z6302 u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7294 u80 80),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4586 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,(R Z5445 u107 107),Z1187,Z1187⟩,⟨Z2151,Z6638,Z2151,Z2151⟩,⟨Z3318,(R Z7591 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z576 76),Z4960,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1481 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6791 u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3512⟩,⟨⟨(R Z779 u12 12),(R Z5121 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1735 u38 38),Z5986,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,(R (R Z6936 u28 28) u80 80),Z2658,Z2658⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R (R Z5172 u48 48) u84 84),Z864,Z864⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨(R Z2691 u56 56),(R Z6994 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z194,(R Z4170 u84 84),Z194,Z194⟩,⟨Z1082,(R Z5317 u90 90),Z1082,Z1082⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6394,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R (R Z7401 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4671 u48 48) u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5498 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2208,Z6728,Z2208,Z2208⟩,⟨Z3375,(R Z7758 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5020 u63 63) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5789 u48 48) u107 107),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u121 Z2548 121),(R Z6840 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5198 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1824 40),Z6142,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2744,Z7088,Z2744,Z2744⟩⟩,⟨⟨(R u102 Z289 102),(R Z4283 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1119,(R Z5358 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6470,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z7497,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z447,(R Z4916 u84 84),Z447,Z447⟩,⟨Z1370,(R Z5619 u107 107),Z1370,Z1370⟩,⟨(R u76 Z2283 76),Z6748,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3425⟩,⟨⟨(R Z677 u30 30),(R (R Z5056 u63 63) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1643,(R (R Z5831 u63 63) u127 127),Z1643,Z1643⟩,⟨(R Z2607 u118 118),Z6881,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5240 u48 48),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,Z6226,Z1846,Z1846⟩,⟨(R (R Z2850 u56 56) u63 63),Z7179,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4475,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5390 u48 48) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2105,(R Z6558 u28 28),Z2105,Z2105⟩,⟨(R Z3119 u128 128),Z7548,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4940 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),Z6771,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z720 7),(R (R Z5083 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6900,Z2643,Z2643⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4094 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,(R Z5283 u107 107),Z1030,Z1030⟩,⟨(R Z1893 u38 38),(R Z6322 u80 80),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2940 57),(R Z7300 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4602 u107 107),Z334,Z334⟩,⟨(R Z1206 u56 56),(R Z5464 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2160,Z6658,Z2160,Z2160⟩,⟨Z3323,(R Z7596 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z586 76),Z4981,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1490 93),(R Z5755 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6802,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3521⟩,⟨⟨(R u1 Z814 1),(R Z5136 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),Z6001,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2662,Z6947,Z2662,Z2662⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,(R Z5178 u84 84),Z879,Z879⟩,⟨Z1797,Z6094,Z1797,Z1797⟩,⟨(R u120 Z2697 120),Z7055,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5322 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6409 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2965,(R Z7416 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4707 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5588,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2242,(R Z6733 u80 80),Z2242,Z2242⟩,⟨Z3382,Z7799,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z635 93),(R Z5029 u48 48),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),(R (R Z5800 u48 48) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2560,(R Z6846 u28 28),Z2560,Z2560⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z5203 u90 90),Z926,Z926⟩,⟨Z1828,Z6162,Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),Z7111,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R Z4308 u90 90),Z294,Z294⟩,⟨(R Z1127 u118 118),(R Z5374 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u40 (R Z2053 u38 38) 40) u56 56),Z6490,(R (R u40 (R Z2053 u38 38) 40) u56 56),(R (R u40 (R Z2053 u38 38) 40) u56 56)⟩,⟨(R u121 Z3048 121),Z7506,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4921 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1375,(R Z5634 u48 48),Z1375,Z1375⟩,⟨(R u76 Z2288 76),Z6752,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3441⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5063 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5839 u48 48),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2612 u118 118),Z6887,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,(R Z5251 u48 48),Z974,Z974⟩,⟨Z1853,Z6242,Z1853,Z1853⟩,⟨(R u120 Z2855 120),(R Z7205 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4511 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5401 u48 48) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7562,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z519,(R (R Z4945 u48 48) u90 90),Z519,Z519⟩,⟨(R u76 Z1426 76),(R Z5688 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2358 62),(R Z6782 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3489⟩,⟨⟨(R u71 Z742 71),(R Z5092 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5954,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6919,Z2647,Z2647⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1051 93),(R Z5292 u48 48),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1898 102),(R Z6346 u80 80),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2944 57),Z7314,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1222,(R (R Z5472 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2171,Z6702,Z2171,Z2171⟩,⟨Z3327,Z7627,Z3327,Z3327⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4985,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5767 u63 63) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6811,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3527⟩,⟨⟨(R u1 Z827 1),(R Z5151 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1751 102),Z6014,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2666,Z6953,Z2666,Z2666⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R Z5185 u84 84),Z887,Z887⟩,⟨(R Z1815 u107 107),Z6114,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2709 120),Z7062,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4225 u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5343 u90 90) u107 107),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6422,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7446 u28 28) u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4904 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z5592,Z1341,Z1341⟩,⟨Z2256,(R Z6738 u28 28),Z2256,Z2256⟩,⟨Z3388,Z7849,Z3388,Z3388⟩⟩,⟨⟨Z647,(R Z5037 u48 48),Z647,Z647⟩,⟨(R Z1604 u127 127),(R Z5809 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2576,Z6856,Z2576,Z2576⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z5213 u107 107),Z940,Z940⟩,⟨Z1832,Z6182,Z1832,Z1832⟩,⟨(R Z2771 u125 125),Z7145,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4331,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5378 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R Z3092 u64 64),Z7518,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z473,Z4929,Z473,Z473⟩,⟨Z1379,(R (R Z5642 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,Z3447⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5071 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1668 1),(R (R (R Z5846 u48 48) u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,(R Z6891 u28 28),Z2620,Z2620⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3947 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5270 u48 48),Z982,Z982⟩,⟨Z1860,Z6262,Z1860,Z1860⟩,⟨(R u120 Z2911 120),Z7241,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4562 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2141,Z6614,Z2141,Z2141⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7584,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z531,Z4954,Z531,Z531⟩,⟨(R (R Z1442 u84 84) u90 90),Z5693,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,(R Z6786 u80 80),Z2429,Z2429⟩,Z3503⟩,⟨⟨(R u71 Z749 71),(R Z5098 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R Z5970 u80 80),Z1720,Z1720⟩,⟨Z2652,Z6925,Z2652,Z2652⟩,Z3703⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4131 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1058 93),Z5298,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1903 102),(R Z6362 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2948 57),Z7325,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4648 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5481 u48 48),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u110 110),(R Z6716 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3351,Z7714,Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4993 u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u57 Z2518 57),Z6822,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3533⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1757 102),Z6030,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2674,Z6964,Z2674,Z2674⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z6050,Z1770,Z1770⟩,⟨Z2682,Z6976,Z2682,Z2682⟩⟩,⟨⟨(R u76 Z182 76),(R Z4159 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1076,Z5308,Z1076,Z1076⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6378,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7355 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4659 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1256 u29 29),(R (R (R Z5493 u48 48) u63 63) u127 127),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2202,(R Z6721 u28 28),Z2202,Z2202⟩,⟨Z3359,(R Z7751 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z621,(R Z5014 u48 48),Z621,Z621⟩,⟨Z1558,(R (R Z5782 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u121 Z2542 121),Z6832,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5193 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R Z6130 u28 28),Z1820,Z1820⟩,⟨Z2740,(R Z7075 u80 80),Z2740,Z2740⟩⟩,⟨⟨(R Z271 u38 38),(R Z4264 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1113,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R Z6454 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z7472 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,(R (R Z4912 u84 84) u107 107),Z436,Z436⟩,⟨(R Z1364 u28 28),Z5612,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,Z6745,Z2280,Z2280⟩,Z3420⟩,⟨⟨Z663,(R (R Z5046 u63 63) u127 127),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5821 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z6866,Z2585,Z2585⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z5235,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1837 40),Z6206,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2838,(R Z7173 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),Z4423,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z6542 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,(R Z7529 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z493,(R (R Z4936 u63 63) u127 127),Z493,Z493⟩,⟨Z1387,(R (R Z5671 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2334,Z6765,Z2334,Z2334⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R (R Z5078 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z6897,Z2637,Z2637⟩,Z3658⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,⟨(R Z994 u28 28),(R (R Z5278 u48 48) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1869 u104 104),(R (R Z6310 u28 28) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7295 u80 80),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4587 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R Z5447 u48 48),Z1193,Z1193⟩,⟨Z2154,Z6642,Z2154,Z2154⟩,⟨Z3319,(R Z7593 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z580 76),Z4961,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1484 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2451 u127 127),(R Z6792 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3515⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5131 u48 48) u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1738 u38 38),(R Z5990 u28 28),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2659,(R Z6937 u80 80),Z2659,Z2659⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R (R Z5173 u48 48) u84 84),Z873,Z873⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨(R u120 Z2693 120),Z7039,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R Z5318 u90 90) u107 107),Z1088,Z1088⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6398,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2962 121),(R Z7404 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4686,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5502 u63 63) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2209,Z6729,Z2209,Z2209⟩,⟨Z3376,(R Z7768 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z626,(R (R Z5022 u48 48) u107 107),Z626,Z626⟩,⟨(R Z1578 u63 63),(R (R (R Z5795 u63 63) u107 107) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2550 121),(R Z6841 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5199 u90 90) u107 107),Z917,Z917⟩,⟨(R u40 Z1825 40),Z6146,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2757,Z7093,Z2757,Z2757⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4286 u48 48) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1124 u118 118),(R Z5361 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),Z6471,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z7501,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z450,(R Z4917 u84 84),Z450,Z450⟩,⟨Z1372,Z5626,Z1372,Z1372⟩,⟨(R u76 Z2284 76),(R Z6749 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3427⟩,⟨⟨Z683,(R Z5058 u84 84),Z683,Z683⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5834 u63 63) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2608 u118 118),Z6884,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5241,Z969,Z969⟩,⟨Z1847,Z6230,Z1847,Z1847⟩,⟨(R Z2851 u63 63),Z7181,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4486 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z6562 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u128 128),Z7550,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4942 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,(R Z5680 u48 48),Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z6773,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3475⟩,⟨⟨(R u7 Z722 7),(R (R Z5086 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,Z6905,Z2644,Z2644⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5285 u48 48),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1894 u38 38),(R Z6334 u80 80),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2941 57),Z7307,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4614 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u56 56),(R Z5466 u48 48),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2161,Z6690,Z2161,Z2161⟩,⟨Z3324,Z7605,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z587 76),(R Z4982 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5759 u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6804,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3522⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z6002,Z1746,Z1746⟩,⟨Z2663,(R Z6949 u28 28),Z2663,Z2663⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R Z5179 u84 84),Z882,Z882⟩,⟨Z1803,Z6098,Z1803,Z1803⟩,⟨(R u120 Z2698 120),(R Z7058 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4195,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1099,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1099,Z1099⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6410 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7427 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4719 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5589 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2244,Z6734,Z2244,Z2244⟩,⟨Z3384,Z7827,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z637 93),Z5030,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5801 u48 48) u63 63) u107 107) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2567,(R Z6847 u28 28),Z2567,Z2567⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R Z5206 u90 90),Z928,Z928⟩,⟨(R u40 Z1829 40),Z6166,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7112,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),(R (R Z5375 u48 48) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R u40 (R Z2054 u38 38) 40) u48 48) u56 56),(R Z6494 u28 28),(R (R (R u40 (R Z2054 u38 38) 40) u48 48) u56 56),(R (R (R u40 (R Z2054 u38 38) 40) u48 48) u56 56)⟩,⟨(R u121 Z3059 121),(R Z7512 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4922,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1376,(R Z5636 u48 48),Z1376,Z1376⟩,⟨(R Z2289 u107 107),Z6753,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3443⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5066 u48 48) u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1659,(R Z5841 u48 48),Z1659,Z1659⟩,⟨Z2613,Z6888,Z2613,Z2613⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,Z5254,Z976,Z976⟩,⟨Z1854,Z6246,Z1854,Z1854⟩,⟨(R u120 Z2857 120),(R Z7217 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4512 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5402 u48 48) u63 63) u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6590,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),(R Z7568 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4946 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1427,(R Z5689 u48 48),Z1427,Z1427⟩,⟨(R u62 Z2367 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R (R Z5095 u48 48) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨Z2648,Z6920,Z2648,Z2648⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R Z5294 u48 48),Z1053,Z1053⟩,⟨(R u102 Z1899 102),Z6350,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2945 57),Z7318,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4623 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1223 120),(R (R Z5474 u48 48) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2177,Z6713,Z2177,Z2177⟩,⟨Z3328,Z7667,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4986,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5768 u48 48),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2507,Z6814,Z2507,Z2507⟩,Z3528⟩,⟨⟨Z833,(R Z5152 u84 84),Z833,Z833⟩,⟨Z1752,Z6018,Z1752,Z1752⟩,⟨Z2668,Z6957,Z2668,Z2668⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R (R Z5186 u63 63) u84 84) u127 127),Z897,Z897⟩,⟨(R Z1816 u107 107),Z6115,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2716 u84 84),(R Z7068 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z247,(R Z4226 u48 48),Z247,Z247⟩,⟨Z1104,(R Z5344 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1993 7),Z6434,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7452 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4905 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,(R (R Z5597 u63 63) u127 127),Z1353,Z1353⟩,⟨(R (R Z2264 u12 12) u48 48),Z6740,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3390⟩,⟨⟨Z652,(R Z5040 u48 48),Z652,Z652⟩,⟨Z1606,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨Z2579,Z6859,Z2579,Z2579⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R Z5215 u48 48),Z941,Z941⟩,⟨Z1833,Z6186,Z1833,Z1833⟩,⟨(R u62 Z2777 62),Z7152,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4342 u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5380 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z6518,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7522 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4930 u48 48),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,(R Z5665 u48 48),Z1381,Z1381⟩,⟨Z2316,Z6758,Z2316,Z2316⟩,Z3449⟩,⟨⟨Z705,(R (R (R Z5072 u63 63) u84 84) u127 127),Z705,Z705⟩,⟨(R u1 Z1669 1),(R Z5848 u48 48),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2623,Z6892,Z2623,Z2623⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,Z5271,Z983,Z983⟩,⟨Z1864,Z6278,Z1864,Z1864⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7250 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4567,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z6622,Z2145,Z2145⟩,⟨(R u126 Z3206 126),(R Z7588 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4956,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1475 93),Z5696,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2431,(R Z6787 u80 80),Z2431,Z2431⟩,Z3505⟩,⟨⟨(R u71 Z751 71),(R Z5100 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨Z2655,(R Z6932 u80 80),Z2655,Z2655⟩,Z3707⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4142 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1060 93),Z5299,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1905 102),(R Z6363 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2949 121),Z7332,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4650 u48 48),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1235,Z5482,Z1235,Z1235⟩,⟨(R Z2188 u110 110),Z6717,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3352,Z7716,Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4995 u48 48),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 Z1541 126),Z5774,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2522 57),Z6823,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3534⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z6034,Z1758,Z1758⟩,⟨Z2675,Z6971,Z2675,Z2675⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35219 ok35219)
