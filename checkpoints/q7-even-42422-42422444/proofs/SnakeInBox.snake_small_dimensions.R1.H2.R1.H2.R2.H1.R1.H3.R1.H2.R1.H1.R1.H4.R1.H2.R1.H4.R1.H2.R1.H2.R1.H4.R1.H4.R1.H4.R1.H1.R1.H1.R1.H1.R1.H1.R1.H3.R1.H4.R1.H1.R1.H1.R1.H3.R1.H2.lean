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
private def s24750 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 8486367059599694495788) (lf 548883) (lf 548883)) (node (lf 9076653868811560468630) (lf 1035953265466703958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099005867797004484) (lf 8191237178713918963774) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375485)) (node (node (lf 14161207443) (lf 1008922871206674484) (lf 14161207443) (lf 14161207443)) (node (lf 125908377215173) (lf 16442900502) (lf 125908377215173) (lf 125908377215173)) (lf 201218077835366) (lf 774704903586414620)) (node (node (lf 103364630364300) (lf 125356540198966) (lf 103364630364300) (lf 103364630364300)) (node (lf 794697) (lf 134702926594110) (lf 794697) (lf 794697)) (lf 1693419988130267224) (lf 119857237147676)) (node (node (lf 164933992292388) (lf 8634112159970596012096) (lf 164933992292388) (lf 164933992292388)) (node (lf 104576584825608357357961242) (lf 1044939576282251326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935) (lf 981901273039798312))) (node (node (node (lf 7158066364012550996100) (lf 1035922479141011500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1432179870104240182) (lf 8634103170363527299168) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 131407143526567) (lf 900819990092513334)) (node (node (lf 14295408773) (lf 1035953265466703924) (lf 14295408773) (lf 14295408773)) (node (lf 1035937878814244998) (lf 1130494776270176282) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 974947) (lf 1035913683047710748)) (node (node (lf 15235063971) (lf 1117009263874179130) (lf 15235063971) (lf 15235063971)) (node (lf 48933972254741) (lf 1103512763877933126) (lf 48933972254741) (lf 48933972254741)) (lf 1007709) (lf 94563771711528)) (node (node (lf 11879702695) (lf 13422477384) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 108861718052886) (lf 1826911) (lf 1826911)) (lf 3473749) (lf 1035951066443415592))) (node (node (node (lf 1368199) (lf 100059450884148) (lf 1368199) (lf 1368199)) (node (lf 106115557171377) (lf 137998776729622) (lf 106115557171377) (lf 106115557171377)) (lf 57731273269289) (lf 1106006)) (node (node (lf 14564139157) (lf 7822284278442500816950) (lf 14564139157) (lf 14564139157)) (node (lf 128107668906181) (lf 16845979722) (lf 128107668906181) (lf 128107668906181)) (lf 2023651) (lf 954848888547131420)) (node (node (lf 125905692565667) (lf 1053967664244621370) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232775720983) (lf 891794099207192596) (lf 52232775720983) (lf 52232775720983)) (lf 3227927) (lf 136347495333928)) (node (node (lf 3557187603) (lf 136352864600136) (lf 3557187603) (lf 3557187603)) (node (lf 15101313240) (lf 882806693040783396) (lf 15101313240) (lf 15101313240)) (lf 3514795) (lf 954857684640104492))) (node (node (node (lf 1433735) (lf 475188) (lf 1433735) (lf 1433735)) (node (lf 15235375299) (lf 138003205914712) (lf 15235375299) (lf 15235375299)) (lf 1925227) (lf 900805692213231644)) (node (node (lf 711654513434574986) (lf 9150539923744552026166) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15772246211) (lf 1130496976098770982) (lf 15772246211) (lf 15772246211)) (lf 2007253) (lf 9150485866255372320796)) (node (node (lf 162734700568612) (lf 8634031095177303195712) (lf 162734700568612) (lf 162734700568612)) (node (lf 66526426865737) (lf 1044925282631090212) (lf 66526426865737) (lf 66526426865737)) (lf 3457325) (lf 123151745237032)) (node (node (lf 105015777091763) (lf 8634103163766457532500) (lf 105015777091763) (lf 105015777091763)) (node (lf 15772442819) (lf 7969885246033140170794) (lf 15772442819) (lf 15772442819)) (lf 3482023) (lf 8633895976193365557292)))) (node (node (node (node (lf 1138821) (lf 8265042159511796252716) (lf 1138821) (lf 1138821)) (node (lf 16711688377) (lf 15435874390) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867796758692) (lf 8191327250706466537534) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3473789)) (node (node (lf 1220629) (lf 14227767348) (lf 1220629) (lf 1220629)) (node (lf 15369543813) (lf 1130496975025029142) (lf 15369543813) (lf 15369543813)) (lf 16040911055) (lf 8633850931400998748188)) (node (node (lf 12819095707) (lf 900825483422728250) (lf 12819095707) (lf 12819095707)) (node (lf 6107603027) (lf 138003608961118) (lf 6107603027) (lf 6107603027)) (lf 1121531563521933528) (lf 123155772080156)) (node (node (lf 95119232770189) (lf 954873077937373256) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245001371) (lf 972886380290703430) (lf 122610245001371) (lf 122610245001371)) (lf 3506497) (lf 1053958868151468072))) (node (node (node (lf 9463472261) (lf 8412724198492798189612) (lf 9463472261) (lf 9463472261)) (node (lf 864796144030826654) (lf 126458870415456) (lf 864796144030826654) (lf 864796144030826654)) (lf 9076870068535266394310) (lf 1035933476740448320)) (node (node (lf 152837887811602) (lf 15704342580) (lf 152837887811602) (lf 152837887811602)) (node (lf 4899528773) (lf 1130525562596212762) (lf 4899528773) (lf 4899528773)) (lf 1007699) (lf 7379517370382741323804)) (node (node (lf 12013887651) (lf 128649974693946) (lf 12013887651) (lf 12013887651)) (node (lf 102762974708232082422267924) (lf 1130525566756962392) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007229) (lf 1053936877918584872)) (node (node (lf 12819226795) (lf 8486511190180933402696) (lf 12819226795) (lf 12819226795)) (node (lf 123160269373646) (lf 12349374500) (lf 123160269373646) (lf 123160269373646)) (lf 3408215) (lf 1053967664244621352))) (node (node (node (lf 1155211) (lf 981884780365135924) (lf 1155211) (lf 1155211)) (node (lf 106115624272048) (lf 134701181370404) (lf 106115624272048) (lf 106115624272048)) (lf 66527500509225) (lf 1117015861950873696)) (node (node (lf 118759605059732) (lf 7822320307239519846454) (lf 118759605059732) (lf 118759605059732)) (node (lf 1044953874296258756) (lf 16846143582) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 2056403) (lf 7379562406379015110684)) (node (node (lf 125355399856260) (lf 15704342586) (lf 125355399856260) (lf 125355399856260)) (node (lf 65426780905495) (lf 891795198718820374) (lf 65426780905495) (lf 65426780905495)) (lf 3195163) (lf 900819985864507432)) (node (node (lf 12282388627) (lf 1035944469373567060) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 8191210142822503530532) (lf 7181475939) (lf 7181475939)) (lf 3457381) (lf 1026915279751774252))) (node (node (node (lf 1695919) (lf 981890277923356724) (lf 1695919) (lf 1695919)) (node (lf 55531042021443) (lf 138004682309742) (lf 55531042021443) (lf 55531042021443)) (lf 109412288176133265261609002) (lf 1008892084880736284)) (node (node (lf 981871590588432522) (lf 1026920777310191670) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713357) (lf 1130525563401519142) (lf 13624713357) (lf 13624713357)) (lf 8121147447) (lf 8412670146501176623132)) (node (node (lf 1342130966965346338) (lf 1026926274868330560) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15101272277) (lf 12349472904) (lf 15101272277) (lf 15101272277)) (lf 3424565) (lf 954868679756480552)) (node (node (lf 105015777091735) (lf 126458065109076) (lf 105015777091735) (lf 105015777091735)) (node (lf 59930162520101) (lf 999917876343980120) (lf 59930162520101) (lf 59930162520101)) (lf 3506547) (lf 954857684640153644)))) (node (node (node (node (lf 1204359) (lf 8043735273822407524396) (lf 1204359) (lf 1204359)) (node (lf 11585104751532957909018) (lf 123159932829786) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731273252903) (lf 8191327255104513048646) (lf 57731273252903) (lf 57731273252903)) (lf 109960223064104)) (node (node (lf 46732801187861) (lf 704564) (lf 46732801187861) (lf 46732801187861)) (node (lf 56629748359235) (lf 1130514567211335702) (lf 56629748359235) (lf 56629748359235)) (lf 1076488969238724782) (lf 85765799706652)) (node (node (lf 14966841503) (lf 12885426234) (lf 14966841503) (lf 14966841503)) (node (lf 14295916739) (lf 1130514569895690302) (lf 14295916739) (lf 14295916739)) (lf 1121530463204868280) (lf 8634112140179386712092)) (node (node (lf 103915728511117) (lf 8486457146985404858440) (lf 103915728511117) (lf 103915728511117)) (node (lf 1126021967331803290) (lf 1044953869933412440) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211591) (lf 123151745466408))) (node (node (node (lf 10000375941) (lf 123156845821996) (lf 10000375941) (lf 10000375941)) (node (lf 864796144030826654) (lf 9150621013826612281444) (lf 864796144030826654) (lf 864796144030826654)) (lf 9076870068535266164902) (lf 13422878792)) (node (node (lf 819742003734659206) (lf 100061329965110) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5973286981) (lf 16845684774) (lf 5973286981) (lf 5973286981)) (lf 679987) (lf 8264961085922410414108)) (node (node (lf 55528894275619) (lf 1053962166686400570) (lf 55528894275619) (lf 55528894275619)) (node (lf 117112149942421) (lf 1130531064717836382) (lf 117112149942421) (lf 117112149942421)) (lf 3260675) (lf 3892740136)) (node (node (lf 16040583343) (lf 8486529204579442917448) (lf 16040583343) (lf 16040583343)) (node (lf 123160269275294) (lf 14899675230) (lf 123160269275294) (lf 123160269275294)) (lf 3391835) (lf 1117019159478976552))) (node (node (node (lf 95118293049477) (lf 1116992771199516724) (lf 95118293049477) (lf 95118293049477)) (node (lf 13356277955) (lf 16443113608) (lf 13356277955) (lf 13356277955)) (lf 16712016103) (lf 15436144742)) (node (node (lf 50031738724379) (lf 9150485880549023481910) (lf 50031738724379) (lf 50031738724379)) (node (lf 1044953874296258696) (lf 1103473179177041956) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1728691) (lf 8412580074508629049372)) (node (node (lf 127005875298467) (lf 8265042170506912530496) (lf 127005875298467) (lf 127005875298467)) (node (lf 53332287348821) (lf 1507464) (lf 53332287348821) (lf 53332287348821)) (lf 3490077) (lf 1026920777309929512)) (node (node (lf 1387172460461703188) (lf 8265123246295321624660) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181459491) (lf 8560262117887677497380) (lf 7181459491) (lf 7181459491)) (lf 3408231) (lf 819749694074175532))) (node (node (node (lf 1812111379) (lf 12885426228) (lf 1812111379) (lf 1812111379)) (node (lf 13490495683) (lf 16442884116) (lf 13490495683) (lf 13490495683)) (lf 1126030764498763978) (lf 1116978477548240924)) (node (node (lf 156136825397274) (lf 8412697182392592056374) (lf 156136825397274) (lf 156136825397274)) (node (lf 13557596300) (lf 1130507971483648042) (lf 13557596300) (lf 13557596300)) (lf 16712130791) (lf 1008892084881113116)) (node (node (lf 1053937981860438154) (lf 119859653066816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 136904298930377) (lf 104465953783870) (lf 136904298930377) (lf 136904298930377)) (lf 3359031) (lf 1053947873035026472)) (node (node (lf 135802102669463) (lf 1008926169741606998) (lf 135802102669463) (lf 135802102669463)) (node (lf 107598678076773038304280644) (lf 1071961177267748926) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408249) (lf 1035922479140782124)))) (node (node (node (node (lf 1597579) (lf 9150539918246993887276) (lf 1597579) (lf 1597579)) (node (lf 12684992669) (lf 126458467762266) (lf 12684992669) (lf 12684992669)) (lf 108203214755541699262988326) (lf 1138728)) (node (node (lf 14295408787) (lf 14630469684) (lf 14295408787) (lf 14295408787)) (node (lf 113812943986883) (lf 1103509462121775126) (lf 113812943986883) (lf 113812943986883)) (lf 1949872) (lf 85767678754844)) (node (node (lf 3422871587) (lf 13422362682) (lf 3422871587) (lf 3422871587)) (node (lf 981901281160872082) (lf 1130514570432561222) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007675) (lf 819749693805658152)) (node (node (lf 846773498580123788) (lf 1008916274136924232) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6241869853) (lf 118759068106840) (lf 6241869853) (lf 6241869853)) (lf 3178833) (lf 1008926169741606952))) (node (node (node (lf 13221666949) (lf 8634112148975479734316) (lf 13221666949) (lf 13221666949)) (node (lf 21475369022) (lf 128658296356966) (lf 21475369022) (lf 21475369022)) (lf 57731273498697) (lf 14228185172)) (node (node (lf 12416376969) (lf 1035927976698921014) (lf 12416376969) (lf 12416376969)) (node (lf 119310502125765) (lf 2056376) (lf 119310502125765) (lf 119310502125765)) (lf 2007267) (lf 9150404801462079504412)) (node (node (lf 29140078338053) (lf 1053965465221333050) (lf 29140078338053) (lf 29140078338053)) (node (lf 9002984002601856041108) (lf 675621317093015572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567) (lf 5771788328)) (node (node (lf 105564995961004) (lf 9150620998433449492552) (lf 105564995961004) (lf 105564995961004)) (node (lf 1585320401457348696) (lf 127556637229126) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375457) (lf 819749693805723692))) (node (node (node (lf 774704907278172292) (lf 119852807700532) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 13624729795) (lf 138001863737412) (lf 13624729795) (lf 13624729795)) (lf 15638241481) (lf 85765396955164)) (node (node (lf 87421711769747) (lf 8265096208204882935862) (lf 87421711769747) (lf 87421711769747)) (node (lf 181426532737090) (lf 1103490771363348516) (lf 181426532737090) (lf 181426532737090)) (lf 958549) (lf 7822320292945868685340)) (node (node (lf 1035927981531652230) (lf 954868679890862144) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 66526963769431) (lf 15570370664) (lf 66526963769431) (lf 66526963769431)) (lf 3522857) (lf 12214255656)) (node (node (lf 30239992635415) (lf 8634085149367948017748) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789603) (lf 7969885243834116915238) (lf 15369789603) (lf 15369789603)) (lf 3391851) (lf 819749695953223724))) (node (node (node (lf 10403094675) (lf 1117002666804314164) (lf 10403094675) (lf 10403094675)) (node (lf 125908377182403) (lf 1103500665894404116) (lf 125908377182403) (lf 125908377182403)) (lf 7315742821) (lf 774704901707366428)) (node (node (lf 103914386186381) (lf 9150593966940080570422) (lf 103914386186381) (lf 103914386186381)) (node (lf 16040714443) (lf 1130534359763107882) (lf 16040714443) (lf 16040714443)) (lf 2039929) (lf 8265123215508996046876)) (node (node (lf 164929764409380) (lf 9150593972437638709312) (lf 164929764409380) (lf 164929764409380)) (node (lf 1117015867454554312) (lf 127555697967208) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391803) (lf 1035937872303685672)) (node (node (lf 9076653869361651925158) (lf 1026943867054456918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304034852) (lf 972886383511928902) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506553) (lf 7822284272944942678060))))) (node (node (node (node (node (lf 548899) (lf 8633941012189639344172) (lf 548899) (lf 548899)) (node (lf 12953526455) (lf 1053967664244621398) (lf 12953526455) (lf 12953526455)) (node (lf 1099005867797004452) (lf 7969885257028256448574) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391869)) (node (node (lf 12013756563) (lf 1026937269984591924) (lf 12013756563) (lf 12013756563)) (node (lf 117111478853765) (lf 16845553686) (lf 117111478853765) (lf 117111478853765)) (lf 16040943847) (lf 8043555121041219354652)) (node (node (lf 846763051944411276) (lf 126456051843126) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 22549364808) (lf 138001461477438) (lf 22549364808) (lf 22549364808)) (lf 136905775456441) (lf 8412724189696705167388)) (node (node (lf 97318390292645) (lf 126456722931776) (lf 97318390292645) (lf 97318390292645)) (node (lf 104576584816600607743361050) (lf 891820487486259268) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375425) (lf 1008922871206674472))) (node (node (node (lf 1089541) (lf 11543429164) (lf 1089541) (lf 1089541)) (node (lf 174826577150006) (lf 9150612004428334268512) (lf 174826577150006) (lf 174826577150006)) (lf 135805726941383) (lf 12214919222)) (node (node (lf 117108525670533) (lf 1117018059967332404) (lf 117108525670533) (lf 117108525670533)) (node (lf 1035941177416278150) (lf 138001058578458) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974931) (lf 10469408796)) (node (node (lf 11476983971) (lf 14227767354) (lf 11476983971) (lf 11476983971)) (node (lf 51132995510293) (lf 1130534361642156102) (lf 51132995510293) (lf 51132995510293)) (lf 893021) (lf 1008900880973791272)) (node (node (lf 12819243183) (lf 8265123239698251857992) (lf 12819243183) (lf 12819243183)) (node (lf 53332690034775) (lf 7969741119849947774998) (lf 53332690034775) (lf 53332690034775)) (lf 3490133) (lf 1117015860944044072))) (node (node (node (lf 1630343) (lf 864791188308672564) (lf 1630343) (lf 1630343)) (node (lf 869299194305118384) (lf 137999045165082) (lf 869299194305118384) (lf 869299194305118384)) (lf 66527500738633) (lf 1138774)) (node (node (lf 14564139145) (lf 864791189785149494) (lf 14564139145) (lf 14564139145)) (node (lf 119310502109321) (lf 16443441240) (lf 119310502109321) (lf 119310502109321)) (lf 2023635) (lf 1053928081825677340)) (node (node (lf 125905692565637) (lf 15301640250) (lf 125905692565637) (lf 125905692565637)) (node (lf 48934106488855) (lf 999880490264281108) (lf 48934106488855) (lf 48934106488855)) (lf 3277079) (lf 426024)) (node (node (lf 3959873587) (lf 981901273039814740) (lf 3959873587) (lf 3959873587)) (node (lf 1843416) (lf 891813892295540772) (lf 1843416) (lf 1843416)) (lf 3375461) (lf 94563771777068))) (node (node (node (lf 1695879) (lf 900825483422728244) (lf 1695879) (lf 1695879)) (node (lf 8338874188302428700867) (lf 138003608567902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 59930565173323) (lf 954848888546983964)) (node (node (lf 8043492070650799079562) (lf 116560447045686) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15772377291) (lf 1130507971215212582) (lf 15772377291) (lf 15772377291)) (lf 2023543) (lf 109961632350236)) (node (node (lf 1400875) (lf 9150539929242110165056) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 101166210940966) (lf 66526963769417) (lf 66526963769417)) (lf 3522861) (lf 128649974464552)) (node (node (lf 101717107957927) (lf 9150611997831264501844) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772442787) (lf 104465954111550) (lf 15772442787) (lf 15772442787)) (lf 3359091) (lf 100067101294636)))) (node (node (node (node (lf 1204357) (lf 8486403088396713525292) (lf 1204357) (lf 1204357)) (node (lf 136352328261814) (lf 16643981398) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892455) (lf 7969885260326791331908) (lf 1892455) (lf 1892455)) (lf 3506557)) (node (node (lf 29139004465171) (lf 123151745466420) (lf 29139004465171) (lf 29139004465171)) (node (lf 125908377182341) (lf 1130507970141470742) (lf 125908377182341) (lf 125908377182341)) (lf 16040911023) (lf 9150359765465805717532)) (node (node (lf 14966579355) (lf 981890277923356730) (lf 14966579355) (lf 14966579355)) (node (lf 6107619411) (lf 134705745166440) (lf 6107619411) (lf 6107619411)) (lf 1121531563521933496) (lf 8486529180390187106332)) (node (node (lf 103915460059277) (lf 8043735289215570313288) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410684874907) (lf 999907978054975558) (lf 120410684874907) (lf 120410684874907)) (lf 3522881) (lf 1117009263874179112))) (node (node (node (lf 10000343173) (lf 8486511174787770613804) (lf 10000343173) (lf 10000343173)) (node (lf 105565935550638) (lf 9150639026026098540640) (lf 105565935550638) (lf 105565935550638)) (lf 9076870068535266394278) (lf 12886007872)) (node (node (lf 10671546515) (lf 16643981364) (lf 10671546515) (lf 10671546515)) (node (lf 57729259987013) (lf 1130531060154433562) (lf 57729259987013) (lf 57729259987013)) (lf 1007667) (lf 7822239228152575868956)) (node (node (lf 15235113123) (lf 136347495612474) (lf 15235113123) (lf 15235113123)) (node (lf 102762974726246480931749908) (lf 1103509466550960216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16779215036) (lf 1116987273641295912)) (node (node (lf 16040452267) (lf 8634085142770878251080) (lf 16040452267) (lf 16040452267)) (node (lf 1008928926708908190) (lf 118758262374436) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424599) (lf 1117018059967332392))) (node (node (node (lf 1269899) (lf 1008906378532012084) (lf 1269899) (lf 1269899)) (node (lf 106115490054320) (lf 137999716253732) (lf 106115490054320) (lf 106115490054320)) (lf 15638257893) (lf 15033491552)) (node (node (lf 118759605059720) (lf 900819986804178998) (lf 118759605059720) (lf 118759605059720)) (node (lf 972888033719779464) (lf 16443572328) (lf 972888033719779464) (lf 972888033719779464)) (lf 2056371) (lf 7822284264148849655836)) (node (node (lf 125355869642884) (lf 16643981370) (lf 125355869642884) (lf 125355869642884)) (node (lf 103367511432038939215151174) (lf 11006967844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293467) (lf 954863182198259752)) (node (node (lf 100067571941522) (lf 1053958868151484500) (lf 100067571941522) (lf 100067571941522)) (node (lf 6778806339) (lf 8191246171619522560036) (lf 6778806339) (lf 6778806339)) (lf 3506533) (lf 1035922479140732972))) (node (node (node (lf 927837191354269830) (lf 1008911876090232884) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 55531042054213) (lf 2056332) (lf 55531042054213) (lf 55531042054213)) (lf 109412288176133265261412394) (lf 1026906483658653724)) (node (node (lf 1286173) (lf 1116992771199778870) (lf 1286173) (lf 1286173)) (node (lf 1654980) (lf 1103512761730449446) (lf 1654980) (lf 1654980)) (lf 7986798679) (lf 8634031075386093895708)) (node (node (lf 129204227498147) (lf 12885606464) (lf 129204227498147) (lf 129204227498147)) (node (lf 136903762026697) (lf 107763951796292) (lf 136903762026697) (lf 136903762026697)) (lf 3473717) (lf 105558888153128)) (node (node (lf 135802505339063) (lf 9150639019429028773972) (lf 135802505339063) (lf 135802505339063)) (node (lf 59930430971973) (lf 891817192172601406) (lf 59930430971973) (lf 59930430971973)) (lf 3539315) (lf 94563771826220)))) (node (node (node (node (lf 1335431) (lf 8265096202707324796972) (lf 1335431) (lf 1335431)) (node (lf 11585104749883086422042) (lf 8634103167064992415834) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029808136231) (lf 8560262136579375169606) (lf 61029808136231) (lf 61029808136231)) (lf 9060401192)) (node (node (lf 46732801122309) (lf 1008926169741606964) (lf 46732801122309) (lf 46732801122309)) (node (lf 56630687899719) (lf 1103500666028621846) (lf 56630687899719) (lf 56630687899719)) (lf 16040927409) (lf 864776894657495068)) (node (node (lf 999903581552459926) (lf 981894675969933370) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14295916691) (lf 1130525565012131902) (lf 14295916691) (lf 14295916691)) (lf 2056315) (lf 126454307012636)) (node (node (lf 103915460010125) (lf 9150539933640156676168) (lf 103915460010125) (lf 103915460010125)) (node (lf 1126020317460381850) (lf 1044957168468295774) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342663) (lf 125351037157416))) (node (node (node (lf 11074117765) (lf 8486529189186280128556) (lf 11074117765) (lf 11074117765)) (node (lf 105015575691422) (lf 126459138850916) (lf 105015575691422) (lf 105015575691422)) (lf 9076870067985174806694) (lf 116557292945492)) (node (node (lf 10134659209) (lf 981884780365168694) (lf 10134659209) (lf 10134659209)) (node (lf 7047028805) (lf 16845717546) (lf 7047028805) (lf 7047028805)) (lf 111830139851395718072385586) (lf 8412535038512355262492)) (node (node (lf 29140078370853) (lf 14630469690) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311307415701) (lf 1130534363252768862) (lf 119311307415701) (lf 119311307415701)) (lf 3416479) (lf 105557411659816)) (node (node (lf 11879702701) (lf 9150611991234194735176) (lf 11879702701) (lf 11879702701)) (node (lf 122610177917086) (lf 118760007204926) (lf 122610177917086) (lf 122610177917086)) (lf 3440987) (lf 15435874344))) (node (node (node (lf 10537246853) (lf 12214255668) (lf 10537246853) (lf 10537246853)) (node (lf 13624713411) (lf 16845766792) (lf 13624713411) (lf 13624713411)) (lf 15638257865) (lf 15704580202)) (node (node (lf 1270046982634954770) (lf 109963377180726) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1044953874296242312) (lf 1103475378200330276) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9224480056518695862450) (lf 8486367050803601473564)) (node (node (lf 819750800901554310) (lf 8412616123096857378880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48934106603593) (lf 13154451524) (lf 48934106603593) (lf 48934106603593)) (lf 3522845) (lf 1035927976698888232)) (node (node (lf 11363716796102272647188) (lf 9150566961834990714964) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15504023779) (lf 101166882275366) (lf 15504023779) (lf 15504023779)) (lf 3457383) (lf 7084369473998944649260))) (node (node (node (lf 5570207763) (lf 981894675969933364) (lf 5570207763) (lf 5570207763)) (node (lf 117111478853827) (lf 1103472078591655956) (lf 117111478853827) (lf 117111478853827)) (lf 1126030764498763946) (lf 10469310492)) (node (node (lf 1279072873654468628) (lf 119858981978166) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1605772) (lf 1130512369530224682) (lf 1605772) (lf 1605772)) (lf 16712130743) (lf 1035913683047989276)) (node (node (lf 1053936882281627786) (lf 8412724209487914467392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101272265) (lf 107764488667204) (lf 15101272265) (lf 15101272265)) (lf 3408183) (lf 12885426216)) (node (node (lf 105015642742935) (lf 1035947767908483158) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678076773038304280612) (lf 891820490707484740) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424633) (lf 1053936877918699564)))) (node (node (node (node (lf 1335443) (lf 116559775957036) (lf 1335443) (lf 1335443)) (node (lf 105565801250972) (lf 128657491050586) (lf 105565801250972) (lf 105565801250972)) (lf 128108608643239) (lf 900814492534374444)) (node (node (lf 117108525670547) (lf 1026943867054456884) (lf 117108525670547) (lf 117108525670547)) (node (lf 127007083520195) (lf 1130531059885998102) (lf 127007083520195) (lf 127007083520195)) (lf 15973810352) (lf 981870486713958428)) (node (node (lf 11208532131) (lf 1026937269984591930) (lf 11208532131) (lf 11208532131)) (node (lf 1744981) (lf 1103500669249847366) (lf 1744981) (lf 1744981)) (lf 2056427) (lf 94561892663336)) (node (node (lf 846771849111306380) (lf 1026930672914841672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510321749) (lf 127555697999976) (lf 6510321749) (lf 6510321749)) (lf 3375445) (lf 1026940568519524392))) (node (node (node (lf 13221798021) (lf 126455380754476) (lf 13221798021) (lf 13221798021)) (node (lf 2621505) (lf 136354877866086) (lf 2621505) (lf 2621505)) (lf 57731273498665) (lf 119855827861590)) (node (node (lf 14563860617) (lf 1053942375476838454) (lf 14563860617) (lf 14563860617)) (node (lf 128106595147973) (lf 16845881406) (lf 128106595147973) (lf 128106595147973)) (lf 2007251) (lf 100066027552796)) (node (node (lf 55528894341157) (lf 1117015860944044090) (lf 55528894341157) (lf 55528894341157)) (node (lf 1098995421161226388) (lf 9933226004) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3383707) (lf 119852807651368)) (node (node (lf 1466419) (lf 126457259802696) (lf 1466419) (lf 1466419)) (node (lf 15101313240) (lf 8560036937906308562980) (lf 15101313240) (lf 15101313240)) (lf 3408225) (lf 94561892728876))) (node (node (node (lf 1302667) (lf 123151745237044) (lf 1302667) (lf 1302667)) (node (lf 14161600707) (lf 138001997955142) (lf 14161600707) (lf 14161600707)) (lf 136904835899593) (lf 819740897712603164)) (node (node (lf 120407194837147) (lf 8412670160794827784246) (lf 120407194837147) (lf 120407194837147)) (node (lf 14698537163) (lf 1103500666968145956) (lf 14698537163) (lf 14698537163)) (lf 958517) (lf 900805693153017884)) (node (node (lf 57727112241189) (lf 8265096213702441074752) (lf 57727112241189) (lf 57727112241189)) (node (lf 66526426882121) (lf 96768030212132) (lf 66526426882121) (lf 66526426882121)) (lf 3195179) (lf 109955995090984)) (node (node (lf 34638307581975) (lf 9150593983432754987092) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772475619) (lf 8560181054193896308774) (lf 15772475619) (lf 15772475619)) (lf 3457387) (lf 8264961094718503436332))) (node (node (node (lf 12013707411) (lf 13422362676) (lf 12013707411) (lf 12013707411)) (node (lf 14295834821) (lf 1103509461987557396) (lf 14295834821) (lf 14295834821)) (lf 7315742765) (lf 7084324429206577840156)) (node (node (lf 103914386137229) (lf 123157516910646) (lf 103914386137229) (lf 103914386137229)) (node (lf 14966972615) (lf 16443179184) (lf 14966972615) (lf 14966972615)) (lf 13872496543863466164312) (lf 8412697168098940895260)) (node (node (lf 1351139264859291684) (lf 123158187999296) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1794139) (lf 130854232850542) (lf 1794139) (lf 1794139)) (lf 3440955) (lf 1117002666804314152)) (node (node (lf 9076653869361651925142) (lf 1053965465221333078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108474425541) (lf 1044943977549987910) (lf 128108474425541) (lf 128108474425541)) (lf 3539321) (lf 864785692227010604))))) (node (node (node (node (node (lf 1161964990027153412) (lf 105564659515436) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 136902151184567) (lf 1117018059967332438) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003056068993060733092) (lf 8191246185913173721150) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3416479)) (node (node (lf 14161240211) (lf 1035944469373550644) (lf 14161240211) (lf 14161240211)) (node (lf 15369674949) (lf 1103472078725873686) (lf 15369674949) (lf 15369674949)) (lf 16040943823) (lf 8412490002516081475612)) (node (node (lf 103364630315148) (lf 128655075131446) (lf 103364630315148) (lf 103364630315148)) (node (lf 1728595) (lf 138002266783818) (lf 1728595) (lf 1728595)) (lf 136905775325369) (lf 8486511165991677591580)) (node (node (lf 103915728511147) (lf 128655746220096) (lf 103915728511147) (lf 103915728511147)) (node (lf 122610245066955) (lf 972885280779075652) (lf 122610245066955) (lf 122610245066955)) (lf 3408193) (lf 1026937269984591912))) (node (node (node (lf 2483200005) (lf 8265123224305089069100) (lf 2483200005) (lf 2483200005)) (node (lf 106115691372719) (lf 125359358771296) (lf 106115691372719) (lf 106115691372719)) (lf 135805726941351) (lf 128652189450298)) (node (node (lf 954848892909928580) (lf 15301640244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1035941177349128326) (lf 1130507970409906202) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974899) (lf 819740897981153308)) (node (node (lf 12013854883) (lf 123151745466426) (lf 12013854883) (lf 12013854883)) (node (lf 102762974726248130400632900) (lf 1130534361910591562) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1711434936395595868) (lf 1026915279751708712)) (node (node (lf 16040468655) (lf 9150566955237920948296) (lf 16040468655) (lf 16040468655)) (node (lf 123710025195727) (lf 101166882177050) (lf 123710025195727) (lf 123710025195727)) (lf 3539285) (lf 15033172008))) (node (node (node (lf 13490004101) (lf 954863182198259764) (lf 13490004101) (lf 13490004101)) (node (lf 106115624304824) (lf 2007176) (lf 106115624304824) (lf 106115624304824)) (lf 66527500738601) (lf 14630838362)) (node (node (lf 101165137297544) (lf 8486367065097252634678) (lf 101165137297544) (lf 101165137297544)) (node (lf 128106595131529) (lf 16846094424) (lf 128106595131529) (lf 128106595131529)) (lf 2023603) (lf 1116978477548388380)) (node (node (lf 94569074278532) (lf 1053968763756265530) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834326425623) (lf 1044916486538067988) (lf 47834326425623) (lf 47834326425623)) (lf 3326231) (lf 100059450884136)) (node (node (lf 3691405347) (lf 1008922871206690900) (lf 3691405347) (lf 3691405347)) (node (lf 1859683) (lf 972878685588357156) (lf 1859683) (lf 1859683)) (lf 3391845) (lf 981879282806980652))) (node (node (node (lf 1433759) (lf 954868679756480564) (lf 1433759) (lf 1433759)) (node (lf 1613893) (lf 134705744773224) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 85767678656540)) (node (node (lf 981871590655615114) (lf 981884780365398070) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 129207314768067) (lf 1103490771497566246) (lf 129207314768067) (lf 129207314768067)) (lf 8121147495) (lf 8043735265026314502172)) (node (node (lf 58827831877675) (lf 116561118134336) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709622493385) (lf 891803994811842598) (lf 123709622493385) (lf 123709622493385)) (lf 3375413) (lf 136347495383080)) (node (node (lf 101717107957911) (lf 125358553464916) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 118759605272664) (lf 1876069) (lf 1876069)) (lf 3391859) (lf 864785690750566444)))) (node (node (node (node (lf 1335429) (lf 9150485875051465343020) (lf 1335429) (lf 1335429)) (node (lf 34638576050203) (lf 8412724223781565628506) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616135) (lf 8560181070686570725444) (lf 61029942616135) (lf 61029942616135)) (lf 3539325)) (node (node (lf 46731190509587) (lf 126450683002932) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412670170696942895236) (lf 1103490770423824406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407411994831) (lf 94568469331996)) (node (node (lf 12819095703) (lf 1008911876090232890) (lf 12819095703) (lf 12819095703)) (node (lf 5839151171) (lf 138004280049768) (lf 5839151171) (lf 5839151171)) (lf 1121531563521802424) (lf 8634103132980131954716)) (node (node (lf 103915728511141) (lf 8265096218100487585864) (lf 103915728511141) (lf 103915728511141)) (node (lf 1126021967331868874) (lf 1044943974328762438) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3547567) (lf 14227767336))) (node (node (node (lf 11074084997) (lf 8634085127377715462188) (lf 11074084997) (lf 11074084997)) (node (lf 105565935550622) (lf 128657893703776) (lf 105565935550622) (lf 105565935550622)) (lf 8781695141208057757862) (lf 109960223178824)) (node (node (lf 12282159251) (lf 900819985864540214) (lf 12282159251) (lf 12282159251)) (node (lf 5973286983) (lf 16443015204) (lf 5973286983) (lf 5973286983)) (lf 811091) (lf 819740899860201500)) (node (node (lf 8338730055520019054755) (lf 704570) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 102762974726248130400518164) (lf 1044953869060997208) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3162371) (lf 11543085096)) (node (node (lf 12819226791) (lf 9150593976835685220424) (lf 12819226791) (lf 12819226791)) (node (lf 123160269373598) (lf 12349390886) (lf 123160269373598) (lf 123160269373598)) (lf 3490135) (lf 15301640232))) (node (node (node (lf 1400971) (lf 1026920777309929524) (lf 1400971) (lf 1400971)) (node (lf 4765294659) (lf 137999850471462) (lf 4765294659) (lf 4765294659)) (lf 136904835916005) (lf 15301927012)) (node (node (lf 118759605043336) (lf 8265042165009354391606) (lf 118759605043336) (lf 118759605043336)) (node (lf 1044945627757707400) (lf 16846225512) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1859795) (lf 864776896133988380)) (node (node (lf 1368103) (lf 7822320312737077985344) (lf 1368103) (lf 1368103)) (node (lf 103367511405016791359471638) (lf 11141185574) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391773) (lf 100061329932328)) (node (node (lf 29140480991253) (lf 1117009263874195540) (lf 29140480991253) (lf 29140480991253)) (node (lf 7181492323) (lf 8560181053094384680996) (lf 7181492323) (lf 7181492323)) (lf 3539301) (lf 1116987273641361452))) (node (node (node (lf 1204243) (lf 1026926274868150324) (lf 1204243) (lf 1204243)) (node (lf 11953868501719538221060) (lf 138001461116990) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 109412288167125515646877738) (lf 1035913683047612444)) (node (node (lf 51129237069845) (lf 12214517814) (lf 51129237069845) (lf 51129237069845)) (node (lf 13557596300) (lf 1130534359494672422) (lf 13557596300) (lf 13557596300)) (lf 7986798647) (lf 116558702215196)) (node (node (lf 783720904639398026) (lf 8412697187890150195264) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14564368585) (lf 108863463424070) (lf 14564368585) (lf 14564368585)) (lf 3506485) (lf 1026926274868150312)) (node (node (lf 101717107859607) (lf 128657088397396) (lf 101717107859607) (lf 101717107859607)) (node (lf 59930430971941) (lf 999903583229689918) (lf 59930430971941) (lf 59930430971941)) (lf 3252619) (lf 981879282807029804)))) (node (node (node (node (lf 1597575) (lf 8412670155297269645356) (lf 1597575) (lf 1597575)) (node (lf 12953559213) (lf 125358956118106) (lf 12953559213) (lf 12953559213)) (lf 108203214782563847118798918) (lf 123154362794024)) (node (node (lf 10182981046450943836164) (lf 1026940568519524404) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1468220762355195970) (lf 1103503964563554326) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1949928) (lf 900805692213329948)) (node (node (lf 2617548835) (lf 1035937872303685690) (lf 2617548835) (lf 2617548835)) (node (lf 14698569923) (lf 1103500669115629636) (lf 14698569923) (lf 14698569923)) (lf 1007723) (lf 128653330300956)) (node (node (lf 846773498580123812) (lf 116561655005256) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510321755) (lf 1507468) (lf 6510321755) (lf 6510321755)) (lf 3457353) (lf 136347495612456))) (node (node (node (lf 13221601413) (lf 9150611975841031946284) (lf 13221601413) (lf 13221601413)) (node (lf 1581121) (lf 128658162139236) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 1008922873824018516)) (node (node (lf 12416376981) (lf 1008906378532044854) (lf 12416376981) (lf 12416376981)) (node (lf 7047159881) (lf 2056368) (lf 7047159881) (lf 7047159881)) (lf 2023669) (lf 8486322014807327686684)) (node (node (lf 55528357437477) (lf 1026943867054456890) (lf 55528357437477) (lf 55528357437477)) (node (lf 1098997070630109380) (lf 1130534363923857512) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3449251) (lf 109955995041832)) (node (node (lf 12953460911) (lf 125357748158536) (lf 12953460911) (lf 12953460911)) (node (lf 1843297) (lf 122058542137406) (lf 1843297) (lf 1843297)) (lf 3490139) (lf 15704342568))) (node (node (node (lf 11610988677) (lf 105557411708980) (lf 11610988677) (lf 11610988677)) (node (lf 14161584323) (lf 16845832328) (lf 14161584323) (lf 14161584323)) (lf 136904835915977) (lf 16644104312)) (node (node (lf 1270064574820999186) (lf 954863182332723254) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1663051) (lf 134702523777060) (lf 1663051) (lf 1663051)) (lf 991349) (lf 8633941003393546321948)) (node (node (lf 1035923583015338118) (lf 9150485886046581620800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526426882133) (lf 13288669254) (lf 66526426882133) (lf 66526426882133)) (lf 3178789) (lf 1053942375476805672)) (node (node (lf 1387172460461588500) (lf 119860995244116) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15772459235) (lf 855785095410728998) (lf 15772459235) (lf 15772459235)) (lf 3539303) (lf 7379517379178834346028))) (node (node (node (lf 1812127763) (lf 1008916274136809524) (lf 1812127763) (lf 1812127763)) (node (lf 14295802051) (lf 1103489670777962516) (lf 14295802051) (lf 14295802051)) (lf 1126030764498567338) (lf 774704901304713244)) (node (node (lf 156136825397268) (lf 8412724203990356328502) (lf 156136825397268) (lf 156136825397268)) (node (lf 13893198023) (lf 1130514568553513002) (lf 13893198023) (lf 13893198023)) (lf 16577781943) (lf 1116978477548617756)) (node (node (lf 1053937981793255562) (lf 8486511185782886891584) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711950553) (lf 108864000294982) (lf 16711950553) (lf 16711950553)) (lf 3522871) (lf 1008916274136809512)) (node (node (lf 135802505322663) (lf 1117012562409111638) (lf 135802505322663) (lf 135802505322663)) (node (lf 107598678058756990325784612) (lf 972885284000301124) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3449251) (lf 1116987273641410604)))) (node (node (node (node (lf 1597587) (lf 1008900880974135340) (lf 1597587) (lf 1597587)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 1105972)) (node (node (lf 10537312389) (lf 1117015860944044084) (lf 10537312389) (lf 10537312389)) (node (lf 927851487757353094) (lf 1130534358420930582) (lf 927851487757353094) (lf 927851487757353094)) (lf 1900720) (lf 1008892084880834588)) (node (node (lf 11476967587) (lf 1035944469373550650) (lf 11476967587) (lf 11476967587)) (node (lf 51132995625029) (lf 1103503967784779846) (lf 51132995625029) (lf 51132995625029)) (lf 2056411) (lf 864785690750451752)) (node (node (lf 846773498580074636) (lf 1053952271081717832) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510321693) (lf 118757188632596) (lf 6510321693) (lf 6510321693)) (lf 3391829) (lf 14630469672))) (node (node (node (lf 1122439) (lf 128654404042796) (lf 1122439) (lf 1122439)) (node (lf 106115691421873) (lf 136355146301546) (lf 106115691421873) (lf 106115691421873)) (lf 66527500755017) (lf 123154362794070)) (node (node (lf 14564139159) (lf 12214288438) (lf 14564139159) (lf 14564139159)) (node (lf 110514274869385) (lf 16443293766) (lf 110514274869385) (lf 110514274869385)) (lf 2007219) (lf 864776894657544220)) (node (node (lf 55528894275589) (lf 15033172026) (lf 55528894275589) (lf 55528894275589)) (node (lf 1098997070629994644) (lf 101165002981396) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178773) (lf 123151745187880)) (node (node (lf 3691421747) (lf 9150639012831959007304) (lf 3691421747) (lf 3691421747)) (node (lf 15101313240) (lf 828755800930730020) (lf 15101313240) (lf 15101313240)) (lf 3440993) (lf 864785690750517292))) (node (node (node (lf 1695883) (lf 125351036928052) (lf 1695883) (lf 1695883)) (node (lf 15235342531) (lf 138002266390602) (lf 15235342531) (lf 15235342531)) (lf 16712016073) (lf 85765799608348)) (node (node (lf 120407060603027) (lf 8486457137089800208438) (lf 120407060603027) (lf 120407060603027)) (node (lf 15772278987) (lf 1103503965503078436) (lf 15772278987) (lf 15772278987)) (lf 2040053) (lf 8265042150715703230492)) (node (node (lf 1333122667058085924) (lf 8412670166292385923136) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 53332287332425) (lf 101166076723236) (lf 53332287332425) (lf 53332287332425)) (lf 3244331) (lf 116553870164008)) (node (node (lf 11437512784544503578662) (lf 123159530176596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 101166882308138) (lf 15504007363) (lf 15504007363)) (lf 3211631) (lf 8412535047308448284716))) (node (node (node (lf 14161191059) (lf 116554004594740) (lf 14161191059) (lf 14161191059)) (node (lf 15369576645) (lf 1130531059751780372) (lf 15369576645) (lf 15369576645)) (lf 7315693613) (lf 7379472334386467536924)) (node (node (lf 86321998758028) (lf 8486529194683838267446) (lf 86321998758028) (lf 86321998758028)) (node (lf 16040714439) (lf 16845832368) (lf 16040714439) (lf 16040714439)) (lf 1693419988264583272) (lf 8486484144393913319452)) (node (node (lf 164933992292394) (lf 8634103152771341254720) (lf 164933992292394) (lf 164933992292394)) (node (lf 52232909840411) (lf 891817188951375934) (lf 52232909840411) (lf 52232909840411)) (lf 3244351) (lf 13422362664)) (node (node (lf 9076626847213796245654) (lf 1117015860944044118) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 125909316706469) (lf 999917876880851032) (lf 125909316706469) (lf 125909316706469)) (lf 3187075) (lf 8265006130714777223212))))) (node (node (node (node (node (lf 1106053) (lf 7822320301741961707564) (lf 1106053) (lf 1106053)) (node (lf 16711622839) (lf 15301640278) (lf 16711622839) (lf 16711622839)) (node (lf 1099004218327990436) (lf 8560181067388035842110) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441021)) (node (node (lf 7748434236364146507923) (lf 1117009263874179124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295801989) (lf 1130494776001740822) (lf 14295801989) (lf 14295801989)) (lf 16040943791) (lf 8486276978811053899804)) (node (node (lf 10671579287) (lf 136351656640566) (lf 10671579287) (lf 10671579287)) (node (lf 5839167571) (lf 134704671424600) (lf 5839167571) (lf 5839167571)) (lf 136904835801273) (lf 9150593952646429409308)) (node (node (lf 97318390292621) (lf 136352327729216) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610245066907) (lf 1044942874817134660) (lf 122610245066907) (lf 122610245066907)) (lf 3440961) (lf 1035944469373550632))) (node (node (node (lf 4630814725) (lf 119858310889516) (lf 4630814725) (lf 4630814725)) (node (lf 106115691372703) (lf 9150621011627589025888) (lf 106115691372703) (lf 106115691372703)) (lf 131407143297191) (lf 1105978)) (node (node (lf 152835740327954) (lf 15435874356) (lf 152835740327954) (lf 152835740327954)) (node (lf 1646665) (lf 1130512368456482842) (lf 1646665) (lf 1646665)) (lf 1007715) (lf 7084369465202851627036)) (node (node (lf 15235080355) (lf 125351037157434) (lf 15235080355) (lf 15235080355)) (node (lf 102762974726248130400632852) (lf 1103503968992739416) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056381) (lf 1035922479140667432)) (node (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (node (lf 123710025195679) (lf 972874286870757402) (lf 123710025195679) (lf 123710025195679)) (lf 3359063) (lf 1035953265466703912))) (node (node (node (lf 109960357789828) (lf 100061329932340) (lf 109960357789828) (lf 109960357789828)) (node (lf 106115624304816) (lf 2056328) (lf 106115624304816) (lf 106115624304816)) (lf 57731139051561) (lf 14630871130)) (node (node (lf 118757323341960) (lf 105565330604086) (lf 118757323341960) (lf 118757323341960)) (node (lf 128107668906121) (lf 16443490398) (lf 128107668906121) (lf 128107668906121)) (lf 2056419) (lf 10469457948)) (node (node (lf 125355869642914) (lf 15435874362) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232641372183) (lf 882787999464062998) (lf 52232641372183) (lf 52232641372183)) (lf 3162395) (lf 864791188308672552)) (node (node (lf 12282388643) (lf 1026937269984608340) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 1044936279626416164) (lf 6913040483) (lf 6913040483)) (lf 3424613) (lf 1008900880973856812))) (node (node (node (lf 1695903) (lf 105558888153140) (lf 1695903) (lf 1695903)) (node (lf 55530236715075) (lf 138004279656552) (lf 55530236715075) (lf 55530236715075)) (lf 109412288176133265261609034) (lf 981870486713860124)) (node (node (lf 981870491076804746) (lf 1008906378532274230) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8634058124478159274122) (lf 1130514568285077542) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147479) (lf 8265096193911231774748)) (node (node (lf 1342104577746755618) (lf 1008911876090413120) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 136904298930389) (lf 101166479376426) (lf 136904298930389) (lf 136904298930389)) (lf 3391797) (lf 475176)) (node (node (lf 105015777091751) (lf 9150621005030519259220) (lf 105015777091751) (lf 105015777091751)) (node (lf 59930162520133) (lf 999907980739330118) (lf 59930162520133) (lf 59930162520133)) (lf 3473779) (lf 900814488306401324)))) (node (node (node (node (lf 1597573) (lf 109962706092076) (lf 1597573) (lf 1597573)) (node (lf 11585104751532957909034) (lf 9150593986731289870426) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616103) (lf 8560262135479863541828) (lf 61029942616103) (lf 61029942616103)) (lf 3383707)) (node (node (lf 46732801122323) (lf 136347495612468) (lf 46732801122323) (lf 46732801122323)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (lf 131407411994799) (lf 819740897712701468)) (node (node (lf 14966579351) (lf 1053947873035026490) (lf 14966579351) (lf 14966579351)) (node (lf 14698586323) (lf 1130512370872401982) (lf 14698586323) (lf 14698586323)) (lf 9187586568371679461560) (lf 125354795368476)) (node (node (lf 97318390243469) (lf 8412670170690432434248) (lf 97318390243469) (lf 97318390243469)) (node (lf 1126021967331868826) (lf 999917873659625560) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178821) (lf 119852807929896))) (node (node (node (lf 13221568645) (lf 9150593961442522431532) (lf 13221568645) (lf 13221568645)) (node (lf 105565935485086) (lf 136354475212896) (lf 105565935485086) (lf 105565935485086)) (lf 9076843046387410583718) (lf 1035937874518523976)) (node (node (lf 12282224791) (lf 954863182198292534) (lf 12282224791) (lf 12282224791)) (node (lf 7047028807) (lf 16845668388) (lf 7047028807) (lf 7047028807)) (lf 811059) (lf 8043600157037493141532)) (node (node (lf 1351717) (lf 1026940568519524410) (lf 1351717) (lf 1351717)) (node (lf 119311307530389) (lf 1103509466953613406) (lf 119311307530389) (lf 119311307530389)) (lf 3227907) (lf 100059182432296)) (node (node (lf 16040452263) (lf 123158724870216) (lf 16040452263) (lf 16040452263)) (node (lf 1008928926708908190) (lf 108862791794726) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359067) (lf 1053968763756265512))) (node (node (node (lf 1663115) (lf 1035927976698888244) (lf 1663115) (lf 1663115)) (node (lf 5033746499) (lf 138000118906922) (lf 5033746499) (lf 5033746499)) (lf 128108608659657) (lf 1117019160485757030)) (node (node (lf 1269787) (lf 8486403093894271664182) (lf 1269787) (lf 1269787)) (node (lf 8560262138234951729288) (lf 16846274670) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1859763) (lf 8265006121918684200988)) (node (node (lf 56628540153895) (lf 900825484362317888) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777753) (lf 1441928) (lf 1777753) (lf 1777753)) (lf 3440925) (lf 1008906378532012072)) (node (node (lf 1387172460461703204) (lf 14227783764) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7181459523) (lf 8191327236412815376420) (lf 7181459523) (lf 7181459523)) (lf 3359079) (lf 11543150636))) (node (node (node (lf 1543675923) (lf 1035933474257109044) (lf 1543675923) (lf 1543675923)) (node (lf 11953940559313576148996) (lf 1130488178797658132) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 131407411765419) (lf 1053928081825529884)) (node (node (lf 1279072873654468628) (lf 8265123229802647207990) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1654924) (lf 138001058709546) (lf 1654924) (lf 1654924)) (lf 7986667575) (lf 981870486714236956)) (node (node (lf 8633859947400709554314) (lf 8486484164185122619456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16711885013) (lf 118759068074072) (lf 16711885013) (lf 16711885013)) (lf 3522869) (lf 1035933474257109032)) (node (node (lf 135802102669479) (lf 136353669906516) (lf 135802102669479) (lf 135802102669479)) (node (lf 59930162274341) (lf 1044939579503476798) (lf 59930162274341) (lf 59930162274341)) (lf 3375481) (lf 1026915279751823404)))) (node (node (node (node (lf 1335435) (lf 8634031084182186917932) (lf 1335435) (lf 1335435)) (node (lf 12953559197) (lf 8634112174264247173210) (lf 12953559197) (lf 12953559197)) (lf 108203214782563847118798886) (lf 1105960)) (node (node (lf 10537312403) (lf 1035947767908483124) (lf 10537312403) (lf 10537312403)) (node (lf 1468229558448218178) (lf 1130525562327777302) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 15973810352) (lf 954848888547082268)) (node (node (lf 2885984291) (lf 1117002666804314170) (lf 2885984291) (lf 2885984291)) (node (lf 14698569875) (lf 1103509465208782916) (lf 14698569875) (lf 14698569875)) (lf 1007707) (lf 136349911810076)) (node (node (lf 792728653582860428) (lf 981894675970048072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6241869909) (lf 14496661592) (lf 6241869909) (lf 6241869909)) (lf 3195211) (lf 704552))) (node (node (node (lf 11074183301) (lf 125355869110316) (lf 11074183301) (lf 11074183301)) (node (lf 21475369022) (lf 136354743648356) (lf 21475369022) (lf 21475369022)) (lf 66527500755045) (lf 1035944471588290644)) (node (node (lf 14563860629) (lf 1026920777309962294) (lf 14563860629) (lf 14563860629)) (node (lf 12101532535098123534404) (lf 2007224) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 2056437) (lf 8633895967397272535068)) (node (node (lf 55528894308389) (lf 1035951066443415610) (lf 55528894308389) (lf 55528894308389)) (node (lf 1098997070630109332) (lf 1147016) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3514795) (lf 116553870114856)) (node (node (lf 12953460909) (lf 8634112164368642523208) (lf 12953460909) (lf 12953460909)) (node (lf 6510338137) (lf 122059079008326) (lf 6510338137) (lf 6510338137)) (lf 3318163) (lf 16643981352))) (node (node (node (lf 11611119757) (lf 116553870164020) (lf 11611119757) (lf 11611119757)) (node (lf 15235326147) (lf 138001461084222) (lf 15235326147) (lf 15235326147)) (lf 16712016101) (lf 774704900767809564)) (node (node (lf 1270064576834265106) (lf 8043735279319965663286) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 58829979607107) (lf 101166076616740) (lf 58829979607107) (lf 58829979607107)) (lf 958565) (lf 105563585773596)) (node (node (lf 1035927981061849222) (lf 109964048269376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53332287348809) (lf 14496628824) (lf 53332287348809) (lf 53332287348809)) (lf 3457321) (lf 1116992771199516712)) (node (node (lf 1499191) (lf 8412724220483030745172) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 8560145025396877279270) (lf 15369789635) (lf 15369789635)) (lf 3359083) (lf 7822239236948668891180))) (node (node (node (lf 10134659219) (lf 1035937872303685684) (lf 10134659219) (lf 10134659219)) (node (lf 15369543875) (lf 1103490770289606676) (lf 15369543875) (lf 15369543875)) (lf 1126029114627145898) (lf 6715389547731715719196)) (node (node (lf 86322065875085) (lf 8486511180285328752694) (lf 86322065875085) (lf 86322065875085)) (node (lf 14966972619) (lf 1130525563669954602) (lf 14966972619) (lf 14966972619)) (lf 136356019617974) (lf 10469687324)) (node (node (lf 1417261) (lf 8634085138372831739968) (lf 1417261) (lf 1417261)) (node (lf 16711885001) (lf 118759604944984) (lf 16711885001) (lf 16711885001)) (lf 3359035) (lf 1026930672914726952)) (node (node (lf 7010591510958326464662) (lf 14630469718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678076771388835266596) (lf 1044942878038360132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473785) (lf 11543199788)))) (node (node (node (node (lf 1597603) (lf 1026915279752052780) (lf 1597603) (lf 1597603)) (node (lf 35738356244535) (lf 8486529217773582450784) (lf 35738356244535) (lf 35738356244535)) (lf 131407277777063) (lf 1138740)) (node (node (lf 14295474325) (lf 15033172020) (lf 14295474325) (lf 14295474325)) (node (lf 8486430125394151096454) (lf 16845586458) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1007735) (lf 1026906483658752028)) (node (node (lf 12013838499) (lf 1053958868151468090) (lf 12013838499) (lf 12013838499)) (node (lf 46734814781461) (lf 1130531063107223622) (lf 46734814781461) (lf 46734814781461)) (lf 1007725) (lf 954857684640038952)) (node (node (lf 11879702699) (lf 1117002666804428872) (lf 11879702699) (lf 11879702699)) (node (lf 6241820701) (lf 91269531746326) (lf 6241820701) (lf 6241820701)) (lf 3424597) (lf 1026943867054456872))) (node (node (node (lf 1237127) (lf 136350985551916) (lf 1237127) (lf 1237127)) (node (lf 106115691389105) (lf 134700107628564) (lf 106115691389105) (lf 106115691389105)) (lf 66527500754985) (lf 126452897726550)) (node (node (lf 12416360585) (lf 7379562420672666271798) (lf 12416360585) (lf 12416360585)) (node (lf 128106595147913) (lf 16845946950) (lf 128106595147913) (lf 128106595147913)) (lf 2056439) (lf 900805692213379100)) (node (node (lf 88255274378863047984037892) (lf 1035953265466703930) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 52232775721031) (lf 882786899952435220) (lf 52232775721031) (lf 52232775721031)) (lf 3162391) (lf 126450682724392)) (node (node (lf 3959857203) (lf 128656283091016) (lf 3959857203) (lf 3959857203)) (node (lf 1843422) (lf 855785095276511268) (lf 1843422) (lf 1843422)) (lf 3490145) (lf 900814488306352172))) (node (node (node (lf 1302663) (lf 126450682773556) (lf 1302663) (lf 1302663)) (node (lf 14161633475) (lf 134704671031384) (lf 14161633475) (lf 14161633475)) (lf 1117020816129425608) (lf 864776894657396764)) (node (node (lf 120407194820755) (lf 8634031089679745056822) (lf 120407194820755) (lf 120407194820755)) (node (lf 14698504387) (lf 1103509463061299236) (lf 14698504387) (lf 14698504387)) (lf 2007269) (lf 8486403079600620503068)) (node (node (lf 1333122667058085924) (lf 8486457142587358347328) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 66526963769429) (lf 972867688593031204) (lf 66526963769429) (lf 66526963769429)) (lf 3391789) (lf 5771837480)) (node (node (lf 11437512784544503578646) (lf 8486529211176512684116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 7969876238833885413418) (lf 15504007331) (lf 15504007331)) (lf 3285391) (lf 8486322023603420708908))) (node (node (node (lf 10403111059) (lf 981901273039798324) (lf 10403111059) (lf 10403111059)) (node (lf 13490495621) (lf 1130488178931875862) (lf 13490495621) (lf 13490495621)) (lf 1957999) (lf 7822194192156302082076)) (node (node (lf 103364630364308) (lf 8634103147273783115830) (lf 103364630364308) (lf 103364630364308)) (node (lf 16040845519) (lf 134704671359064) (lf 16040845519) (lf 16040845519)) (lf 1693419988264583256) (lf 9150566931048665137180)) (node (node (lf 1351139264859291684) (lf 125357211287616) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 104576584825608357357961290) (lf 972881982244192318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309887) (lf 116554004594728)) (node (node (lf 9076653869361651826838) (lf 15033172054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474179749) (lf 1044953873154637912) (lf 128108474179749) (lf 128108474179749)) (lf 3219847) (lf 8412580083304722071596))))))
set_option maxRecDepth 524288 in
private def p24750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fc28d8a4d14ae2974534820d08ca24c41d68cb908662a5c52d4b09953e2acc6938549197234a453180b9161134a6694837d158134a6688820d1575349e55982ff1a4b2aec691cac11a432b2468fc20d06fa344268ec37d161133ee17f854899cf339c67d823f03f9346e1a388ec9a332a742328a8895f32be42098ae09a0b01241774a1795c62b3c28e84c7097e146c2198b0f0826285a67fccff1a09345e62b84329a2b01ac689c049009e0bba688c51d1265343e026819f00d52cc62098a1894db29b42bf8af0953715fc1774a87953610445748347150d2a6e59883471535343628e851b05cf013c1734d0b88ca2522684c1db198f119445d4597808206840354549898e12fc28d8cc6800315242ad85970001000e0d7800299fb0ecc17d82ff1645331e0d28491092610ba54bc413128915fe0cf857e85b3068424c42d78a3a083449940d7952e0df454840018002035a0b4ccc706fa2bda06bc46505b1000e28d8cfc80030834000800301ae0b5c0b44d07836e328a2f2c6050bca12ca67fc51d19fe087c4994d058a3a25c2681c1b7048d340606083c299fb109c2484acd99fa2b3267fc51d11e533f62498ace99f7068c66741e983d2144a67cc1a5092116de0a381490b2704740cc45818b02164a2bfc0490a36061c0b8454b8afe16dc2a54cf78066062408e814499eb069424a40758a3a01d4053804b00da039a62ec04d18b933ce64d823a99e306bc24b4cef836e0662657c11b195d33b6106816699d70e5418583a3070133a61d18a2495fb010457e4ce78212068c1174ce580ae066a671c1a10371338664a80790209337e21a8cdd8912125266dc19f02e9317628d8c5c8af318142bc4cd98a3a334a66bc18f0371334e1e183a8997701240c78cba993717cc2c34c5d8246069c0ba490f8342054a329c4fd0b0714942f886050c05155e2f0855681d303a43298cd3121e087466b85270a36160c1238a9f19422a0c0ed8ab115fa2abc4548133036e20f2620c00b0052041407346538a36194a29bc5370b452bf60d08c9a8b6331741dc40e981d23102289c23f045503a628d851312090396025851d01d20394293801b001601e40a2818f020914ce30285b08a27070c66b85130a362bf451e84d509d214cc4544afd8a3633644c2820916062a8c084823303462bf266cc5130b06070c2bb82108be717d42f94cd78a361ed22cec6050b39335626d81bf03a1334e11a8cd31881243e28d890f19a7146c2c1821f1309160e28d89048aef08dc2c1857699a306fc0e74ccf821208ca650c10719413336025851d00f203dc0734ccb89aa06fc10885770c1e17bc27e43ad875a290a664c079194d327e02d8c9e94df08cc101822e80eb029c03a806f14dd331e28e851b15ea315c5794cc58a3a146c52e8c5714b5330e30785769983094c1794cbf80ce08ca65ec4db039e321427e4b1995ce104c58c4ca587e612cc65285c2997700cc02c4cb985f632c265bc0490052016265ac527196702cc07f4cb18a3a0eca650c04b194132be0d6804103ce054a656c5270a3606640ce804d035204740ba4cab80960392654c2330346092a64ec4cb097e00fc02081fd1939329e0848c94994b183c2f14ca38a36052e026814a9893013c62445d98c0a1762650c51d1941052e0d48170828f051c006814a994301fc0744c9f8062016264ec05f00c208ca64dc11b02a5326602182510541325e007801f028918063008524992b1474649c04b01d108b617d83b2845708b4032822a8aeb146c0d8849100ce08ba29dc4e104f60cd229cc5390ae914ce10885770af214ec29985650bde15cc0e784fd02b60772093c125024e134a5d1c14f1745324626e82090a1914de29b85f8991f085c646c4e10a55322e13282f29913139421e84fa990f02240634c858be2159e30285668a6b14d42f94c8389d63206149834a98ff13cc63ec4dd040e143263bc11118ee08ba63dc4f309ba08142864c6d89ba31b22c1c53b0b0531e62c185718c1e15c263bc069076131d61bb8c6a98e7027c07f45698ad214d611c85350b0d31c60e88c4d8a4a31342b444ff89aa13fa637c1bd029e07722cfc5f50b3d16be30785ae98db11442844c6b89ba117428445a78c1e169a634c5f50ad1319e0da806a98cb124c2844c63898e12e4619416f834e05ba630c28505d509b613680050b1e17f42964c5f85c60baa62ec5f30bea16f262dc4df0801316626c8353060e0c9262bc04f05ea09641734c558bbe0abc5c44c53842a14aa2efc2b5055a2e3214ec0430539150e2ef854298a301740318020989f14942e38c4d8bea181a090c11f0242134a625c04305ea0a72624c2f705cd311e24a849d034a311617f806a988701f418c451189ba1442620c51b129130fe01e8046987b00f461dc2c5008d0eb652e837d14c50ea61d68067075130e626484bb186f08642954c35899212ec619c2170a5530c61bf85250b5e183c3004c2f835605c2616c12302d930ae26a84fd07e630a62f885c58c0a1712613c4c9097614aa612c4d10986041c08481fa81c702140714c2389aa11241b185009843135427484fe983f0c441898020983b135427f84a5039d306e28c81c3043e083a60cc3950a2e0e8c185837e982f305c1ac835b12a1305e4a7836312cd305660a88cb06c6239a60ac35906b6233227dc4d509f5) (q (ReplayFast.packedGroup 6 0x17842e9453f8bc21652298c5e10b91120630784808a5f183c2eb452d8c1e173a292c60d0a49143e30585248a1b180c292450b8c121492284c6070a4912ce2f584b2899717a425944b78bce12ca240c5e309650016298800488ef14bc00244758a5a0012239c041121d11c626d8cd088cb145c675416f809a05ba201c4df0805054e02081528817146c23941578082055a0aac04102a90566020815882eb01340ba416d809a05b20b8c04d02e110260268c2c82e701340b9440789ba142219bc4e1066d0e3e28e838e880b146c23b43918a3a0e421c9c51d07250e3628e838c853f010c14f40b1807e02c202cc04900b1100626f8408867b137c202433b89be101a19cc4e106790cd627083388607138419a42d789c20cea152c51b08e90a8e28d847085431374285429989ba143a14bc4dd0a19038e02580e281c3012c07040e78096039a147c0430541098e02182a2808f0b5402340a7809a029a127c4f118d908b612c8c4a84430f8401041e982fe076e2b580e58bc2158206bc215032901d602182a4808f000426584bf008e328467340478002011c1158d0700ea2a7c00081a3008e144c28e851b1436000411981111a3901d600080470a262a8c023800100ea144c1158aef036e14746888165104d01d600081a3046604442898d1c808f00040d184cb097e01d40fe810d045e341c06b807505de000425f84cb03fa3274293857f000204340d1804900d600a426584c70992063c023812d015a008414c827104c5035e52a8075953600040d1823f045e017c02d81e90996131c2648a4705de00a466b8047017e04b4043802104e20baa036c5fd0a8d000655a8ab9000201b40208075121e006c64a810b019e03a452380c3017e012c28e80e70a4e04146508a8313e6015c56483bf158a0d041db892502ca207203aca470002035c03680410186080c05f8047054e075c28e83c319420ea46718a6b1506015c03a853f0bfa16641818ac5076e2b22053c51b19b501b655d806d014d035e015804b0a4e147462040a7948e29ac01e822c80db2a6c0d280011942132c25f8201148e00f429380d700da09140dc819b199a00a4064804705860baa036ca47096e12fc061806d18ca082a036c235148e131c265812d156600f465080cf01d212dc1778029008e06dc24982eb08060af4138854919f631440368a83014e076c55840a7898e12fc21780a70a8217b42be822102ca1f7c3ec87190fba2a1c21d8b1e81af000465084cb097e08040d2852701ae091466b8a6a81af291c0168c3f097e030c06b8c6b0415035e0168c3f096e131c07280670926152415e81b70802051a000c001153d000e08d814880032ad400080d70006295c02082ef045b1254014822d008d0006560800305ae035c52389f30342010428e8495159e119400085ff0bba12042058155001a011c1638cd280072aec56080d70342146c16b82ff0922102c001847f051e06e40bb89f3157e2b3412782af14d60a5c66b8591155e17fc08b855b19d90a3e5238527048a06dc5358527051d27ce62e8ab285af2aec56080d718ba0b5a001c2fd000523960268c2e851f0a3c65b48bb8356124245cc03d005a011a3c7c453008d1c4605c820081af035c55a457f996632da06bc0d7153d0df6096802085af348455940d781ae0bbc1758035148e0af461f416986e60f0a06bc0d700ce15240b48b11159e0b5c2328a6c85af12fc57180670a922b3c587841314ae131c21985270a36285c4a280d10e222c0c147c0bf01fd05a656080d700ce152425f84c70866132c0b4820105de15fc567828f1562076c4f9820d15110a3e28d88e5041a331a116c2c505d505a606b80670a92149c26584bf021e05a405c81f9048a32d467f4169897e131c219851d149a29a452d83ad1661035e54d8b050f1e2a7c0b4822d1576132c25f8201041a035c5738a9103b622f206bc20d051e132c25f82010a3a146c45c82d701ae24c468c846503b62bb206bc28f117214741d980d685af0bec16b80d786fa035c0ed8ae89173083428e851b116622ec1be846519fa2cca116c1690f1e2a7c1168a5716222b3c2328a1706fa2c4c58180c319b108b625f878f098e10cc0b48a9f09962c14100820d045a2b9c5488b251632076c45c422d82d21e3c54f84cb097e2c141008b09045a32c24f9c51b03b62a3c54e8d19152d08b6106822d13e62ac40ed8a8293e7018c25f84c70866146c45d88b908ca2bb4591841105de0bac59a8029187508b628d8a4d1482342453441698f1e2a7c26584bf160a080428e8af115c22a240ed88e5051e08b428e816911e5239626384bf15e610cc57c89028f1f132c25f8b05040206943c78aa5148600f447282fd1a2923965508a7f03b633ec5538d1b15511e3e5828af50f1e010c17e81a519711e3e26584bf040214742a48cfb15ee2c445718b0f16262a2c1a3837d11ca1e3c0a7848913e52bde67d8d2295eb069426584bf0402293c5788af515c22a2401e81db15ee0bf465ccd0500d52bde544851d19f62bcc57b834706fa2392582cb05153d32d61be8ac89613083428d8d0b1a3e2cca582cab31612349c65a80b9160932d625f8b09098e2acc6938d25197210cc28d8d2915c62c3c567841308ca285c4a280d1196a1c42694c20d097e131c219851b159e11944a28ab108262afa693c51d098e) (ReplayFast.packedGroup 6 0x10c01e8b40869313ec24085ee868b2d0c01e803f018e2cfc1b482a71a7e0054003828d05520abc1ba834f16721904149844b0c9e18dc31f834506920ca46afc53709f52d0e01e8d35168535762b5855702bd356e1e4847907e535661e984029aaf0f1c1f844318ace0752216c431098210b26aac33306f1354e01f803d1aa302240624d4f807e00f40634d4d896212941a54d4b9a4614026a4c2e30545351e02b82f29a8b0c3c1d54d43854e18441bc4613855a34d43094d418be234e62b381ce99fb04dc2384b9f99fa14025b2c13b08fa0fe2308c61116ca141c69c836f008600f45ba82a7007a005400382a9173d34fe021803d168b2d141578b409a7b0e6c1dc4d3b837212725b2cd391a6a2d9269cc63106ee184268ac47d1a2931fe1838c82975f08540db824a973f2ebc5b94b3f808600f45a082a9167d2e4e279820505412d96021803d0c432e2c1578b928c2334d43084615860e0c92308c6110c2700f45c74611808600f431086150c260d5c5cf86108c4331fc021803d173e2d94021803d0c420ab469a8b8a975f115c1464b65808600f45b28b9f88ba0b425b2cb65008601045d78041007e18b41a18b9e96cb010c020803d055a2d9269bcce7039d18be10b8aee8c431884127862e9a6b018c02f83b09a67086402b819c963f086458f4d3199823352317c14f0c5d34be1e9842e8ab713ac2ad8c829a5b1334268812c9a570bf414f4d2984c2134a040c0810161349e285854708cd349629785649a4717c42e283f086d70dac29d4d2184d6332e1e483f08947128c2528cca9a3f0b8c178444f87a6113a68ec21900ae066268dc3691589313626d8c4c8ab317342ac815c9a33142463481ce889f113c62d4d15826a0fe2688c4f10541342e1ba82969a13132c683c55106493416241849699ff09f462d4cfd8be2159c66a4cfb83a233be2b785fb09fd33b61b2830299d70fcc673c5310ad5322e10a8c8a99c706f40e84cdb842e0124025810099b304cc626cc4d08e1334e26f852a99a317c42b38470999f0f241f94ccd86120c9a65cc04f009632e2665c327198f0744660c56f0b4932e61878392996b002400b81449967142c29883f09963151c2344ca58336328600480170291327663284fc991701240268cee98db14642864c4b8ade312a632c5390bf531760df8c7098ab2b341924c518b8a143425383f2989717ec27e4c45834e048c0aa4c41834230ba61ec4a1095a0d2a61dc47b02ca1804107ccc3041d04a6094812b09a530be08d8154985b045423a4b3585fa098a0c1c19f030604740b64b33985213f21fbc3c907ed2cc626a8583184108a60d18228964b00ec010407f820e01fc0584af185ea2bc2591cc690b0d2c7e02b81049633068c1194b13878e0fca588c30706a20c9a2e1c52d0b852c3e1e38ca4961313cc22b82a0960b01e40704af984f60ce257bc4cd18b52bd6187853a95e70c3c1814af184b20a7a577c51d0a552bb626e8c3695d3131c2954ae7880e13042014ae388ae29b2570c5a5159f06f42b781ce959b15442874ac9872a0ee2562c30f066d2b0618782d6957f146c2954abb88b2316a55cc28505ad2ad623d86010a5e11aa559c28106712ac6142833a955f0e841c74aa386aa2a8c1934aa987aa0a8a553c2e307192a961ec8020954715442fc84fe8b6716cc2cf8326954311ec2364a9f835208ba54ec5f109fd2a6e05182d6952f0f641eb802095230d7c6458324951f0c3c1c64a8b836601aa307c3970c1d2a2604f833681e702440794a8786aa2492541c0c101fd29fe292849f09fd29b61ea840294d7160c27d4a69836e126250bc1bf042527ce1b58c6a924b160c27f490f88ca16cc2f984fe8f1f0f24236460f86120e0a306c1a9199d182e005814484a3094415c829c84470834111460999820b9a303c4df029118161ed82a2870f041c03f80e081c70e1c07143c186e60f0212ec02f187902160708cab010a0e32110c3e30441096e12e825b09a5180e0c880fb196d0906120852a8bff31e411b45fd87aa316a2fac3950a1117b60d281b88bd70f1c1fb40d3841a034a2f4c1910a550a5608885e0849b093414a45e7890a01aa2f1c077016117860d88c448bbb0bec13145db87aa101206ac25105f60a72036c06d01a9175e0df820e8ba7007c0a445cf8b0a08da2a1c41d00e900160548543000917260c9852a8b8f137429545c184a201d22dfc2fd04a20a7a2dac25105760a32118c1b1046116b613e8c6318b5156e2ad84ca8b5714942bf823884af095c12a84d283ff07742b8856483ef07dc26281fe8b4713a46654599886a31522cac03d0f1d164601b814488d71454235446d8a2a11b2234c51508d1119e28a846686ff145c1bf43f589ae0fd21fbc4d707ed074e26d81d283a3136c0e841d589b60752194c4d906510cb626c832c86571364195432789b20c9a0e7c4db039d13f626a84fc841f146410743838a2e0e0a1c0c5170701084e28c821284231464108450189aa1402192c4d906490fe626b83f887e3135c1f843f389ae0fca2c6c5f50b55162e2fa85c68a1b1814286455f8c0a157a2a6c6050a9911de2f6847688eb17f423a457f8b1a162a2b7c58d0add158e2c685628ab316342ac45538b1a154a2bec5c10b7d15862e085b48ab717042d645518b82168a2a4c5c10aa1151e2f085da8a83))) (q (q (ReplayFast.packedGroup 6 0x11ec3ff4429896a12e42144e1399ea384a72dc2e705f2125272cc4db1a31395e0998784998f331c1964e55826e1cb2727c293087a0d6c7274e5387361ac2727ce4f09fd394629685ee9c9f17dc2a084149c9b06f427684808f9311e423d87c8909f13944274aa58802100c1448aa49bc7378c4eb4e4b86b221f267accf5093933e667c849c9b6336c45314e4994c625aa723c3071ba337446714b09840e2c224ccc35506c2266262ac4d918a938ee2798e3a9c8b04ec6a0cd411841390e1cd87089c83024467187e29bc302441cf8e291bc2374a71fc443162138f62288e3b840e0a8271cc35511d1385e2728e169c6f114c24a4e35827638ce0de81ce9a53097c6944d559aaa14926bbc45709292bf62258e1b085a126c6bb8afc9c6338a44184e2f86aa0d7c4fc4261803e003c1304e2d80d238b2567cacf0a4938b60dc8dbc9c5736fc219426184c2094c6b44e2986be389e0488dd29c4b27741ce86ec9c47339c0e94dd38946374a710c3551115387e21a84949c3b139421f8b429c370f4c22584029c3304dc5894e17886e13f2254c56d0ade154429284a90655364e6c9832a9c2b136c49242d1859200bc1684e1385f21242708c4790a19383e1848dcc9c1b14541e484791c17313c1f94d41837a3502704c1b10931349e28a83c908f2349a60cc5f10a663062703ccd503a206f445b4e05889210f43d34e039b8a13fa700cc850a0137fe27488ec95370a1c54d4dfd842a171a6fdc4d509ae228a4fdc36306b627ea6fcc21f1b5d37de00386309beb0db429d4df3850e0bca6f8c0d1142d34862738d209bdf04241174ded819e285a548c35f152214026f5c01b192537a604481d09bcf06f40e94de584fa351a679ccf309fd378e1ac89c69bc30d544fc478f88f21e3a6efc4450f69377626f8c36952317c42ce8a909b9b14541e684e50bca373262ec51909b631726edc5510b95375e17c81ab1bad3766095811d0805375e0ba801f05cd37561aa89fa889f09f42274dd389fe36562f885670b3a36526e8ccc1064d373e6a085009b9b17c427e4dcb843a08e259cc50d0a1217c46348b3909f9372622683d31b9135162268d44959b2b3419545078a0e2d426e4c4f10851371e2b281ce93130d641b189889b8b10c42f845df812237122ccc5990bbd304650e8a3b1382282c14983a3182137166718b230475326e11d8c9b09f92a8e1838aa29b8711e44b945b98b5e16e26e0c00f029136fe25a852a9b7b0be424c4dbb88ae100a6dcc09114c536de1358c58954702445514d5f9abe0c92551c4e7154536d601d82f29b6715bc0e8464f8c9e30826d8c5a50ade338a69fc1bd012234fc6104daf8a6a30826d6c2891b57050c19d4da988b209f41664da789aa13644434da585120bca6d1c5f109f50b0e06482c3018936861968cc103a9367e61f80c49b3b0de4064499f86ba0d7c1a8899e9b37082c0644d999586365e1db8ac69b2b0c9c6c9c4b103a136462c185009b1f06ac24c4d8d89d2214a6c5c35f06a2223a6a9c515115134861ac89249957043c05845a38a32168a31ac4370c690d36273834c8bc301242f04b1188f234821fbc47907ed08c6088823094c70e6c58840638a3a039c00e851b1956019c17381090001005602f803d0086296c28e8063002a0ecc531441b8836354a6c4c029187d038e08580e28813069c2044d8785fe06ac035417f827605fa6c2c11b02a5360e21d813508fa2c4a6c0c1a102b135fe00d800b02910b660ac81af05b135f6267842e9af713440fe4d79806e02921a6c355060e0d326bbc4f507a610a22efc5df1721178601e85e09aeb0c3c1c74b0582162c126b9c4d304ae35c61ef80209adf1074695416f824605ba6b6c3e105c20a8a6b1cd631ada19d409b86849adb04cc09a869e9ac7195c335813b0cb1354e26084b9098e13340938d238342055231ec03500b118d627283c71a4613f2319c63d0c6a0d64319463d86be0d5431e4b4f878e10dc27e85f10b8a179428f83f094df0d142804a41872e0c2419243458be20e5c1848d52800f0d145208d6d14de0a9c003803d05de358c5a74d6d94820ba401e8b369ad706140dc4d69828a0cea537c06100be29bc0004d538b3a0c92054c34701510d166a983449acf316c6b2c4cd05ad2d4e1428d44967f2cfc5ba4a41808600f45a982a916a918ee1548b86802b0e84031805f007e00f400a80110a3a29046868c95068e0eb431d4d4587a6316a59dc5f70a010d166a2834501822cea6b1c061048217a40dc4b3b807a2cea6b0c5370a0135562b781d49a8b00f45a84cef89ce13fa1a2c34519de0ab4021803d074200fc5c48b49076e0d041dd863c9a8713f469fcc8503a133be01e8b56999b11f409d81d50c27339c1fc4345868a0f0c3094c3d96ea0ab45bb4b439896338a003c015000e138426f828c868b0d1401e80c116a129760238a5c968330f420a4649872e333231bccef19a9184e3098611068a0a9c6aa8637007a192459fc2a916e5192630980c10689184e3098637860218443248043007a18dc31a83611a862e2231bc345167e2d04031805f008618dc6088d4506052d061808345008600f45a083330c6e2e225a0c6110c92010c01e863506c22e2459fc043007a03045ba4b39894a074231bc3010c2218dc324464f8be218fe2b38ce28c6f0d6c31e4345868a) (ReplayFast.packedGroup 6 0x1214243816d00262ac4295806b01f6007c00d8d891ec20efc1e183a1074e0d3c18c812909c63d8e41f881b101e208c41d84fb060e3c646414f6186f226647728b769ebf20c441383a310453d760e480209eb706bc0aa4d5f8aea0002608c9991822135427f8d5f0be2167419689d50746273a7acc97b12d60e8c4b84d5f945a27745148a11145e357c7074f579836285c4294f5581b603fa322c64b0c8a0e8c3204f538c720d443204f518ee6260c22089569e9f307c010809b066d1cd621e87349e9b3d343db89c1088228ea7a6ce7d183a29043ce843f143130762d285510ade17e460e889f10f6308c3a149899e9a2622608cc11145d3b9610580af018d35860df8dce92f3248c238888892c7015c17749559ac223824a8c95112aa258c1ae897892a33b941b0835f12a13d361b0835f135d0d164c3898312ae25944b8834519113d2e18b839280fb14042f885670b3a01f41968cd5111101f648c892d18b2248a03dc07b00fa134a7a4c377080d3d1e10381f89e8b06fc0de88b49e8738cc45e4be384322afa5eec3b1071d289e3d1814f144d2f4e18b838e974b3a7c27e485f97ba2f4c5f18ba5041a217c398814f10813d0604480fc9e67146c62949c39e660bba4cbc94d06b625624c5c98b06c20d544cb498b93860d6c4c54f3f84d6313a79ec23b12c9184e30981ce8c37001c30d446d82c60b5423644678792119a79dc3a1077d3ce627a842a9e6f14544f64f359982290277fceff03013cce17b860888ab1154203437186e20f0a648c37519213cc62a886149cf30c2473c4ebb837a3aec7634d2189aa3482797c39711dd3aee1a78ebb066d346626b8d189d7702246384d719d760fca1eec3dd1ae13cb613d82ea9e3f11e428a84d702761424634858b1e3d3cae22287a49e5309d416b4f2389ae3c8a793cb3b07e534de1cd878087ef34dc1fb4f1b88f23c6a487c359121d3c96222872c9e4704ec4924b3b8a622cea790c4450e95333e6678500953b13a454e4f1f87ee0c840ea4f1d88fa11e440b4f1b89f6333e6148cce9e33169c2f74f1789e211441504f1589de27fa765cecb0ac93c4e27781bd09953a1609d8e849e2339944ee4f0f80a6041272ac13b1ca93c361cd839513a92f0e22e8bc29cab39543e74f0b84120912784c3c70bc938f62788e3c9e0f0e6c4e84f05813e0dbc19b4f03879211a2780c1371df5313e28a8c4e9dff158c2e64efd87360e5443f4efb9c66339c6674ef982763bde69b8cce9427145c28a8a129963142c1e48cb09deb053c20b4ef384f63b62694c2f91a520b9a68cc13b1a31383626b8e0c9ddf316c01d8144921f139c4874edd85aa09941754ecb8b5e0e025e1c3771db9163e1498bc28abb04cc3ce44778a2a28f223ac1af02a5045e08b816788ee15740b3426f88ea163c1374a8789ce2a1a53fc5151d95249653f856f039e12ac25289249cfb39f47774ef183d2073a6afc4b1094a357a777c99108921e1a776c4e909ca2372775c3d9028936960298da4931326244ee4d6191f20d7446843299ac20ca2774c1bd09d20772772cee512b53b9e4e881330f020e543c14ee586c625324d6c8d906c223324cfc96b12ae320c4c149999332267c4c48ee493333b9c4cc89ac9dcf27144ed835b131910b614e842c935b26b41a989fc9dcb27341ab89929dc713a427289029ad3007c00783d71ad13b8626a850c9b2322641d18890976b13546c843b7876e2ed2638c4db18e129fe2fd8a7e9dbf139c27488e69dbb08242884edb86b20d8c4d04ed9813e0db419c4ed7813e041276ac34f067137a618284b11bd13856273835b1c293b4e09981ce9da310bc21582fd053937a66f482d69d9f04840a24383819e0e0a766c1370e513b2e28b8a1a9d9304cc7194ec789d23852762c50d0b0a08ea2a7c54f01e93b0e31a88389d83159c2d44ebf89ca29aa75ecc2b0be212bc69c4ebb894a34da75cc089069e37166e285008aa7027c19c454f89b6153c2a98c690a4a12ac0e84eb799ce2c4a077c39d01dd26761ac836313393ad623e8634959f11f45674eb386160dfa67cccf9092931f6279836f18f92b3e09d8ace9d6313d41ef84d2941f04ec09b872a806300c402c46ff8dfe283c1cc87068dff0e541ce86fe9d5f22641ca889e9d5b014c6f948939d5a1a741cc88929d5b0e541ce869a9d5706f467d4ea991ea0e544784ea789aa2492752c4e713ed3a8e1ca86669d430d8c4cd4e9f89ca139c5044e9d813e0b5a535c4d514d53a6e1ce8a109d3332dc1794e978b6213fa74ac4450ce53a4e61484fa9d2302246714e8f87a6112c62d4e8d845a10b2745c3cd1c9d3a261ad89f89d0f04cc3cf4e85826a1cf272ec4791cb93a0e09d88309d0313d46b949cb86b2272a567c4db159d235e46b839511b12746408839510251b9e23d850c8dcb1b941ca83990dcd1b964e8839d0dc939fe29a84fc9cfb10f44ca4e7b88f22ccc6654e798616273273bc47d0a19341e6838cca9ceb09ac5888d079a0e172a4fac30713e91c7609d81370e391be61cf86f89833306427d4c4f989e332a734c56f1cd139ce1ae826b06491be61cb839b0df139c62c585869cdf00ec1464e6d89ca385254ec1bd0bca2a72735c4450f3939a625281ce9ccf0e5c1cd88929ccb0e5c1cd8a109cc70d544ff4e6188ba144272fc35f11e938c61cf8e309cbb)) (q (ReplayFast.packedGroup 6 0xe2c1df8afd98920baa069c0570066051400f80d28a97136c6d3438b82e610d426784cd00920e3c1d08053078637dc0108087017a02b41c5883f0f6e22ac643813317790e2e1158d891dc6152c7b184fb16e217bc2d38345071621c40998772871705e45b3431983f2048605e820081a7025c02b814b1d1e362426f8033028a006c1ec811f18b610d40698afd00660efc1d08527028a006c09783190242138c1c584fb143a28ec45589ef12962704505830908e23b046414afd8a5629545308afd0415034e0198435028a04bc28e852b01f20efc1d080d309862e72069c51d01a604825cec39309c60b8c2a5cf63071613ec51e88ab1296321c23d81bf1de10e2e2f885ef0ace169c1a28471112222244538c7f10f50d164a38923123231fc49640d3870a0baa04bc999185e320428e805702963a3c26f8097025e00cc0a28cf707b2316c21a82eb05b6034c0dc852b00ca03e45ee8af1060a0de47b4834517be321c28085f10abe060423d88a91ac22522069caf1086a00cc0a2811b023e33dc0978d8901d62f94655830509860e2c1bc80d2844706c424840d39ed20d145bb820b17be321c28085f10ace15d40eb8c11043a080405a8ba7173a01c4069854b04452f7e5f082a917bd32ae28e8f6497cb2bc409783a106f20ec45bb8ee501120de430d834517ca28ec6438a0b05262f825f2c5011b8a17bc44488a71122169c63f4097829637dc6408be50092137c19d84cd07b2014c65582db0042133406e838f099e0ec40878097010d32ae28e8f5d0725321e707883e990330bc5f2805702960bac71682e6920f252c10f8906985f015c0a584df07aa0cec55482dd0066146c6c48049028a33dc009840b090e14ac03580fb1ec130464cc85350a0222ac4a5823716472c8c2384aa987aa2aa4202811d1ee92f9602b814b1ad12d7e16f82ea96b726144028987130611ec75f49f588f61ed24e9ce7913ea274a57ec4bf150602f46538c950402019461748d181b60e3a464c8c9119a0d7c468414b80ae052c2258e1b006a051469d801f00d2122c14e8afc953f130c768499f89ea363c269437d90f63504469414b86fa05dc0a58823893a16a667a81b88aeb21c42388910868b26544df89bb135e21ec1cd851508f639b44e041e5937610fc3be414b86fa05dc01a8d890092137c1fd83ff029606e4174828504ee01840328069033e068452e852b01f203ec0f283bf1eee082c06283b31e9632aa0f2c0351b1201240f24179843e0594482414b85d2052c24c803509be208c1df82ff01f20ffc1fd8d89009237dc0bc85db092201940d782771ee107d63ac8767043e1dca0bccdf706fa05dc26f83c3069e0efc17f83a11abe0fec21a804902c607d40d5801b003e0a1403583a7063204a427181790b5217c427d89ef1416270451d8307190105e62af859d1bee0994024806b074e0ca40bc8baa86532224520889882970ba4142814b041626641bc8be483eb05cc7ba8aa882970a140a541ef9eb2267a0bcc13302f1052e1fd80350092137c0a5804104ee363c0f781f50aea06b42698def045e0554088801b07220c620f7c001006a0df40bb814b04ee01240208d8f0812176c1fd826509be0de44cc8be503de07b4269830516be10d46c48ba503e2321c19441f18bf615fc79e415d826605720f5c13308e107867868f10829707c4024803506fa0fec1ff817704ee15d41bc8999043a10d41328d8909be052c5f28df703c207ac09684d300420c5c1a2414b9b12137c54f814b1ec22aa407d88228aeb15d424c4345868a14d428088ab0f6e04cc5ad4bab8f1a29043ce41f1806a0df421a837904ee0ffc1fd81771b12012426f8f6f03e237dc6c7812d0042025c7b541f184ca26640f88b5f93de28bc1cd8477141628f4183847b18a907c628085f10af216745f28d8902ee05c4032806907620a7c0b9801b02c600040f883190722033c5f48b5f17552fa6444889f10f622441cd8c5896bf04cc50b876683e305dc0b8806500d20ec45f4817302520e3427181f116be031c0448c111d5e39947734f6f9b12012426f8aa9090a121c4118f7501f6004c7b0806a9c1f28f40b2894a86fb015c1be81b9034a383c24a4f6d855e2dd2707cd8900ae00d41be82e90372068452e819f0bb601a4032806104ee0a1402484df086a0fec1ff852b01f203ec7b683bf1eee3dbc0108d2d0726383a7bbcd8f025a3dbc0104f6d85d20ec41c880351b1201247b68021025a071c707437d86fa1272707c7f7107e20f440d882710761f8c0e184d51c1d3dd6202848702d93dce404835f100d0df6174837c9ecb0e3c7aec0f90a55363e0e38f5c9047357c295437d86fa126230dc81b1ed20c1c411435d901a20bc1ae881886fb015c30d8d8f1eca0ffc1fd80351b12012426f8ab104ee0df46af852b01f20efc17f849100ca06bc7b8cf6f004204b40e3820b16d13dbe7a583b286fb36241be806900ce0bfc11780010a5603e407d83911ede006c1bc899906323dc40ac812703de2dda7b8c379025a071c10580cc9edf186c01a8d89009200847b6c379019a3dac105437d806a186c6c48049092206bc0d880010a5603ec0f2c379018e033410581e506fa3dae05680c69b1f3d9402b8d8f02e13da63fb883f107a1f3c41d81bf1ecf13546e64f6587fe0fec21a80570092137c28d8aa9080a) (ReplayFast.packedGroup 6 0x541c74bd9808601041a383410ca2185c0a78bd89a030a0455d4015802a017c008852b042e038267bc39b06be3a5a670c39f065933660978dc483fb010401f84cf098207f2665c519037e1202664c5670a3206fc6f4848099572d8c2098b748b87170c20c4ca78386087c0ee46f98df204bc0b18194991306dc24e4c818be2167430a4c7f89ea0d14267820098e7359419d4c51822208ca61dc4271eb50bc602b82f088cf11e423346f988f23c0a372c6f90dc930be2378dd6983b11e466545e1822217825f2c4db1bf52e9e27982071a152d3e26b8b4e94df135c73b499789ae31424c2c09119a925561b48336929f068c7044907873a0ee2464c40b081210ca42fc049009e0bc2411c04b009e0e4a30dc48b093516a61eb827918b5164650589c106a627ba2a9c983079a261229ac4cf098207ea212c42509a511a610b810488470444117434589ea10ba0f4c8c912a906ce1ec81410805066e241848b02e905ee1bc80ca812f241c4c34017812e0bcc00b80970432137c42f852a80fb066c0ce81b302e9005e03e838b002d052e2438ba70931047e0b2817a81fb265c1aa8361129d01f600b834f13320a142a940178b22025c26f8017029616a47478e1b08960f4c01d812f1a2609dc177849d1c5a01f43048d0d077e182c0a2811f070a0e2408d8ed11d0203f4271808903d213fc701887110c2214c10f85348297005c2c8809702960bcc177828505aa0efc1d08823086a0d140f4c83f147a11ec0f443458a96108c1a285010be217640ae81bf1b9e04cc3d9878d0f6a1e5c1838dcc868b251c48c83451e323222211c4230c350ca62f6849c83d320fc3db88ab1296321c09981e903d505e60b281eb1a4a11a20a5c09717ce164400b809705e60bbc13282e305ba0ca421a817913de20fc3db88ab12962874099814a865312745308be482f329bc28085f10ace16740bc832908e204cc5d54a6f903629bc4134c118526282a5f3c28505e52f961d983be97a7146428a8948802f025c1798285002d2e6628c8860956b145c28c893295430a147474a9f8906102a2ebc1630bad16a61ea8e1b0896120c554840b08123a3200bc0170a9616a423b8a3d115620fc4f78a2f0f6e252c23d839b19b116a600b8097115620fc4f78a2f0f6e04cc1cd82ef12960b541718471143a15942b683090b5e15443078327019e3d022bacdeb02d910b6027857488471cb4224880e84c30e6c3c64017812e005c1bc8b9883e311c449e417992662904491407d80c206e200bc591177a025c26f807d1d1e386c22583d304ee0a24097860b1172047c0a28013002e046c21682ef1a1a2a7c6b98e8108460de42cc837c80fb025c177859100fa16a20aec861114e22a43e783cd02ca2a8203ec591177a098403e8df7156a067c5308097086a14041798da50be217dc2fd826507f60ffc2b385790b3a155c2bf823702f2053430d8be903e205743b387a50f6a1e5c28c839b08f634820bcc2e7009e0ec40bc4b5b843e214a0bccbd317ca0084067812d038e2d6c10f8f5702f21f8a5adc8610fee1d9c0998f42956b16445de807d09aa025c5ad8e8f1c36112c13b8289028a046c216847f05de0b544bd8911130a2594402839b0a32059455a4b5b80fa16444bd89111ea225941cd851916b52f965e9838f1a5a00825f0c449087a1eca5e9c0dd17a5067e0cf817097bf14ac670810097bb0ec41c84bbd80d206e203ec0970b220f54179826505de0b8c530818303c201f4201812f0c163d3460e8c93065203f40448dc480fb2e9c53084350926102c0b6801b19263d0403e4ba7833e0694205418387aa386c241818308152e760cf816c96cf112c6824b51887e1dd2530c0650371164610b809709be29842958591036e32b41234591842e040408281070b21047e267811f1ddd2ba60848c928c17006c3054a61842e025c26f852b098e0cec42fc01502020414025810700f2332401c80010aeb094c0104313844606c465f4121836e067204bc09709be085c090852b18e6132407b8ab88243025c09082171b12137c29584c714aa0cec1748001047e294a090c097042e362426f83130a56295468081208627025c10b8d8909be0c4c2958a550182266453043138242025a0a5cf3508e10486019821709be14ac09080570289048610b80ff020f007c00d851d1926329c03380f99a1a000204bc097013e03e404b814b06d20ce207cc097029603e4090810709a23a72090c4df15d20cea083c0570066025c0a581450036046c0f783131b1203dc64982d70672042408384c302420312189c09701f231ca0f7c30f1d3903e604b814b1d1e362407c80fb04320b5c19c830509861334268830f06220c4c1a7833b18b60ea41478033028a33dc21a811b0aea102c249885f043a07bc51789c114762874505829307462f9a0f7c5010bde14d42d381ee90bf04845a84575886a29fc2ba885f043a28bc455894b147a20fc50e839509b606fc61d485f8066051408d8cf71b1204846438b668aeb04bc1a785010be2159c42f821d0a6a15d242fc34f0a0217c42b38033028a046c67b812f1b12048406281f90162019466b885f08e23d0a090c121041526b61b089a2919326b41b188c881a715a40e74097812e034c1c5c34f0785034e04b805702963a3c26f80d30676100426383d707b20f5429580f901f6)))) (q (q (q (ReplayFast.packedGroup 6 0x329615f849496430d0c2ea4b1d80720292568c41115a12a2e26f85291516343c0248ca496372bac2ea4a95952a2bac542834315b12bae26e84e115d62c6c1a88359110d2c6e57584dd1e96383a575c4df09ba2bac7078355144604dc3d14aeb89be1374270835106b2375a54ac5d514e10cfe1a1833f15292a361a085d494ef2a3458d8a77163a1752572c2fd00e91036206840f08222c82206caeb081a2b924cdc35513353d2e1aa889c96c70bbc129828c8c4f120c313415b96f22d8c0ad8b5c9e8736040918a9e9e83212c3ed813b11e92d360ad8b4c8b670c242d9837e9e6b0e6c1ce8662875f0ebc5ee806a8107020c0704f0d91c6248c10f89649ad724b4476821f12d50eae399871d0ed9002624a84850012101c26183c307520ec4085864a8033146448c400986ea002462f83a8801312542428cf51bee002400c810b00d5006678682e319ea127428d8d6b0b8d002600480191b560eac1464f11805e30fa786c375075135ae1c984c3099a0a8420282091ad53c0e006801f05193c061ba84069d8b13e476280169deb0c1c1aa83269ae302446b84ef186ca0f0a777c28115ee33b2773c28510bd3b16027804904fa0bb25eec05d00b6013c0258bdc9a4f135c69345ab873a16aa1d5c05d00b632e41b383aa87030c2c1c04d7d873a146476244c5898a35f2772c20905413b3e027804d08090cce199828c9abb35740e94ec184fa11641798401197612720e5c01f003a072a75fc28518e53af623c8f009b67307473d85cd094a36ca757c01d062a2b261c98ac907193a6e4ad839d0d953a4e7498c1c9a07110c6814e978a46353e2228d4e9d0f0e741cd86e89d073a6c3804e8185b60e941c64dab809a013c2ed428b851636aa73fc3d902822ac2622c1c10116074220dcc450836102a73cc39d0a1939b626f8e6c9cef06c42054e2385ba0a8a700c5c51a7334e425783f48233165c2154115822a04640e74dd793c604dc3c549c58e1e04dc339488b89d2312c719481d8e7a226c09a87c68bab1754711834f09ba362c1e1888a8ba700ec2e9828c8db73a0c74388288bab388c04885d51c020d841af86db02d227122eac0891c46137c26e881d06be1e545028137163e175240ec089069e375c40e84df163e0f0c74189f8903b0d3c1e184df09ba27e44fe863908fa2c7c40e4e6d831e051a732c3f51c5b12bc0e74e2389c2273a2eac147155914e629c85d49c1f137c27089d70f0604dc4404d5188fa3542700c4dd1c01313e23c8c4e9c03223c26e84e1139a024437a4dfb89d239fa4edc7070122276a6f7c067188d375e1a784dd1bae37bc3ca835f07861e426f7c4dd14160d3c26f835f088a0f0c4fc4dd789ba13846eb89cc9bd702443344dd789be13844e384450efd271627086f1111602444e24b1d86860d0458e4dcd89ea08026e5c1bf02ca084a6d3c4ed1de935ce3208d81092d35c61cf8c709ad3138461b4385826a356a12fc25f070a0b9a6b2c07b004135860448cd5069e3802582c393160a0e326a8c13b0c71353e09b86389a770a141814d0b829e342a69ac4e115dd34963f787bb026e1c6a682c0f904a60002681ce3f06c23a4a67dc03906052a7e1ed8a9e97d7120c3024bd597d610445ea4175835605d2653c4ed029e329a658cc1b043e15da642c4d9073e1432395c7ab0e8204ec39548a3826604d44514bd997b2213409987dc97b304dc09a87b8976700b47674ba3842e04025d0c35b09ce112427d8c851da5290e0318a42919713a427388ca8423070c1084ac98216038254ec36907851be67118b648cab00b462d8148876f0edc5d946518d6219a40a78704834f0f4c22684028247048c0d3815284b30bd412c80748c9b27b41b48a2c8c970b8c1c9464593ca0da45124641835e056231cc639094235c231ccebd09f918de0488631873e374a316c3a3159114de29b8cee8c57136c54e462787b610aa311c2270491187609c84708c2f0e642864547879214c42a386f907e5184610a8d02871f135c658412b82e205b409582a280c30f54205405f9a76161201fccd5002b3304531401189ce18da003c61d0c56004400a838f0c8218441a7864b19de17c42ce8567000e018402f8041007e188c318861704060db431c839b0c2a09941178627040211c4267812f026e1932315c015071e19041a780070c620db432586390736185c3138cef0be2167430a8265060e159c26a851908e22a740978137078a1932308c34f19de17c42ce80071a4a18c21c7c655002a0ddc6fb40159a9e004430e80150c820e3c0448041007e184432a84e719f633bc0dd81bd0bf6188c2bf82030402372c3154611800e31ac318438f8c96010c01f83590caa18441a0833f1741005601f803d01950046261862d00223c143258f530029004631686110c8a34d4261805f002203841c7462d8c9600543168654802b005432886110ca919463208651002a1952328c4f309e2188c003863106ee1944020803f17b22e8a00ac0150c56138c6794cf78afe08ea00ac0150c9634142718cf7098637d46fb4d3b8af234ea67bccf70c71119606884648c5b0d6431646338122338a316c0070c5a130c3194d3b837e0842326c33b0c9934961b6864b007e00f431c8d5114c518ce1a7853b0c65342e0e181dc9a0b195430880159a6a191425a84c300292e8e5d18616802b) (ReplayFast.packedGroup 6 0x300e670809103a50d0e2738dfe8683307c16b414982920d1c1a08c02829330141a18c088007000c7f4811b0292046c691400388b2000a7ddc51d09a6195618b831500410526016814907a619527adc4cd1f75348e6918f5b09353fae1aa835f0f213fa608d802d04fa0522001c02d0005310e1988c428a7f35e458e833a856f14fc15b4fe7806605227f2c51912953f8e1f1816b0815355626d839f01223552043c317010d361e0268d869fc3233447b829311cd3ede7db86c69fa30f1c09b8fd099a3334427d4d6586c20d7c404403d807a00ac6b24fdf9caa1d0c7eec135026e1f3a73bc1a91ced2d7e4488355111109c61388b5e8eaf1d3c3ab835f0e952d3623e813516993f6e177863d05d53ade09b8cfd08763ada7ecce1b08963f5e0c6849c9fab04bc2384fd39f0210ca7e8c43b07e93f3e69d84cd1561156e1ab830b0746156a7e6c2190e2d31e61b68af8847331e411c4649998219222bbc0d10aed3f2e28b851910b1329e0688fb88bff087c2ff8ca6989f135c6274577843e15dc7dc4fc98316064c19d82e908093f1e2748d4293471b741cc89a29673135459c4c2f985e126239ac73510ee112439f4fc589ca10fc27e4fc38e120d7c3764e959d2a1c3a330c6df087e198202fc05f04711cd621f87349f83087c0e1856903a1065e0248196929f253c11740a5803a003c0524fbf9f7a0752765c0d11d9633520d6cf57035a2e227dec8610d8e02444914fb79f6e1b5a5adcb5b10c13eee04383dc9f73087c1084fb7843e1aea7dac39b0d393ece0df8fb1826e3bda74dc4d909b61cda367ce9b073e0e6c3674dc39bc222924bbcdc312ed3c6645486c30122247a0e9ccc103a537864f28de10e1d2abe0678aae8697139c18583a309f63c641a54eaf813202840104e73873639ca2d9c3970b6518ee157863a85bf0b7c757411f88f6047a079c39f01e503c61ce80f0866b0db419a4fab89723eaa14cc20705313ebe28d8dfc9f5b146c57640d7836e035a311c2030c452a1e26c8a869a1313646844ef788f23bda492c4db124912a626c84a89a0f11e46834e4f89ce393a5a7c4e5169d3be623d8ef89df711e477d417f88fa05fa090c21502413c1e1da8f069d63071c7584e05873e38a26bdc4431c092e262618d7a957b2e241568abc97132e241588b829f57130426784c71ef13ea6051809b07b93e9e0d681589f4b376c30a4ab386da2aca7d1cf9706fd30e661c8f0486d70dac26189f29f43116c13e8c5b09823d22677c44709de0a4c1e3814f083131062768d0a9727115c5c9415582aa31041ec84028b6311441048d1082eb16c4677411d823a05d27cfc1b70b6e04826acc4f11b9234bc6ac81af1b093e761ce85089f370db457a4b4185262d0269ac2171a693dfe10b8f7e866b028414183348bc7054409640818102178c19b4f9984e60c0a7cbc2d505d52f6e220814f17b5090e10a824299c302446704e17851a00d417746358c6a099470b85f1199217ba7cac96501221b5a7c9c3d5002e3e4613e8aba866700e4199425b8396096a7c7c39d0cf93e36068821098f331e40ee4f8b89d2194e26a86529f1304dc7164f878a32070c2f24e2d89b6142c29285310ade38b27c2c47d027617142b38e2d9c5a0fca1c4ce0f099a192a0fec35919dd012e4e089af06b22682021cc671949010611084048027012c08882ff076206c40888f851f0e085c082801309260f0c060824a8027044417f83b3008601040098217022206c417f83890466080c12581fd068a088c0db8f749f0f06c4211404b822206c414a804b1f0b2e8c11744b3878e13ac2594613837e184a79fc30f05c62c1416b464188f23cfa0c4c3d51c1e2b6c68f80330312016220fc41f0c813e0e13e84009eb310dc2728cbc968313ac2d3852d1681039e17b8f5881c30384073810b07193e0612d829c9eff080c1224f7d88b229b26d3c21f12ad129e28484a707e114e668585391b4d3dee10a8d349ef3096c1474d6d8efa11144da43b9877216e41bf41ab874e23420b6c01f02da05cc0d58d6c9eef04dc7b181d49ee30d7c5354eff87c6383a5a6ceff07e52d2e28c8ea688df315c2378a9e912f2d645a68b4a912b225439d87c51b06225a14cc37709e60a622f3c4870bcd3dbe14382d69ed7129c6154f69890638da7b2c21901fd3d8e67383f49ec304dc3ce4c2f832e30bc1774f5d85e60bbc7acc25305cd3d5e26184d103f534c610b8244848706dc12142578082095a196c39f012234c41964f53854e005a7a8c4450f213d360978ab09e573cac5124f4b82220ec2707c2e30809343e61981b899af32ec6198cd6994b085c1234c3b85ba181212bc11b04ad2c961ac835f12b12c861ff82f2824f049c0aa4adb87aa0cea212c421084911be1ed846f0855043608680b084af095c5924ac785fa125212fc2f704bd2af61548b849517260c4a3821f12052a06480897f043e250a402c8050fc6087c3fb4a7198422402522c83f10620d7c40d41ed83da291217dc45f092907b626e81b703da082c55b41ed987600f425a84bd156e030c05c8a7115862a040f685d506860d041008abd158e044417d8a8a950b2b6c5428ad9164229ca61dc0bf156d2a5601782f283db02fc0db84dd041607b426e84e1078626640228c3b152a329403ac2fd00e930ee26f800280eb30ec213801f00e9)) (q (ReplayFast.packedGroup 6 0x4ae10b8ed6824b1eb421f8a32814b10dc22287b2808b35ec7f78d7b201e1dda01ec12b054900e602284350072089c1d84039886a01148138c891a263dfc01c8495077e0bfc62383a705363d7201cc4f5008a080c21a8039093a06d47bf84f91a26072466f806b015e091429a81fb03ee149c29481250586029401e817a858702bc27c8d9c8393011401c8cdf0406344c21a849d18ce387c05781f7084e13d40fd81c70392091429485270a6a3dfc16180a5163a00f416642c3886a011466f82031a26127463380af19123dfc1618e9901890d166f58782807301141018345044e02bc1228e1f03ee3d5c29a8527084e10840508425187e00e2212c36d2055108606280c905ae0db478843b199ba344c21a8c6709390d166898045086a127466e8c66866326744d54039886a1254244849d05a2089c6448d1300720bcc64f8a47191d00e627084f500720cc413a8d051b1e090421281f8866b0c3c58242d19a2610d4633861b00d50a6e7f88fda850711e43944273a03a3a9a0f9c2151f3d01d6270851d061e134a022cd6d0536011408883b11c6d011614d8d6d1a7a0db468984351c6e01140a8807503e6079c16482731d5e0322022cd6d1a7a0a6c71b848b0912344c21a8283008a0d1426283dd015a0264765806a850735b469e829b09ea10d414181091aea11bc79642cf94ba294a14dcd6d1a7a0db468984351c3e122414180af05360b441648c7f04e634140a8842120490a0e70f84890916344c035404586da011414182ce85370a6c03a8dcd09a20cd46c7502d9cd62852815c4e11a2610d416482d104e6267a812c4e1183e267a1d8c489076134f681283a11ada05a47a8901d09fe17e48118f2b0afa34f21d8c169076140a628c8fbca04b35b4812901d19e6407a813c483092940961e08f508e231c440fc50238f1a11144f24f519ea240842228de2a0431dfc1ac87829ea338bc1aa835f1ea13c967928836a03f1dcc222897ea03b139c80dca07088a1e5a80cc1511f6b3d9419b830304ea3aba7b2c311183e3abc14383389d770ec40858392833313347d48336832b06547f381989adb35b42248eba9eb707b45304ecb82123d6a75dc4430f591f263e488a899f733ec19b4df7873e3ed20bac39502e936be1cc8eca95470e7c5514d6986ca2bd2043c0dd010d2a2628a8a3490eb089c03541d3860e02440e983268dbb3a1c1cf87028db30e7443a404b8dba012c36c499b802227024c6c51b1ad1012e36e839d1319004646984e90096004400c89b50dc62a2454e89af073a266c270847908fa26fc799880e95131b8c27489951b5e266427f8a890be10f9e18483e69b5f26d41c589950dc613a454485f1203213ea544c5670c6621ea025c8bf1eca234c54e804b1511266e80c8652931f266c4c74d319fda2652544cdaf12ad08466fb8d31163204441df40118022085c1088f651d760d3c54484c919193aee10b84e1157e135400c8919136a234c4d789bf09d211e41e484ff0be23e1c182887b1c8a3aec40783951ef6269a80cc4450ef93d9610888d3136a266443d8d41026e1df22a3c4790a8d084610888d299a3058c06b421189d224644da877d0716111443d813719a1004645f88d3002224644da8a9d009630842f885790422027c0678f65101e391443d401191a624644da80111329405e02b8100802321ec4d08355002239140448b1f101d3a360918e8c9b4f02446a1448f891a123c03548bf9ffa22fc7fe8da712113ff648c821f11a505ce7fe8604825304a40b9501589ae32ca809c39d0ca505d61ac8174a023086c2954635878e139426a8634a01f10fc4d84ed584ca022476a46a98d520e74466500d82ca1e3a805c1bf1df14026671900781122c7a802c2651bd218aa801cccf1151339610c8ce48397072c7c04fd3899a13447e95001821203fa1a0cce71fa1001e00383409b0f001c6c34fbb800e3eea32ac0070ca93d6e0038f5a9d5f001c7574fa9800e3ea2020c00700810f7600383dc8087001c02145e7800e179a4cfc007133d2a5e0038a96875f001c1d74def800e37ba216c00708593d3e0038f4e9b1f001c6c74aa5800e2a9214ac0070529319e0038c66988f001c623406b800e01aa010c0070041307e0038c1e82eb0e8c0ba4fff8aa23bd27fec22d08651b761cf839b0db93fee04283909ff3085c2e34dc7826e0f1c0de8e4d1b8d3fde67e8ce71b053fd61ba83c28707086402b82f102060b541c14ff397d6117a7f8c059001e3122464c3db119100b60168d5a87cf3e1c1f38a40805b00b42e64fef888a10dc3bc4e179c2e317a7f6c35513413fa62698221800e0882618c51718613f1e13a83029e73054479c4f59837e3d626fbc2170495001e0038df69f8b0c1c7c3400782d2001a6ffc3071a11359e1d08eb29a17087c11b4b8d86b205d24d9c1bd1f8d14de1aa8537073e26ca518c39f1de926e6278829686930c1c1a449b386aa18523d8c7b1136628c422389b89367110421d89b28f631dec3d584390f6118ee31d8b8c8337066c22f4acd850a359a254c4a903a212ac2588acc856f111c15b433d88b6101c260833c95cf115c1b78ae699c30f6408d840298cb087c6858c651f89303e0df856708e2179409783c50805207636d881c9813364444f45638a52092a016c563023d000e0168003187d301660782a91825) (ReplayFast.packedGroup 6 0x1f4413284e71991004627c801085e3339423682f084cf099c1e583f098e3087c3f94c47837a3be2610c5010be2159c2e285150792401460e4bf797ee0aa45fd48139ee635941b1881297672fbc5a8ca8108fa201218ec4d5079239ec18e8480966334c41ad8361139d2c06363839912652bde516839b13d92b3e4f2839b14492886741839507321c2237dc395073a1bea4fac6d1073225b24ebc8db073623d24e5c677073a1f6a46bc8d707363cba4cec959190a1b32492c6c3073e247a47fc4d50a12194c2c584a109ce13a41f888e8870709941c143d191be21143eb8dcb115d0f3e1cd879e8197044458c4077819601dc086426f87a20f3c13748f181122b0244dc6ab06aa1ab2427c73d06be392a237c84b06be21121bec0911de909ce1af8e2081b323d41ce86b2819b38e446d4077819a01dc065404b81b2012c21a836d0a5d044e1b6833706da3e6475740d9809611bc1398de5007210d4644822b06fa13e41058b03160230da055c0d90156044a400c3cd1f891f861af89ca8c37186c1af8e6288df09cc21a81c908dd1ea60f6852a88df012c0b4846f00720d0c7a884ff0be23a54811901b0c6e321429b83eb11491e6e7178de285f313a4427427384e60be402584351f061dbe6d28eeb1f2109ce13980a48e9310dc222876e8e6b27a41af8a288dbb23dc1af88dc85f309cc0258435093a33e424a80a505f21b72392c03300b11b767c1827d19760bb2336c8b506b222c2168cd4110d509ce13982d11de6012a168c04b089e0b4232cc4df18650b46025816905a10ec64bd839b12c90b461688f2b0736408a168c2d102d2012a1c7c8fb06be238a168c04b089e38dc23f82d109d22f4c7928f2b20460d7c27f8b310be21f244ce89f485a32f4c01c83b105a211ac1c789008c132bdc46c839d0d55180623c883c88d711ac3ee84790fc111ae23d847d11fd0df601c8a81088a407c235821f0eb10b461be83b102ca0b42235c767088a250a1bec0390e8a111445b436586da2bca141c5150e2909ce025844f009609cc1418365088a1a141cf839d102a3bc441443658cae0e7c1ce871f1de21c8a141c04b050611141be846b069e30842f885671d921a7c1cf839d11060d9444d446b886a14bc1e18e870dba275a1bec0390d660e7c1ce839908d623d46b488f08507012c141837d0cd60e7c1ce83990f0a1e7c6b4879a86fb012c1be834f1c8a19641cf839d0e6e0d9439e437d886a0f0c2978bb31e6a1e0a141c04b007210d432d839f073a11ac3a783650a5d09ce02582730f920df416884e9050611143428601069e3aac713808918f22052300c04b086a0f0c29788291c522052141c2830e490df6025843508f611f41d8870d0f5204cc6a0834f078614bc5108e2913c109ce13982d109d2012c21a846f1d4e0d3c1e1852f1ea10b4601c87dd088a1c62139c2730096135421a846f0a1a14242c28c6905a20d3c297837d0c021114764823b10d918063a18acf037a31c433580910f090df61d8837d08d514be13d8f2d15ea1822168c0391d4e13a4168875886fb145401c837d088a2f644268d550d650df63978f1f0ea10b4601c844517b22494426427384e611bc0258e3709120b440b48b311ea209ec63c8c9f05e509ce1d8846f009638dc23f803909aa180429782731e5a0b541be446f8a2a377c5444273809605a401c84f908d609cc3ab835f088a23d2235c0391e42236a139c3b10a2a09ca1d8c03911fe11143aa437d9a4e11ac0b288b68097012c1d88d6c809720041be846f009639f2237c37d0e69012e025838b0cda2d4421f874906fa11ba5a8c66d00960df436f838b0c6d012e336837d009526061cf8091198d19b6336880189f2005c6b6466d86fa1cd41be8e7d06fa00e4224843d06c21d4c27484ff0be2159c319866c8cc3260423d880088df34fc330404b8e6a39f402586611c522d442374b83866a2b125a9c36309d233ca58ec2af05662e0a1bec4351ada2d4c6b68e1b025e0df4623899508922c721bec37d06c23fb21becd6d1c3604bc01c8c7f08920df263fc03914c329843ac4c4780722f864448d4111c52ece1cf839b0cd127d64fa872c964b0e7c7214b1d86b61dfa57bc39f1ca52a9632a80df072529866a0874293a326140488fff0ad9271e1ad8361138d1d2601c8748933b159c764499181820912412cf0713a20e5c412427784ee316a4a7c033006e04123bbcdf70d2e0e744404729850a316a304cc570591131628a87b480773fac8104039807210d40e4843519ea127401d81b8874f0f547c8403b886a00e4262803a83cb0e9c1df403b807210d401d81c989be125424e81c903ca0be467c8a6d031a2afa0f2c1b705de357c2f441c9893a06dc24a84df1d1e386c2448fd904ee14ac0e480f8807700e427c801703ca386c64b8e8f1c3600ec1e984f509be344c21a8ed11b1e054424a849d1fb63eec241848919761822113c203044e02bc0fb461b93ba0d644e74535964a259c1aa895a898b3e4426084c7099a09f42fe8f83089e137c644849519f22ecc17e8da889172b9424a446f93521b7c4c88e2910ed109e1428af71a75109620082771549108621a8c888763344c21a82c38b520a145668c5b05370f6475741e597c207920e4cd0d129e1274177818f14c105ee24a8e131fb5049623e8b4a807300e4052c0a50249))) (q (q (ReplayFast.packedGroup 6 0x96012804b09d2326a0e2cd0b10b5059e10f8dfa82631b6434a40fd81fa3a844fc40fd86b626d2045c265158101ce7738e7f1eca34ea012c07301160b4428a84e9009613f42f88567004a03f40b3847b026232143498ec90cbd059e3de867b0c661fe207eca9d0115009627484fd0be2159c27c820b01fa04c4012853510cd009627484fd01fa04c42f785a70bee15042f8851509aa0c1c1aa8167004a0e7c34981d90d7a112c607416786e611645ff41318bee15042f8856709d221944ac8e33025e386c3ff834c81fb13a427e85f10ace0da46ef816701fa0d6c098886682cf159c431813193e238ca07ec85506d22ffc22580fd060a13347b3828b0c5239fc60f40fd86d234ea046c259059501ce1d582d1009613a427e85f10b8a159c046813100e603f43fd886481fb03f438e41318a2a13a427e85f10ace02342318e7b08f2311c6af8323150d023643686d10c662572039c177054e13a427e85f10bb217142f7851509aa11e41e48e7b1ab60994013846300e61a4c4338865011a0d54191830704d20bac5a5848105aa07140b3878e80e713a473d84fd0be217146ad8027079211e42f7851509aa06f40988f8b0bca267418e8073061a09b2231c59d0c7e1a4c4338a3110c90eae04582d100960eac27484fd0be214cc1b485150aaa022468d833706720c141328e7b12d221b44a9896d13ea0d6c763862b08c6359c1dd455589d213f42f885670a2a13546f18ce308f239ec349850d04ca0e6457988688757012c63c84e909fa17c42b380891bc62154676434d929a257c6b68768827f1454693408b869a0b440258c1707561554367802589d213ec2f785a70bee15042f8859d004a219c43188650fca3162012c3e509d213ec2f785a70bee15042f885670a2a13546718e330a1a04bc012847b1c360764319808b129a25644af83cd052604fc40941d98d921b3436581d90da515561d5804b09d2305c27d85f70a8215544338863050a3a3c4378d6d0e65155602584e9182e13ec6b485f0827f1064186814f185a04542aa813e8757012c2748c1709f617c41d587fd10c621b468188648757012c274851510021a4c435886d073a0eaa400c04b182e30844bf434d85a23b041a645358c661b321a6c2d10a2a13a402588010a6a13ec2f887fd0d2621b41a688648ffb1b3c3fe851509aa3842400c04b06da14ec297830508a621547b389828ffb25cc4ae8e050da10eae23c865285a30b4433083aa8fcb09940ec8e8f10dd19860b4853c8757198402582d10fca05a4274831b01fa0eaa3f2c0890fc91fee58888628fcb1454274804b09aa13f42f885670fca338c623886d060e0f2442a85e48fcb13a42b385d919c621b443383551aa9198602582d102d2198454e80fc8cc313a433083ab963e13ec2f885c50ace0eaa330c4e90112027c5a1886485a30b443fe853d89f2005a036c06d0a790b463fe804b09d20b4429a84fb0bde1454330895b12ce0c1c2278975079a204c43546618ffa012c27482d10a6a13ec2f8851509aa113c4868c8f1bca11ec33087fb10021f92486c7ff025e350443247fd85a21ff402584e90a6a13ec2f884d512b6259c4b9830707923e1c48647fd809613a4168853509f617c43fe8976993f015c5484977809613a428a897712ba323c58f8e5c92ef13a427d85f10bb2159c28a84791aaa323c6af47fd8b3a0224327886514c6219a168c2d11de6305a168c7fd013e25dc75f812f05a125de02584e909f617c4299809f050a3afc74e8ac1025e0c146a0886910ce0e8c64f47fd809613a427d85f10bb2159c2e28cdf12e625dc1e48c1d1ab6099409782f10ff9337e025809f12fe14542748479184239ec7538265072a337a6f7c8451d2e1d2a6f5cac515e602241328db293e304bc7e746f18de20e644f84c4790ce1fec62389689bc7338c4364ddf88b23bba6e6c4fd0be2176423c83c91cf634fc615414182820cea42ac1bd10a933b627e85f10a2a13541e48e7b0bca09946764c71809637346fd8ec918e13736685876293c327843c48d7b826e38ca38cc7510e3235443974d318a0217cc28a84d51a622ed406c8d7b0e9e1db432d4da99bca005a6cec3c91e4e34fc60e4d7b879211e409b8f2699db0c146764d6d879a35b26bac12f1d7d35b60a78293083135a62b38e331996338a3ffc4591f05026e051809b152d1db61ce8bb48e3b13a427d85f10b8a356c23c85ef0a2a06f409b8ec7063a1da21d5c3ab0eda1ffc764886c8757356c38e83ab026a1ef24e5c04b09aa11ac28680d9139635446984d6587363d0242ac1c310a91ff64358e350ff9357e4ae87f91c6a21926aac4791aa9356642288db1aa21f5a0ecc30709d207626aacf1b07923a4c69fc12f04ca0bc21a6c479190907661e68f67052610640ec834c9a7b0c1c7b34d318d1e3e744254d2788f639e266fcac110d133764748d510fb1332e09780891d7d1ec626d8cca808b01143d84c6589ca31921a5c3590695313624f8c4c98870f7c79c425584aa310a13bc3d704ed33261888f288053149c014802b0209327e1ca8fa2992f136c6644a9187362a42253c4d7094d14e6276853887730e541dc4c8f87363dc263fc44d1ab105560d081548967135c2594c4d8a3e3daa409c4db1c9911b628c8c4c86bb204c1ae405d80ba37ba1e5c5c509aa35441e48c1d0fb2) (ReplayFast.packedGroup 6 0x2e42354c48317d63a3454f46a789062322091c48302e50186091841f00c119ee5a382a9169119a6007828e8ccf2a7c030845e809f102c152804f044119861168a5c80ef01dc122465f96d60aa45b6463b963a18ea320ca590552296a2cdcf6d16f114b6296859a8c3b1134688450780d232fa252c1111e9601a4119446b96b2141c5ab44678a3a334a213ce5109f900ce75f8ee7050a0bcc01980071cfe01621e8c6ed073227521ddc7ed072e1fa218ec6a307322262134c2690d360e5c34b4269873e0e6443f41398d460e7c44440ef8cce0e5c33140ed8b8a176460e8edd08cd03664e183ba819b19a41cc8798812b0b7c6c7406d89ce3a2a013c4e706b229aa012c027004a2412013c06d012a009403883430096009428a809500da04e423d80270cee1f5c3dc8aa30fb1009e012809500da012c27e85f10b3a159c01384f90416072447180cd108e1ab44c288b0819b116426f83550c2a09941798d8914aa14ac0c88b6880db01b43308026812b2a74036407191c60e7c35d4027812a0094025802701da17c42e286c91ab5009e03885230a2a009402580cd01b2009c27380ef1b1a235431b86ac804f03340388025009603640bb83c90a46145427e8e7b185617c42f78265004e159c2ec8def073e0c8c134831d0d1e33540e081459f2e045a06cc3431b9903361a1804b00da0da473d826506062bcc1888afd077501c6025802500e2145406c813908f2213435988db019a389a09cc65301de2ed206cc04b004a01b4038851501b2213447488db019a374c5438089163e11aa06cc51508f2194c0b480d881df139c252889b1b1a35c446a40d989ce1354465864111a901c6012804b00da0da428a807108f20256012890080e3194c273884716720224366833880db01c4077802509f201b404a8609028a07a204ac34f050a197c33d8af30d620e64477406d80e203bc012804b0a0217c42b3809500da04e41cd80d88273211423888ae80db03bc0128071012a1824025842711ae0dec07585010be215e42b3806d0736212c3ed81330e9d01b63eb8845115e0f4409c806d19a9109e30484f91b51025602580250a0217c42b38285012a0f2c097842710961ac46e2839901122b044774427873a0e5434786af11e237121e5cee71d7e2ac404c80a1152d0256142809f1d7e2b040978095072a036642584711169025642484711165022e09a802c80e303bc29180250096109c03880d913ae11bc6ac8d650c7101c621380ef0a46009428a804b0a0217c42f785f31396022c03889d71ab20f246b28f2680e303ac04f80708117148c1bd83951d523d046674071863615e42b3808b109a1f7445b8e071b961874036c07100da0252045c5c5079630740458848884f03bc2918025009613e421380d913ae11bc6a7875681b30d3c32f867b01b2212c35883991bd623ba33dc363072a0e7432f86af1f361aa232fcef31829109e2918d3103b214042f885d90b8a148c3048d9d13ad03be077867b004a145402584f9071e14045da85f10bde167432f842711b2212c4738aa307561ac232fc47b004a03bc1c7867b0fae1ee43ec83070c2a139c1328e8f0fa21f7c1e687b0884f0e3c28085fb0afe08ec42188c1118638141838c9f0d4d03be012867b01de0d3c60a8459084d03be012867b1dce0a1428a804b176a11ec077884b0fb639fc32f8089013202846e28a971e9903be02580250a2a19ec5da847b01de1f643e986cf89ce326a077c04b004a14042fc857d0be2153477382851cfe01cc367865f0112026405080ef152e211c66c8ab08cbf197c63940ef89ce3b9c044809901420cbc54b8ab1025e380c34780ef02ea2122367c2851a8d19ee012851500961b3c33d88f508f23b7c329467b86b219ec23c88e88d9f009428a804b176a11e448046cd84ca23fa365ce5f11b51b265ec87188cf7135428a85090be60d0c27e40ed89fa139c66e8d8c804b03b401288a90cf6009445481bd009613a427e85f10ace03b44018ed30ee11af633780910f111a4e764866e8cf713a402584fd0be2159c2fd857f18e1129e27e85f10be6171425343e78b3a0f9a076c67b004a13a402588a9037a03b434986bd1a86059c78c46bd804a22a433d80ed0d2606f4274804b0d921b52349c1bd09d2012c039834f1a86332c6a040ed804a22a40de867b09d2012c35e84fd1a8617c42b380ed0d2602444f046938e1a13a402584fd0be2159c36588a881db13a402584fd0be215e42e288a9037a350c04485f3111613e426a8c790d9a1b3c1b48d1b12aa0ce4182826517a617944cd80ed0d260fa450189410da30d6c6fc40ed873203b47dc89308d9f13e44cd89fb1bf22d4c49c46cd809613a427e85f10ace1c34365cd7b0cdd1af645486bd12f91b266d389608d7b13a402584fd0be2159c6bd87708d27012c34988fe8d2b36240ce4693894e284a195c4ad065519ee01284e9009613f42f88567201222a232fc143000d0cce0b4825380ae0bcc58f83c312c6094c199463f879239ec69f8d5a822f045c3c74629941a0e64381455590363b243c6453582d2005a231c4f90757051400b43738f820e6c3e341459f221ffc1ec8da51b520512077c907155e03ba1a6c4e909fa17c42b38ce3011235d4445427384e621f41ac8880861b1e6c0b482d1938e263a136c8570736216a0ecc09f163d)) (q (ReplayFast.packedGroup 6 0x13f42f885670c0a206c3468e410f9d18166a88fcb14dd123e40d86370d19016e1ed892f05c60b7c3028e0f02d6008402d848e824b04941b4c04b088a110c1f2877d04d33da4052413989fa17c427c84d7156a194c537881b148a1f8c3fb83e7104d0496092851508f204e413483690cb613a447d86bb073a23c232dc269027204941b483c908f2145473d826509fa17c42b384d711e237a451085e515e606f41a788fb0eda1aea1b4c269024a11e428a889f0d46363480942698272138409284790a2a09a410a8aef06d211e428a88f11602196c2748ea507321aea32dc3c9116a13f21b4cd8d063a194a134c269027204946c684790a2a39ec3298265063a0da4579434988fe03b209cc12502720d243478ebd0f1a049409c83490cb61a3e23c85150d1e353c3a5468f873e21b21a4c139024a0d2475e86728cb713a423c85151f162d0c1918e7a86931a940df8ef7026e196a09cc3490d1e13a409283c90a2a04e4444468f824a11e428a8845073e216a1a4c125079214546c686910d1e1a5c34c81c3069104e643081c306922242092c12502721a7438a84e1129208546298aef01d2034450d469d8272138479981248cef23c425087c7156904e609281390cee2414274888b168604dc35e46778cee085464584bb156a1b941c784e90d3a3e2a1c7c6bb071e128c471469d8dca13f42f885670d3a1a6c1c786331f851a6e251869a8d3b15e42b3897910de04bc668469b89ae1b1c37686bb07ce1c0225dc2e315de12ec25c838d0726352408585e68273049445482150272363442988890cee227c1af84fd0be221842bc84d718da070c1f3889915de12ec25c864b1c1e033c0b182128cef29a4243861118a20efa32bcfcb09ae1a44347869b0d421a640e18800824b0494134c46f1caa222a092c125115209a444f86a31b1a1f3c5cc839d08fa194a134cd8d0f9e11f45cc8653063a24c479f848304ca3ad4453412584d2195c0928d511c62206a237cd510fc5049613486570eee11bc274889f10c21f3c444835f024911be3dc846f1082212c23e85190ed9195e32b89350dda1aec59288668caf19d4348868f0d2e1a7423e85190d9109a61f2826902d20f0c008834f0cae22a448284e909f617c42b38f850c66205a32bc5c307a20d0c27d85f10b3a195c3a288388caf22246db889084d324e4134895308fa19d433b888b026e195a4a9c26907ca358c38e494d89ae14344cb8fcb0fdb04ec3f649398b861c5249ac47d0d19151e10a81b70a8d24c60f28d1309323f6c16d8c66925f015413f8d1e819b03341ce8ea28b870b8c7ed42698b8609a2486c2f718cd23fe135884291e32ed42508ed50d0523be66a847101120fa43d8830512a9236604881d507de364a253c3db133d128626a84a70942127c65947c38e721f0c6c1888c835301940d487da8d072ce424f84ab1a85170e6a8868287bf0f1c2e1405b8016016a0b7c3df02dd235e2708abe86230c447e348d587aa3f222adc5170ab5016e02d8aa491970e7c4e841d3873e074a464c4db1b8d230e7368cd690733e1440d46cb8d962ed2107c165041d1d161b084a28e431fcc7ac88388e3706f40df87448caf1c6c390865713a21c7a460c7b90f761f2c3e187c103860f1c1a4c4d506aa0d2245ace7b0be217bc1328c968357336c74081aa8a8f29a423f85468e3b313438e86529167339c5b248138e5a1eb46a887428e6b1cd440e835f10251cd658987349163395443d48af8c76030c5fb44678432119a44dc4df09a60a6c19b433193f60cc243fc3070f6121f618587b090df248c44489d51be21bb22f1cf9510e1026e266809b05ad14fe76d886f135d028e051810480f701ec29f416f838e178a094c4f502de05c4472812900d23f4a437c35b13fd0b0616083c28dbb22a428a86dc894702442518d9509f521b60488b3890cf13a427e85f10ace338c814865290cb14643b3485b9b1a194a3eacd6b117e0a4c545467d8cfa1f5431987be90af0b041bc485591da25ac6fc892c908f0c1c332484386c22902416c43514da012a409c9e913ca204c3c648298a363fa2409cd8310351c8e391839b0e3d20464168479105105ce1ed81728dbb1b745da45c389da053c21d85c31b051b7636e86528473070c11c480382c60b542ed480186163c223fec25905911fee6ea89d880c3055c0308ce081df03bc1cc839f0f011e5601d87a30f2a0d443c547f985262f6a3f6c5170a321fb237dc4350bfa012a314c6fb0c511f9660889c08fbf27344f3829313251f6e2f3840a82db08840b680208fb31f64767471d89421c722dfcb251c490f461e8839f0b7d1a0e341839f073220423ecc4cd1045023604682ea8f7b3ee43de8c1a8fa70b0462f46dd89ca13a436e46838cfe0e5c34147d1873624d23e3c2651e7d1ef60b180cf07111e3e13d82f2835706ac03545bf872e1c02151caf10b7e0a8a36ccb3509291b2e7c586ca87c30f840b6c16d0db11d5e49e897b043e23ea36acb3f117d0ad636a8a2885670acc15a82b1055a3032159cc0505660abc605471d89ae382a14fc29f1a562bc4034803c8e333dd4151470d8a2e1464497470399d2285236cc2e108090ee618583b88dab28641d18a088da728bc50e83a314151b3668282f28d9313a464746ad8d920ad435646c98d5a0ac45c346af803a0a32356cb850566) (ReplayFast.packedGroup 6 0x9c40be847d148906c600980430be200941ed848308a635240d8427189f2004c1058025008617c42e281c504560f9462f826504e22fbc5458b511aad09c63e982c516ed0716009822b075209c40e28bec84e330246a88f5e838b2ad400983e516a220145da8d51038906c600983e504562ecc0d8426980a636d2119c2e31c2d07162fd857f038a0e5442488591a1621a20e2c5fb0afe21ac0e2884a8423030458f41b1929a20946a881ab9cce3bf444041a98fc21fea009c0130273012c22183e504d20042096c3111e9d04ae654824480ff0a7c2cd401380fe004c02f8217191a30d4000809f02560ba416b40ab983e20a203fc05f042e004c04f900104662c64704403b8076353c13940438a0213f427482a48027017c0098057174606dc308860d1a39004e02f8c630026017c61a804300fe0444468841303c213a409c407f80be085c0d480130156010c033812d02da329403f81ab092608442178473003e03e40d8421198ae00040d8cacb0a5506ae0d483e51c6e06ac239801f05ce0a3417541ab885609c421941a9897e36fa03fc05f042e18bc1088f548087017c0558013025a0f946898043046606c471b89890352104c7ee84e907ce368a021c21702da30d427c8245194a010c24484951c6e1654008807f04e206ac239801b003e324c1468a83157906ae0d58e2a84e3315c2da82ea835712fc00082f5086501fe16d82ef072601fc1bc80f7018d04b602f8c35002602ac10b84f907ca0e3c0d5862f025a158c1228b19094a2342096c62f042e05b4138812d1eaa2644561438f87ca05f423e881106be3c72138c507047e088c24c412d828e344c6528043033e360409641ab9dc613ec2f885c504e206ac0d4412d986a0b6c096838d08be0172138cd5b1152354439041ab87ca20745ec8137071e3bf436e41a987ca204a096cc3505b60e4c317827101ba12f4096802082fb0f947718b330e6905b604e8f0e81db0b8c06d83908157017c0098c63015603b461a85750216192c1d440ab80be085c55f8ab70156017c6318ecf035208cc084821700262afc54181aa8157017c631846f002632947a180531d9e0f940a38217157e12f461a82450aea02ac0b6812d02c605f46cb881d155905f602f8ac3150605f406785010be215e47c28a170fed05f628085f10b8a36345538ab507ca051c02f8a83019e05f47b488950f862304604890f1d0a2b720bec59d0abe0f94008868f08fa05f22bacc631d9e179c711804288df017c6318ecf08de06a41198109174511be02f8217157e004c02f8217020a08464c881ab8c362b0a076c1111cee08ca009c05f07860efc1a7801301da14042f885c50ace3e140d58e551ab611c43f9401380ae18440098a6881db017c1e1834f1b1a13ec2f885c5077e336c10b81ab115208440768c1d150611fc132810b0932243417541ab878630d463183bf0296336c10b821103562a0c08585750fb510de00f8dc0882711bc42943e78b8a159c6ad89051c6622a21c7c4e909ae11f427d87c10f761f141f385f0854b23ec1ac88ec82eb32dc0464125980e104c5eb411386da3d94089405f80be110c1f28011024a00947b4812500be00940ba82a5086e1d241c789470aee28621c7c0df0b850a9602f82a510a505d60ba805f054a049401284370e262a7c0b186d719621b1a152c125086e110c1f280110d76009426b82a5071e0d0c2d188fb1afa08ec1f68b228b4719b4679438f87863da4778834f0c6e2372152c0251ed223120bac12500be214c012843710e2229c54f81631962218202fc1250b4e0a942f1838f004a135c55a8a210cee18142d1860900be13a444581bd1bf613f41f4821f0be21794499857906161b4202fc8f3117a05d40688d6b00bd18260928fb71bf61aea2d1c971118e1b5c48880d1121e35ac2d1460591f61d5c384893d142203442d145e39b1a13f42f8857910e2226443086a3194e214a1c7c5a7054a1b940928ab5068613f432985f10b3a181430d838f0bc61a6c6fc89228c0b0d0c27e85f90afa302444f86a316be241a152c1250b4e00945ee82e317d63b8c27e85f10bf215342bc857d0c0a0c3c5478b830c960e841a780cf0216179c15281630c12285c36380f11279182644f89070d45181609285a7004a0b8c5f58ee309fa17c42ce85790c0a009443088710f7a214a302c0250bc60e3c4d987bd1f790e3e304838e8bc725ec4b285e31c91169e2d38ef10c0a0494012869d1dc6037c27e8657024a009434e8ee309fa17c42bc80df156a13e41f280110d4a0bec23f86c911161b441ad830b0c560fa41e388f107321c4a368cd6b125a3e3437b46c991da240c35ec3c71c9d1a9677184fd0bde17c42b3812511e61a944fb86d112651a964b7890b11de18d232bc5f10af23b8c44c88710cae214c65388608b4f049401286050d3a3b8c09280250c0a1a740b485a68d3b146c2418a9f09321a660f681850a55169e09280250c0a037c27e83890bde169c2f8859d07ca004434c88ff139e0d6c18583bf0742320c4f4469987ca004455a84fd0be204944c5885513aa0f4434d8e148977117c24e43898be2167444c888911fe21ea06fcd1305c612ec62f82ef006a06440c584990712010406f85e68d1f1f0447f87c48c0b181432dc4e908de3632302c125004a181410d88d68c0b049401285c307a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea4699426d84e2109429184d904da353c3b044d987ea136413841298a460fe42d3812889b316fc219861b113e12a68038b9e8913278c1cd8a22886710cc242421399aa159466181bf043233940b18213019e405a226c921073624ea219c0390b7e01e40218ace81bb037418b864a885b13cc7a344258b7e01e4567441191c60e6c47d411d9a66047468e43f589ba0fd420885bf15da14740f0441195de20921fac5bf043209c21eec12f10590eae1c98d2d0ca90e3e16e82ee859f131c6d6838f04ee100c62d827d187e147428d8e5b00020b3c6578a54871f131c1c7833b04ba291a1c7c07916420dee65d84c714a63e446c4407989be086402b8b1f202e01e461b846717be2ba403386cc8287050c1b4c4570755050e64582770432050c58f8079202d0cae4c285650b5e330c3078803142d087e10f8b1f011215a466a42d789b212a213acddd0665083600b8459084907ce2a8832a83cf085c090894f03e5070e26d8c6c82a71ae404888e0825b0dec1d440e98aee1f32053c14715be011e39580471146283c3e64063837e070c39740478f56228c41a4011801e007c61f8011008e0b3c28e851b001e007400f8c57085a1902023c47302a606bc24c4011801e30fc52a8011086a003c61f801f03ce293402380630259011e0078c3f003e004421a81e7149a147426384bf0a3609d428980a714ba011c52b8a4f18ae331445f820d085e10440db80e902ca202a13ac00f187e294a0f3c47319e2054a031c435098e12fc0a6842f0cc2294a008c011001e30fc031899b14ce1144469800f187e007c0ab8a4d0a36079c4d88779136e3af443b41e7829e1df2096c8ad0eb6053c48a40638a3a04b44d280170dc20e3c031412d897e115c2038a6701860a82008c51b09f20044025801700c6246427c8011002e04b406886e2825b14744d3406380c6131c521812d1555076e2928e690ca507161e9844d09e23b446c28069035e0a746e441998b3a159c642839f11b105e623d8178823f04cc08f81db03d505be43d8471123104b622c88b904ba0cea043c8151cae220a028c36900a203ec27a8086825318e480140fb80260092043c05109c204a428e830f1a6a32e454d802501f604a465c80511a6a00941878a9b099e0f747d48086825304a426683c51a2606647d482d704ca2c7c1a78051025a11f46a5412d869e2cec60e83f51d9a22a2094c129153601441f28d13008605bc0968275038a10cc2298001187e295452981e714b909d668981291536010c27080fb933e09d466482f301f614aa219c5271d3a0ba476b41c594ce030c586416f89c2007c758815102de0b9c62b8489086505be0008963194605ba094c05109c20f9426484d11d5a344c0218c1f02a205cc796812882e734a468b41299d5a344c60f84c909c2258c094816f828e05ba028c04307b63b3c2418beb153e0b842ba8051081207142298172838b138454d81c480a30f6c28d8fe300a115d65f582e107b6120c767851b0aea310c028c21900a240920b9c4c302e51a2e3818a068cef0d6460c466d9ed2196e22586a886830d0467e4657845a3264175415b8926056a1a4c49d093210d41a445eb827617aa0e5c1cb053918ae09d81bf07ed106621d83c70831164659885908c4f08ac00082d514ae1f5466242af855e2df2237c7ad08de1e32306c00b0d5d0ca61948d768c130a3c5fc45a98ade12ca197cc4b03a90956197825505951096140809b18b5050e0d98021028610920a0c3d902810a2e266828b183d0e961df817b00b2003c14482eb074a31221bec39f06f9106e3058a96807b124c01e43a592620e94249822304910a6e28d8c32844f11646808ab30b520a6a01ec1b5083600f41138c668c0b116c14c4279861e2bcc67d82791b1e226a2f2cfab1932316a2f1c70f114a02444f245c3885a0bba1dcc3a3077116e61858c308b6f179c24a45b58b7218b22d3c2651a3d168e4f5839b14551656048878a8aef2064048868a8aeb13d454f84090c4d158e2538783072e1e62253c3951a6d12967e88ddb1b6d121e09b8e0c88df1e5c3d9846f0f69098662a84ad202902b6290852304c21cf43c187910f4202b43b0437387ca20741cd8373026a121a1b9c723026e0dca056c1bf0159121e09d8736890b28bc1cd89ee84ff0b747ed405384fe014c68f446f8872104a221c89d0736221a1d2c3a5077d10ae1a983e688270c1c1a98e74815b0c1c056416d842e05b21f3c30709d634221d7c89d1b16221a1c7c0d1122d0e265538d491c1e192c0858d8685eb1f9451d40ad89d60bd2043c0ad010d036e6a4864b154e121424380db075d0bd626b8b0e805b248c01689ec85b70e741ca83590ddd00f616e803c854b09843d2427190620e6c40d4269913e0e6c44441c58a36129a0d8cd89152a30fa0cbcd8905e5028e3fe82ea80a30144051417d80ca019c248413990463a04035404d809a065a021c0130086017c012851b07ca04e402b82191a6609a42db413983da30da03fc4350d520112021c13907ca13e4009802502fa010c105801100fe08ac32d8147153a0f0c1a784fb0be20e247c288051caa2efa0bec16900870f940be80110026009411584f90416051c03f804306c620743ab8bbe80ff0f8417182ef17d6362422f807e8087004c27c820b038a010a0bec05f1de6004c27c820b0362) (q (ReplayFast.packedGroup 6 0x17ec2b6855107aa3d141328f91050a0b8c15189dd1dc608ac3ab817900f200f45ea84fc82f30cac4d6898082ab050c44f843508ae112c10581550282055c5d6815d004a2b6c097888b11ee139427e85f10ace3d140e7415d944e23e20aac4590896115c13283fb07fe0b645d68ab113ba01e449e8651065a02440f48fc112a1050e0db8c8908960554308815d0286227a0aec51b062612620a1c44b08ae28ec47c84ed0f46053c0de821d03ba15cc2b3815d02861c1a0aec2150c6632344ee415583fa322421a815d02aa139444f8611043a0da43588651193a3ba20aecc89113e055422c843509ca08541678c8d13ba054c0488b431199055664481550e0a116429e415588b226a421a889f11ee0d340a9c02d0e8a27720a5c2431f4e2eb2068c0d1127904e622881c51c3504562289026821f067c2d6801681ef0c3c5608d1f1e7e03dc325410d95e63ae456040f389e627ca073c12f0795038e2788f48817b159c6bd40af84d60ada036c3d51a01016614086fa807b1b7c42186fc8047024416b400587860efc689803d09be001422b83711aee02bc24e827719ea0bfc282829d092234bc0d38d4504a232bc0f1810f0c16341412b40058a6a0efc01e84df02aa0014577852b098e0b3c19d80e71fb5001601e83bf02aa386c0368fdb04be05e417b8059001e0b9c0f281390ffe00c475f83c305120cec1e282d502f610d40118cb70bba0d3c1d0821b074a06d449880bd08fe001451d865f0295020e0a98850800b3a7c27d85f10bee159c2ce85d90a8205740868443188a105420b8115000a26841be8994800b0a4c33d8291000901b601e81551c3605e429387ff07860efc2ee834f0742344c26f83b518a6064402a818b1b12072424c843508fe0bfc248817d052a0ecc0d7818504ca0a1417483fb0756033c071808309a6138c0c684fb0be21534086844303ee03cc4e7899500da19320fbc8a910f601b4448418d9f9a252c4f7832d1155061619d84cf09820c64105842682f305543ff82f31e222cda086c10d0dc505561df8d13007a05e40aa82ef05e6270c17b83ff03ca12740878c67043505560bc819302a905e61df803d09be2bbc295837b1385055665d84250939052e48b89bd101a21e43bd83cd02f1043e0c680c5859e334a03dc4eb141500f621983d50296137c55f851b007a06444618d0f089900f621983d50296137c6d5851b018a06e4120818300f6056401e8154818b137c55f83d503920614249840a80f70efc1c78dab07aa052c035810f02220bcc1428f911e22146c26f80af03ee3e4c33684f700f60312219c43308ea0f5419d849d04ba2cda23ac4df157e0f5421988d5093a115c0cf844d8c7a0cea221ca3b128e229c50488cb13d10436389810d1d3e13ec37b8b410bdd10ce24e8457033e137c55f83ff05e6064c392410d821a2db2195c0d10655109e11586d516e1060e0c18b66884b0ffc208c72505e510267ef87ad106e04cc45243b1808e2b521d7c047178d0dce4528347873e128a15dca3f14922c6c52f42af852a1262152c2af170103c606880f084a30f4c62d825118fd09c62798c74821b1bd414986e08207086402b810319c903262728427082d00ae288845d187e002c015810d019109a66558b7a849b35cc5dd41c584ee0712110c2b918fd07f62258c8883c30aec64c41ab990207f20d2c7a3145620bc49d811f1139059651d809702532f545f74119834a0462076cebb075102a615480a9068e15142c0824c81bb22e420140db84e60eba057c4571aee002417f861d19f102b636980430d15022e670847480a729f453d852a805b00b4045404182ca32c2016c12902ee16fc01681e105c62b3c1ea85db0e32376422b8f92805b078401680db02520b8c5f58053076201043de857b0b16360c152402d805a1042020ca29073627a2016c1e1008200b471d408b82522bdc1528269023e014e49e839b1245010602080390909010609481770b7e010400b876f0ffd01060948485159e3544134402d8b7e02b40cf843502520a940208af701162b3c1cd81350059010605685bf033e2f74094817701b60f8417180dd17d6117c02980411b1e08842048d490bce0e2407680af098631dc100408b825224f40458ace833f116400b40ad886a114422e845706e606ac056819e835704a4212827103560f1c5a644258a462b3c1348eb70c2627a413589ba879f39c46c1417f82c605fa0c0c1330a4617c42af818081b707842df8217025205dc06d83cf15de051c1b9820315a90dce094817706e620741cd808681b7036c00985bf03c2147410b8cd3159d0f3e2df81e10a3a196206dc0db079e110a1fac5591b05036e2df81e10a3a196406d8489079f16fc0f0851d1ff1067e1e7878481b716fc10b81e10a3a171c094844d0276318c61a80db086a402c1c485a281b707842df8c3518c6036c2df821703c214742e38aef025205dc22685a302ca109424b819f07e910960948177089a168c0b288e507eb051c5694271923a0e6c49b426d807235420d5c7d11235040e08181631bd904a61fa848504da0fd413884250b7e015c2198219035604a40978d3303da2bbc29185128253148c31c81291df906ae29184d90356353c25344d98b7e086428e84d90a4618e413941298a0230a4094426d87ea09b424245138356353c2b144d9825e) (ReplayFast.packedGroup 6 0x7fc44f425785c62c120cec5930339094661f8a54824b049443d41f183e2227a08dc11b1fcd00ae104802a849304cc09b86db1a4a00fc40a4231916638d201ac28d006a06720fbc1370461052e2cc8c990d5901de6b78a68805700ac448802b0e86144422e8457005601dc4dc8c7b10f6214c4528293029e0f7c0a587ce8057144422b802b0f5a144422b802b00ee31ec128890080570a5c26182491fea07dc288845d00ee00ac21a84c118f6095c5d78279026e09746c185cb0b9a15442b78de711a623b46db825e84bb09743f142798eb2136c22e877d037a0f1c3cb87a50ab60e243ce4257852e130c1248ff503ee144422b845d005610d44dc8c7b04ae09e4181846e84f331ec14b8511086a00ac03b845d1fea130c12481f704ae097448288ed0826097e18188e284bb04dc0de814f1ab9095e3be89bf026e356c2e6856f1bce234a124c51104ba117422b8257136a26e4124425780ee0f1c132802b0a2210d47bb89b90a22117412e877d0493326461e4243842e3c2a03bc51108ae01da0fbc303005901de4dc87b3137231ec4818ff5137228a403b8249026e00ac6f3856d0aa2090c7fa8297098626e412b8a6313d23c145798713056a07dc50c8daf128d095e4dc8a08849326e451942439fea01dc0158511086a26e463d82650486117422b8257028e0924419882110161c9c09b835717890926288845704ca01dc0158435137231ec12480770486144422b814718f626e421a802b1fea099412b845d026633344da8bc506ae2802124c75304921e9a12bc8f7143e20ac124c1bd02761be2121c297097e37f2120ca09120627a438989bb060e0e7c1a98dd080ef26e4453402b80ee26e41208249110a090c288843508ba115c39f8877114209ac01586a1073e31642d085311a2a2ebc3e54249937201dc120802b048f1c4c04889e8848701dc04489b90486091c4e44243937201dc446809100561bca120c2970112090a03bc2970112130c19b8077048226e463d82490f1901de03b809104820944015867284a326e463d8249829e2eb47d38d81049101de120851111223fd444f8743060e117422b887b114a33bc2968e72805731ec10b8f0b005601da057c0af0b41091e14b824389860cda120c297011212fc2618c7b10a60cdc47180911ff21aea114c84d01221aca107c45f0906199a102c295048d00ee1c5820500761e6c27c8999069e09f42278f9108b20b241eb848a835304bc3ff403b840a06a423c803a840b14fc102834f0a76132457a827b06223cb4646852f0f1e0b9c229808d0c0636f2102c34f040a012c120822918f20cc41078c4f04ca0ce2120c36306b231e44d042318266207a114c34f050a0ce2102c38b040908861ad8a06840b0d3c102822906c60d6416d8221134108a6102802d069e012c11486f109ce0d6c44f89a315f202246a181bf127908a6016834f0096147465c8ac515e6022413282210662227c4d98c151b66083c7e78279025e138c197422195ea00b2107ce891369081629f8ef3005907fe66a893c82eb114c0ba40e78066022407381d483fb22a40258d5a83ef28641858a0883e706f40ff8ce283d313c422a41e7807213f20f2c4e918d217cc71983dd09f9078e1e38d7b026e10ec67541df887604d41fa41dd879e08da0edc20514a9074e04881c9826e07547bb81f30ad906be17180ed154d069e2e281371a71018e1ea872880832c241b7802d035e115c09c81a706ee1df42f2804108ae316c26082a10186115c31d40418efa04e41a7826503922b8c6dd83c51d36074c26280410e7e1cdc21580630e610106262813900821d4c3a5871b08550106262834f09de06f40ed8dff0f0e156c3c084670eba010438f41db8f5e0f9c3c441d39d361ccc3b487470ee20c1c30a851503a50726132834f025e07220e9c5511e2507263ac878d0e862b8430a41399d1e088409c41a786de06bc3c686730ee6069c3a141c58482166a0d7c45717260d3c3ac8743037a08241b782a10f1a12fc2608403025e074c7fc8672834f02445318cf70b49067e3248ce28117107c045418d89ce19da0c5c47d0bd506162738d0280f7139403d417d9dce0b0a0bdc48d187505e628c8c0e82bb22bc1594155841e15920a4c4d503b5050e00289b4825311e431f4125938226bc3718e05132904460db81211b122da201ec05703cd00267d08139145205540a1889f007a082c36c80090252057401689dd022213ac27688e6822324f408886d91e8a06cc0ab8179045605240bd817d0f22110409241498a32136c1e284ad1b76316c607812f04ca15cc2388149188215b41a78f310f2105f60bd8791088214e20bdc519060e10ac3d882650aca3f542004179927a04443a78fe1088208ac603415d913e050c0aa803d04160dbc039414983be31040a487908223146426d88cd0eea26844d484ed188215cc2b3815d181d002649e81290286227c0aa803d0416136c0048111119a1dd44d089a9135613b462083cd0ae6159c7c3815d88e20c1c0978ae713b904460a18155113e00f40888129054a030c78882b2822308c40888229092d04a60a18756807b06cc0ab8bad007a057428882a10982316c0bc822b0eae04a20bcc2b90bc904a60948a28807b00941ea8a6d025e24f42388565198600f420287570bad00f60128a6d025e17f449e84710ade))) (q (q (ReplayFast.packedGroup 6 0xbb6702809111ea1e7c70e8a1e855f147c28a82af115109be021826e844f0d8411342db951214320a4c1230be200e426a850d02923f2c3f6870c8293135428681491f950b3e464851f03c50ade0a383ae8543145c30b429d89d2139477682f90d6a233c14cc361068d0a5e26a8583024500d6737803485231a1434f8ec90cd50a36146859a84df00b4365425b8d8611ec33c418f837e063c769847b0cdd063e01d826d0d0219fc69e868680bb147426f9010808310fc224880a8013010422b80090651010622b8209054213046dd84bf056e06d44618b94801301e412d80c509823e84137805d080206cc1e98d23080e002416182851612225c020405d84b60ff426383d509be133c260805d1aee34a4062849d031e0bb202ec25b098e137c295825b07aa133402e838d04b60f4c1ea80c51c2635da12dc0c508063f5c16785c682cb13ac43f4009800a2c24004408b818a06cc0b2808b08e6126a0b2c2c30416009406284df0456025c0b2844f07a60b0c105829716e1059611580971606059427b825b175a28ec115809702ca2fbc572840f17e1017606282911c36017467c4291818a3f5a020c00500820a7414c82db0522177c33242418482229a16dc0410ed50a660028299113d031606282db07fe064e0c982f285f721440a7874085b7115c16d83cb08b200140788999172d0b6e22c8d89059e137c2f48457000a11640788fcf13322dba078c3cb06f102f609185f10ace153405e825f113e218407886a285af1edc1b18a608587085406241219b12048215cc88b10f50ade22b849c856704ec1038c7d15ae00b404942af80720522153c5170be909061238240812704ec04941c388f2070a152c375049d0a76002874d00821d3a14cc0410e710a5e45c8f1106750a4600289dd00821dfa137c8b91e22100209cc139157909b63448347102d097e2388fbe84a7048c2f884d50a1a145c05e41e783ce2222113c36313b9079e1cb80bc824700e4280834f03ce139427384e309f200ec3218a091ed2164480c8122830b1f9c11381850fe9089e13583e5028e34941038e3d1c762f043f587f103c2163a0c2c0390fd61f9c1b0826b06360f94273818509f61fcc2f883e10b3a08cc1dd86148293052424f84ab1979048e1ed812282f30abc1df413981822cfa079c335158102be1b7802a812711f4716408f83aa148c2b5853104b9016602c8a1d015e269c1b589d504a6285400289d5113202f44798a11005a27dc1a88db1011e024c0798307017a23cc2778059143a02bc4d38253142a116c44c81bd09b615942b685510c2a09942fe8a7f143609bc24040f3817a23cc2778059143a02bc4d380f304a6285422d8899037a38cc097833d14da100c1328a7f078a37fa079c059143a02bc14840bd80b2287405789a701e602f450a40f380b228740578605134d02f612980f313a9016644c80bd104e016409c8a1504da017a09cc0590e0202bc4d38647053204e412f822713a904e605789a704fa1bea02cc0af134e04e450a829902f200e402c88f313aa0a5c6a04299817a157441341798272285427c8647000a083450889d506be14042f88139142a13e4323820d13aa02bc4d3845909aa27dc752830702f224ca09cc0bd104e39ac6a840bd817a04e403c902c827302f401c80af134e1c0402f8a150df6016413289d50a6e27da05ec0bd142a04e44ea80790e020d1c14bc35513ed097e04881d51d4a312a09cc0bd142a02bc4d38647050205041458df4817b3d8405789a704a6222c4ea88f31d4a079c2f8825f086102be14b879d015e287422485010be2159c09c8a15113204dc05e41398f3a02bc50e8449052e226409c82990e020d1c1e589d4853302bc7a941398f3a02bc50e8449052e14042f88567113204bc05ec471126502be05780bd06de275471e813904a6285205ec24f015f0a5c1538a190532285405e88f3174e081c4fb8293015e0dbc1888608815f0a4c3ce829713aa00b405740bd8f3a0a6450a8a19113202f42e8829c815f02bc6db429d99de27da14cca190f3a0a9c22b8e3b1ae623cc4fb85e50ff10a5e14b8a1d06b627da14bc79d069e0a5c4798299142a27dc1278a1919de174405e8898853327dc1ab800514210a5e5d38a1106ae27da129c8990f3a0c6c12982991fea00b2129c899026e0c6c1f28a1d052e353c222847d104e015c129816914220d7c14e425380ae269c129836114220a766e784b115210a663ce8299134e09ac14e88f31c7a286425289f6853b1e7422381371af63bec2b58a1b0a6204547e88a18853311744fb830702d20a6463a8377142223cc2788351143210ec59688c8852f2754380889901220f4450e805f00723a9434184fd0a3e06642f8429186ee269a146cd8917350a262ca8740802b00540ea427995921334202425f811231e212ec43b1c31047623f82fa82070224081409f836e29a455f811c80db01b401d4027804e010c01c825d1aa2027c779889f112221ec02888a71d6a0a4c132834b15822262013c0430072009c6a886a284bb00b423e861b1e4600b423e889f11222e64690402781d6017c01c847d1aa2097c09a825d0942099401c825d113e009c4278bb50a321cc2013c2790e76145c013873884f32bcc1a78bb50a2a317c454425f81d6017c01c8d5108fa1c7412ec39d113d0896112887483ff) (ReplayFast.packedGroup 6 0x13746cb833f13f9010607880030136043429480bf018602e40298b2b15322a3459740038136043402084df017e02e46508003096a12f414a82010261010608c809b008201ac163849c80d701ac08c80a70136137c26e84e101e22b0c0a182bf057a2b7c58b83211bae221a0a1c06b158617540448119021a026c05c8a8502d22baa078c43501e101ae086806b0253026c061815480d70d3c086809b017e29cc1e1806a8233026c020852902521a5408c41299172026a08ccaad014e137c26e8046814f046409480890262048c2f88567021a026c06184e10786050c0538b1b12f1050e0208afe8263026c08680b90186010429484dd1b36344c1024129821a026c27081290032030c05f8a790786089a094c129021a050c53c84e10786186a094c09b058e03c208cc10d0136046409480c30261055605f8a78825305bc04d8529011204146c4810d0136030c0448119008204a40aa8afe82df043404d80c3021a046427081311b32277444f80910e11055627083211b2e2772098c14309c2186c53c412989c204c46cb89dd0252029c53a4143817e026a094c09b008204a2098c09b00822c54094c2c509390466086809b01860ef2086c04115f503ee158801881ef010424c40f18082127206dc41d08bd036617e8542816b08a446d40a786aa175204dca51008301040f681b109be026a020cd130082137c0f6809b828e102452440418136010426f82c702d207b40a380b5014e137c02081ed028e0b1c15f80b9017e102454240a789be13840538b0700261e6a05ac203160e01ac56a409b813606840f681b8813707b40dc84df096a12f40d181ed028e026c0fc83190e2208040b480b5057501ae26f84dd09c2036c3ca8aeb026e1e6c502404181b201ac26f84b9096a137407d80f7008207b40a3804701e22b640868f43085e0462020c0d90081049609b87648233137451d8d7315a103de06c80f701f7036403584dd1eb601040f68bbd0bda165c214840d147501060f6804081b3046401c80fb1616049406c80c314c904967ad85b6823301ac0b4811904ca0b3416480c3156d046627084df0086279427084df00861e6c1a184ff0be2167408c802d0356281a08cc4e1005a137c4ee861513f104362948203044a091207dc203161501ae03580f1204e09642e082ea80d701ac0258aca80d701ac07bc4df09ba07b40238147036a05c46438ad280d72b1c7ad84b9096a01ac08c8cf881e3019c2db40d98076012c59540a789be13740a383b08137137410584df028e102456a404189be13740534019813626ec02082a500820064103809b13763c5c0204019808203642d88957135e0364020801910f6136c0048115136a26fc23c80f10dc63ff42d540f18082036408a89bf008200244da88d310f606f411a88bf1232087c407815502dd03664dd809b8082026c43d84db01e226fc06c801908f203ec28540f18efa21ec48c81bf01e226d41e38019068233f413285650ade26840b284b3132a0c2c07b805881f714c412e877c81e3002402040d9808203c407d8059072e0e641ca89950dc626bc1b380571f5a036207dc87b0082147407d85c704322464371839f132a0c3c1b38af31a7609944da83410ef903ee28e8041135e0e7457686e281e303ec407887b03ae03c207dc8d30efa148c020887b03c6026a078c041001226d43be8d830b9a15bc21d817703d6051c45684f301e2242464882b281e3360c2e6856f1da606ec02081dd03be08740a6842c813700244da40419382010404d80f10286135400c80fb024617c40ce850c81e321ec4e080f1057226d2078c005013704a44da8125013603c403c813081e304a44da8017138201040258129136a0494016809b00663b9c73f808900760a2c6e280f11a75026e0208129136a049401689c10626048c2f885f30ace0ca404d81e50066022417c81d4813700b4291804b09aa3b9c142810d01360a9c5588fd512790436773828501362ac40978471021a244a194c125005a04a44da889f02620e5414281ef10e50c4e0208129136a04944e0804b11a613a427e85f10ace005c01681311d2200ca092c9c10082049409484d500320ca409185f106261432194c9c1008226d40258019002e234c274865309fa17c42b3832908f622a4764877c86531efc33e8e3319c6332c4034313937e11ec40740f1825e03c2092c129136a031403c817d024904a602089c109aa006407d81230be604a4284819d88f226fa094c9c1004e203c4e0804101f6048c2f785f1009626842738129057222a2094c02d0bb217140948c1d079204c41328c97127a0e7435f4041808226d44e0819d00850ae674b877c83cb3e3c404419d938206744ab80390d9e26820cec9c1008226d409185f10ace080c5d7816f916205ba04ec21900ae2f8c0f68d33033a041404e8606808301040f2887b1382048c2f885670efa07ac48c41e5901e270402081230be2159c1ea80c5080604bc0b740419382234c020823510f607942c388bf046d010615c804110c60b0c3df404193820f541898ab1025e0ae4469888b00820b0c4ab4041886a1df435480408627005c002812485730ae44e088d309d210d43be84fd0be2159c764887a8573270415c88d310f60f54201812f000a26646a042b991a60f54558812f0e5210d415c42f982661df2011c39f0045)) (q (ReplayFast.packedGroup 6 0x14608d804300723e1401385d90b8a22a460e838504ca0bac16a900d0e61010607b8a9d00a2009c02181230be600e408d87cf07ca1354300812500b20a9c49e8635008104962e2812504ca2bcc560834f01122e7c3fb4125983a3b0a013c125004e1fdc092811b004e04a2092c127024a046c094c5670f9e33f43964127953a046c0928519008600e47c28a6f07c205a41f2823303cd049602181690072046c0928f8510c104960c28a9d0fd1046e2f881230085043626a8b990a19017e10d805f08f211f40a1883c80bf086c02f81230be2046c086813b0146135402c82a10d19043610d805f024617c42e28039021a30740a188a8821b086c02f81230be217641f284d504ca049445480a300b20a84348810d0ce9049662f831d0291046e02f81230be2159c2e2803909aa356c1f983f9095e09940e788a918be016415086a2820f3d7c418853f120e1a32080c9c50d4501f628d807d020e040207ac0f50a9d044e2da846482070d5c31640f58a4603d42a48589047501d61e2807481fb2af4165801881bb00c401640d980b2147406840cd8246017204fc47119aa04bc08140038006027a064c0030bd102ce00181ca815b000c09340ab80063de2051c00315dd02860018f80812f000c758408d8006314a039c0030a5500c61b58ef300620db43c78129196e3da406e4053915606fc4a5403180623e6c778827b10be044c0a080ad17ca0db418184c9060a3bcc3c782eb05aa01cc0aa808d0086014a046c00304560ea402c86ff012e28dc6188c0107de17245e4407384f60bac3c78f9b06da0c0c18882e7099232340c88dbc80a7014c314868b11ea2e34474404f80064042018c00304f60db476c8c7901320c0c05084c3099a134407e8ecf01561e3c027816b0061013e07e878f18f202841b6831104f60c0c04c83651db2013c0398cb704aa0364169407381fa31e404c80a1009e11fc13d82eb05ba0b543c7836d0606133476784c309a20c1404483651db201cc54f808d014602fc059843503f62e240d682250846053408d83c113e6033409c81ff175203246c88bb08193016466a81d1095e03240928a36819306340648a08819b033437f88931d2e18a209cc0590aca15bc2d785fb06fe048c36940fd81fa04a613d8ed906da1e3c0ba852e81fb0db413d8303062231e41b280fd05d6023417380bf016601a40338f57175e08ba07ec00304f60db41b2885f1f6a0c0c26884cd0992130c0a881731e59037613d808c81170a1400c8c61045a04e202ec0fd09f200640028171044e00b400b805d0096022c06e88a91aa62ed423d812881bb012c11385010be2159c016813f01ba012c1418bb502a61adc349826c82a711ec346413f8096054c38440dd8c6e0372094c4f901161f3a06ec5f109aa04a406e88888253237c355813f0fad03762f885670aa9017600c80fd000a05c411384f907aa017416180c518b6196c105822b02520a8c5f787d517f5017607e805d0896037456d84f902e2005c0978019000a089c21a829d09f617dc2ab85f10ace05e416b819d0342229c429814f02bd06867198e050d7505e644f8e3302a61ac206ec01901fa00140b8822700ba112c27c8017086a0a7427d85f10b3a159c132817900b229045d5881b01ba06764448e3311c505e607e805d07aa13e40b880050032089c1718d4905de215c2498d8916dd0376099888880bb03f432d800301fa17f41ea851b09f205c400b8019000a089c151805d093a03740e2405d9dc629b409785fd04ca017427f80590be216745208be082e303f40b884f9002e00cc0188be682e303f427c808b018a018a07ec043007b00f44bf80191202088453885fb0afe03f20b7c0531201050e0018abe81fb342c4a140d1800630da05ac0030c5d01fe0018c32807b01fc54e80b501a201fc187831b002600f40b7814309aa00641a180fd0c9e13fc04485f1066e1c3c41b8645027e28d413f81ae81fb004c3ee88e9116e06fc5d08750816b034403f830f02de0d3c5628257007501fe00982d1028602d40b780fd09f201fc02540fd802613a427d85f10ace178c70340b5802605bc0a186b311b602d431840d18026050c068816f1bc205bc00980d1007a050c16885e300b2004c1df83a11fb60b542d9864f11b5034654e801302de00f41a189010d1603f4314805909fe17c42fc85670a6615f45038381052218b4068416f800605b410b803d028e14ac61f8409149501be4808409111500f601e801300de050c00c816f02e20d8c3d68c230bf215f4503862d1ef601620b8c06f002628920b7c0131bc101be0378cdb036e059e0bc861080df08540a1801302aa012c48081bd09d2350c044806f0bc505560018f328287004c452413180060a6a094c019025210f422087b6825310d4536812f003228ec01c84490ea6350439f4119967e0062014c1db005230fa086cf97201903de54e802681e3401c10940b988fa3462054c26b0031029e062817c813720b47e78d611d7d01be613895480d71ffc13e841080a7075c02f897f03ae017c029894318ca1eb2029c1d7004a014c21a902703ae017c519405383ae017c0b389428083287c013882a800703dc04d810d023202e406180bf0006010415f82c514ee014c0948a93162a2c9c03780a880a7043404d80c3017e02e4001811900820afc53b83bd014e) (ReplayFast.packedGroup 6 0x37409185f10ace1354129850d08ce016a02fc025024617c426a805f17a6143202fc03b00aa009409185f10ace17cc26a802d006602240ff82a700a2016202dc4ab0a2a20f47698d5280ab001401d405180760136018830f15720a140cb808a8077013402580070e1e01444f2803b06e501460268a9d00a2001c512803106020062028c0071b85013602a804d0082016c19980510245015e41b81eb1149015602d81230be215e42b38041000e0154003804880a317c400384d500ae014416d4049946a20dc024894280b7013400381690079015604f88a4809b013401d80070096250c25488a4809b001c02084d5009a00b402d8025024617c402a82da80b701340168007016a016c09182530be21f2402b8567081211c202dc0071512012c137806f0f910136003804d006200f2026c123000e010402680558f92015402bc94108f61fba02ac1230be2159c00381eb106d01362f880071512010426a850d009a014600387ef03022172026c007146a20dc024c11f1149010e01c80128083010c3a180490082017409185f10ace1d9c238812f013501063a18463008219cc702878c809301243a18463006201340288039105a04bc53040518a0217c42b381a908e101363a180410cba38143ae404980820d8c00c806d00820d7c3c64043800e1eb2020c0070f5a00143d2401380d60172003c0490032014402181230be217642b385c50072004c0bb804d00aa148c1338639025e04f400383c9183a0994178804100ae2b04079808905aa07440e0811680af01040038043024617c42ec80550a460f240098051007218e409785c5183a09941788049003238fc09e82670ace05dc3608c45028901060038043024617c402a80510072171460e82650092006471f8e97009a159c66a808915821e32003c05100aa010c01c85230c72048c2f88e970a42001c2bc85670026015c0868043024617c42b3805100b6335404480390b8a001c02a8523009a18d402084f51471016e0268013008600e409185f10b8a159c2bc8051000e0154291863900ae0b7c024801907ca13e431289251252016c4a2811d0d79016e187851d09ea025c757804080af027c04a405580aa001c5e94055800e010c09185f100aa3b8423c894880ab010c09185f100a2070c02181230be2159c0288471026e001c3da404d800e012400c80510086048c2f885670bde016453f804d08e2015402b805f07d2385202bc04d00a2010c09185f10ace11c409b879680ab014402181230be2159c0268471026e15e4009809f00b2001c2f7839900aa017c02181230be201442bc85670026027c37b405580b20e641e4866e809b014402a81370026010c01c81230be2001c0268a7f00b61d8c23c805680b701641cc865c80af0a5c0214055808600e409185f1000e17146ad8948809b086402b810500ae1714044843105e6099460e8094800f014400380430072048c2f8812f1c02099400981930285001e046804907ca13e403e80a3000e083c24e400789f2004c024807d011a028c1f2816b00b6013417182e1185e3abc02a82e9000d028e0098a9d0086049428d8d1301462a7c5f583db030e05ac1708df32049028e00980430092006402881230be200e41f284f908be195c0ae828d04ca3c4405181a71c02052c02c83a9018218845a282b5039a2d3c185879680fb023428d80510086048c2f8859d0072004c03e809d015a01cc06f819105e60f0c132834f034e2eaa056c0490032010c09185fb0afe17c42ce80130146016447f8f3c8147146c17181290fb22fac034800b0d3209e203ec04900260f9427c869d0975016e7f9849c8093028c03e803100a2010c09185f100720124700826518be05a405e40498146146c0098101019205a402180130202012405180ef00aa01f4056805b00b103be24c86230bcd02b60188051026e02b43c640a3814601f401880510086048c2f885670b8a00e46ad84711e3210c2051c07d0062014402181230be217142f980390026135409b84c5021a11e460e850904ca03bc07b80a2821b1e240cc866e80b704a402d40ad8a2e010c091807d015a0142080c07d0062014402181230be200e41798265034e3804432878d015b17c41f28199020101f60098b1f0026014402181230be2015c10c8089086204bc03e80d0812b04dc3b1405b80b601a2028c11b00a2049c08680430072004c1f284f90c3e04e4171812917d601a402a892f1a3e117c017828709f209cc1bc8b9080d3146c04a86550c962a9c1c481af070e31dc2608069015a080209cc043024e014402c889f024617c4299802680a3043428d801307ca13e434e807300a2064424e816908bd0146009810d024e010c06f80510a46048c17782d500b23cec2f885331d662242094c16b1dfd049e009809d021904964c6801282370434046c51b011a004a086c10d0086048c2f885c503fa04bc2ec88a908f2004c1e48039183a099417880a300a104360218039024617c42e288a9183a099400980f785e606441a44051824617c418e810c804f1a8c43084651121004e0138013024617c42b383e500a21fdc20484710f9d01d61c6805880bf139c43e4041861e32e45608cc91ede09946c7807507e1009e02f802700a2180402887f70082046c02884d5004e2f4c28680430072159c2e287cf19aa20f440d83231839)))) (q (q (q (ReplayFast.packedGroup 6 0x26a010c079008201b401c83d51b5a2614195856501fa330c202816302d6285c067806f020203cc01040b581c20402052c46b022e2d52041c10d1f1101fe07e8bea8017002c02b404d826e0582021c04301220132037c0f701f20402035c0db18b9002e0258091007900060b48a9d00023fd403580050192043400583c280d702d4036400b9fea000c0028147008e2ea41a780011fea2a7400180a5000a032406d82030106002c0548056801711f411883f900d63e9403740018112085c23483bf000232940398a530bc21262000c21701fe042c66d8c6705fe0bdc03f8c9500021254005823f05d60b041284121821a01a208fc0090f5904760098336802f047400b810f0ea104763a9810d11f9046e02d83a300b9016607e805880330aa400c4117855a0062087c441003104362238018820f0aac00c410585260062081c357003101661c8805882030e4c02c40fd85c6016207cc2e500b103de18a805881e70c5c02c40f18a3a0162077c4ed18dd03a6002833281cf002410640db81ce2a7406d40e780ae0e7c01e40db80b60e7401e409b80de01f40df806f007626646014035913e24f440e846c803f052c00c4003836e322c0b3800301ae06dc161801f01b6026a00fc07b000608540db82c3006a007c0ca84990336127206dc07b00060de206bc8b90241026e24c849d01b603f203dc215191a000c30881b7195a36245294003800605540124003842a000c06b8067036e36f424c82ff1ff606dc16180c9093a10d42a3803101ce028c1e484d70a2a01ec04d8053096d035e0db849901ce118445d82c301ce08540db849908c2088c06b843701f201ca073c4531911037e018803881bb11e40df80f100b604bc23683f7019b0e5413281ef00b1001e00389da8193001c51b4053800e014a061c00705f502f600382b68107001c04140b5800e0a22056c0070349029600380e88147001c51d4047800e011a050c00705e9027e00387de8137001c4e94097800e3f9204ac0071f9902360038476810f001c475407d800e24aa037c007111d01b6003867080d7001c4434069800e1eda031c007107d0186003898680bf001c4a5405d800e282a02dc007145d015e00389ee80ab001c3fa404d800e2482025c0071155010e00386c48083001c3b2403d800e1c5a01dc0070de900e6003878a804f34d402c4025800e28f200bc4390031004e1878058800f004c003809d002d001e01c8027004a001c45280a500dd00e627c80131f26005a013c013002e13e47c981230be2159c020800700ae001c4a14013802e009c1ea8f91004e004c0628027000a009c00982c3008200642248017004e018c0128ba50be21674113802d07aa17f413280431d3e326c4b24027804e005c0aa8012804f009c003803b007200f438789e5061a0d1a01ec03b024617c42b38039004e009400384f91466250c5038cd5011200c4664801908be0a3c1498bb88077001c0b740278076004c161803d004a001444f8017002603140d983d51b5a36ac09185f10a66009c0348058807b009400b80130076018402084f910a6229c0a78bad0586082a01dc0071149004e003801300762292009c013002e00ec01283d5000a2e942f8859d007a2b6c7be8ab104ca2fa2021c843064a01641828388807b004c01d8017004a00145d285f10a66227c55482e3004e0162009c03b004a01040038039087e004c450403b804a010400384f9007600f40218039087e011438589df02d20bb2021c03b0096051c0208043026613e4012845f178e00f400382d117a2030c5b0404b82d200f401d80071bc1010e01e803b004a010400388330d0a205421f834706aa207a01ec03b007a001c41b403d8076051c01880cd0be2159c27c802508be01140038017008204cc0f581d5011233240188019053e24fc5e68293124d00ee01d80410266004c09185f10ace00140f8847100d6006412f85f90afa0134496810300b100ee0028043002e0f540128f91174a17e42be803b050a0624083403b89f20d7424740258076009400380171ed200f201dc03b038e012c00b4051810e02446b1404b8d3a2a7c2418b9d093100ee00b8f69002e05ec28d84f501421a9c34e8016804b060c00bc03b002e012c028805500b2009409185f10a66159c025803b00660f2c044812f03fe0754013403785022aec01b841a8097012c012c02500760b0c02e801318c63e42025c0250076048c2f8856700aa00b402084f900b6012c0f58133055e043c16181230be200b4035806d0031012e02d803b004a0b0c09185f10ace0154016804b09f2135402f806b00320d74136851500da1434238812f1c36206c4c2818e80db135403e850c80bf13e4087405b804a00ec16181230be2015401684d51152354c37387ce804b016c01281230bf615fc11d887080b700ec02d805f008201b4062817d00aa017c046893d0d8e3814491408d804a048c2fd857f0be2159c04689851e79023601d804100b6017c03680c5004a048c2f8856708e204bc20183c51c3633542f782470dda059437b406d804a048c2f8856700d60064036807d03d61a342f88567130a206a03ec04b04b60a643f4847b123d01b601281230be2159c073405f8076005e1b484f9002e3b1402f87ff19fe09dc30583d91b4a008202fc0790075016e01284f900aa00ec020805f002e) (ReplayFast.packedGroup 6 0xfe001803b0f1a00fc61c8672807f000400187b500121eb423c84c500761e343a184db00821e943b985ab18fa07d201dc7430076024402087a50f2e00fc3b3403b8f2e19cc02087a5060e0d4400288650f5a00ec02087a507361d0c26d8c550a1209946348d47081211c43b340419fea000a01dc00308fa11e43968fad0f6900e60018009144a00e408687a48073000c0048a25113e00e401d826506de31f412783030f4a23ec5148305059d00ee001803913fe227c0048a2506de31f412787a511f628a40d38f15020a053c2e884188073000c0048a2513ba02a444f893d0f4a000c0048a2506823ecc5148115145900ae001800110e222441b78c7d049e1d0c42988a709de053c4308b5b04710046001800112ca00444718889037a1e3400489e5026e3c3406940118f1a000c0088ba713b9004600189cf0056040c0088207001238f471d84350072241c2dd85bd0ace163408189e5111204dc67e81cf123a04146a64039800600241d083a31112279424389ed01fa016403a8c25010900ae13880028023000c5d3802c8003000c1048003009600ec7fa802d00560d3c02780110002277418380388023013c020804b0022010c0288673130a1d9a028c04b00761e32020c0030022012c01d8ff5005a2f0c2b68551000a1e34001804300560d3c020404f8006012c01d8bc30022010c015834f0cca1dfc3af832d015200143c9404b80060024001804b17860044027811100a2013c5d440518006010c7fa803b03ee0924021803b00a1013e001803b178600440a38d7f01ae35e42f18b3c8097000c5e180430076043409b804b009e014c0a385d301ae2dca029c003008604dc5e1810d0096013c01d8bc10c1a3c0c5ae802f1b12170a027c2651752000c5e18147086e035c03b8118809732240a38bc6808f02a40e4400180020044021803b0689010630a8db9015219aa01ac1bf037a22f2014c0a9198d0046001821700823fe4014824302da092c0018209002230fc01a404180063fe422e8040808b001445240438006010c00488a48087000c7fa803b005a010c02280a900560d3c02384211f5e37f445480f10612341a023c003015200ac1a788910c2a168429887cf01521d0c0868d14808b00ec44440439786000a020c003097e3b9201ecf17000500d6001823d0b8e141c065803501e234341d6403b815e000a01bc3eb1b41006e0ac815700ca006c0584035821204aa019c451000500965e58117179d007e1278002802b02fc00f400788ba000a002c0090007000c00a80a7000d000e0028015000e3b9c078800301ce013a002c015000e00c40028aa1025a046c32b80a1176d00861168034802b005402e803d000e0084012803100b6017c0818112804b008402d80150006017c01e80610192135c019802508f235f2019c007006200dc07e8beb008a195c22f8bb8802b012c0108097000e032402f805300b6005401280dd0066018a00ac02100a6017c04b809d00b6001c01880c900c6011c23e80b908e20e542b580150a6200ec0644037800e00dc0ec805f000e00c402581bf0192018c09d8041004a0fdc0838ef68083028402580c900c604ec238856b01ca05fc54f403b814601145894037806e001c0188517011a01fc0504037807600dc06d80c90096024c0314037806e00ee06480070062048201bc00700620324025805f014201a47d9869d004900ce05c80cd0c55009e16a83b901f9000e0038a9d0005008654e8006802b05ec00a40038042000c0038aa1019211f45f28027004a2fac09882d501fa036c02e811b0b71009e003807b00062a8402380c9006200cc013805a806701a40868e0c804f001c06d8395004d005600980fd01da03f401a4003800600540038285007632d40198037032e022c003403b802a0f2c0034033800e005401d8369006500ee00a8acd000d00d60098074802b032405180070636005421d80df0089005601a800700f6005201ac035000e01ec01880a301920f1c02383f30b9a15bc0a3845f01461b641268bcd018604147198086806b001c03d82030062117c02280bc801702a41304007806a017c0058057005a001c2a585190a1e154402e861506a2016a01ac0570096002c2a58007006a15ac2b7853100be146429280db072e03c413a80050192018c3158b650316009421a9027014500d600280c900be33f4034400b80ae012c005803504ca351a01ac00b04ca001c01d8041019202a40b48007005a00d2020c00506d217f4056403b812e0e6c132803b00a6396201dc12f008e0da4200400b80ae025c2a5804b01b6001c01d85090b3e002c0218a6300f9002e00380db0096002c62e403b8a96012c003803b001601aa01dc09701b6001c021893d0a12001463480c903aa04dc0204015819211f40314007800e032423e806300be001c0648479004a146c28f869d00e6028c04a804b00ba015c0df83070b522612003c015004a11ec003807900c5001e02b800500b60014025805d0a460d4402b8307000e00f4048803f00bd00860018062802b015c01080051f26012c1d3899907aa005403e803b06560cb407e826515520cea00ac04b0a460c1c003800b002a00fc02a81330081001e0038039864e33040ff402187aa36ac03c8005018a0e9c0c18c5b0bca100c4cc837901460994097804b0042043c609809f020a)) (q (ReplayFast.packedGroup 5 0x40c00c8b8e802700a41da804f06060ce40098019025a0edc037810307462e3a014ca9d006200e200ec0110dd500567b18e3280030054000401b8422000200cc0bf0001005e02e8000801f0154000400d81820002001c0b300f9000601e800f00b6195c00c8001001e016c00180788003003c02d803d0002003c00d80bb00e602dc013800d000a002459e803f01a2051c00b8b68801b0a3c131801d00ce02c2000c03d001e016c006801914aa00140688147009e0b645b4806504c6005c0008b70802f056c00b4019801e009c02d80051b1200aa006c00f004e003200bc04f00310036002803b005a00f4038800d0012005c014805f80221bb2014c00f069e017c0de807f1b6200a4035407f9412043c0238a0680bf227c4538891114a053c276810514c614b420c4017802e017a006c071007a02240068009007f2eb403f803f10a6024435d407f829e0902006c157001a367a038c05b001d01ae47a8e4713f1017e01f800910a62404038804680770164007401996e209a4035400f8076003c02f801f01f6045c03f8f11187e19a45f9400f803e017c01d807f1e2230fc5fa800f0032182203fc08700fe07845ba408796ee03ec5b9407f822e2dda03ec08500fe01f4037408596fe045c5be4003886a000a03fcb8b022e2e3a03ec3a3007101ee02880628007029400140799c76000a03bc1e9000501d608a8002800300040fa40738002189a037c0011ad501b60008a8080d7000454540699e02000a032c0011779018e63a800280c331ac001405f8a22000a02ec2070005016e1bb800280b30dd40014057880e000a02ac5030005014e279800280a313c4001404f800208aa026c00110e1012e0718002806f0fb401b404380221ba2020c0110cc500fe00886aa805f004434b402b85e600bc5b14025800600240028027006200ac63e80248057000c087810d049e28ca012c02500560014013811d0026026405a830301fa09940448009007e00040048089006a07442b385850ad6155c020804d150101060018001049e08dc2a9403f800200d40e88f770ace25fc54085ce80430354010403b9cc2000a013c36f0005009601380028013219400180090ce600ec3c68025004f004c782402580060024339803b0f1a3c14261800300761e344f9800300761e341b7879700821e941d1812d072a009c396874302062ff41038759037a02e408f40098006009c01d878d0f2e01043d2836f007e022408e8337025a0e8c26184c909a200241278c750812051c0558024807f00043b980410f4a1d0c1ce80f4804f01043d2803f00761e343cb861900060dbc0188fb502060f8c0b580270809) (ReplayFast.packedGroup 4 0x1c3a009c01100061c3c0018a250002000c4f2801306a2281a009c0010006279400b800b001a136c06c8901033e06f4044809d000213b44f283090a2e00b451a83cd099634242b08382802300040758011001602440048003000a005c48084ed029e01b40f9400d802e0024001800b000a10244808e330aca15c403680ee8007000c0058013002a0034000881b1fee248a00ac0010f1900360008009013a248c21d8fb313d9000e00b800b0006024400686bb001210ec006800b006a22f47d88eb7120a11f404e87e28007002c004800d002a04dc00181d50aca15b42a88019002e23b200cc3c7060e0594193834f00c2014c45e4015826e023a006c00b00120f1c21d8137002a0b3c0a78137087606f418f8d5c80170024022801710a6002c453804d0bfe2182005c05100c600cc0288069021a006400f834f00ea354c0068001005a22a423c800b0f810036000801f001a00b408680751152313c0548b1f005d006600080751152007c09a807b021a01640168e0c8027000402f400f800228241238db0800704340234001802e00c4013800300ae130c0288001066d000e01483b5009e004c001800f025a0eda007c04f023a008400c8084800700940098f11005201bc08183a3076a04b40158b29001e013c063808100ce000a015c02900de))) (q (q (ReplayFast.packedGroup 3 0x4200ec003003200340058003002e28cc4818009015206f40868fb1046228e404e883a800300040164019800227a200ac00113d9004e00089e480230004491400d801a1c3c00b8001001a010c0058091073e000c00889010c6615b42a88327060e281a008c34f003e28ca006c00d0002000c00b8240801b007c02c800100ea002c016800d003a3cdc23c808300810036000802d003e0d3c03a800b0152003400880130cde024401b802280270004054802d003e0d3c005851508f2008c4238c54802300040168c4f001619bc4c081bd002e1d52006c001015200b408681d3090e1c52001c00500260044006800301d2) (ReplayFast.packedGroup 2 0x641cd80d1107611f409d846d128d0006002801d00ea000400680490011003600e801f00360032000c00b002202a400e801f069e003400080d91482168429885a50ade002408681371cc9000600e801f00ea2f4c005801300b20002009c009021a024c243883c8023007400580750026002400a810d1f66)) (q (ReplayFast.packedGroup 1 0x1c0008005000601ec51940078002000c003801700b601dc48140078002001c025800100060034031800b097e0024007400d8002000c03d80188013) (ReplayFast.packedGroup 0 0x403d8003000a00040b48a28800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24750 : (runProg 6 (evenMask 217) (s24750,get4 s24750 0) p24750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h40 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h110 h120 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s24750 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5242,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1393,(R Z5802 u107 107),Z1393,Z1393⟩,⟨(R Z2607 u118 118),Z7773,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3873⟩,⟨⟨(R u65 Z428 65),(R Z5375 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1752,(R (R Z6174 u16 16) u80 80),Z1752,Z1752⟩,(R (R (R Z2848 u23 23) u39 39) u56 56),(R Z4928 u107 107)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5498 u63 63) u127 127),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u40 (R u8 Z2048 8) 40),(R Z6534 u28 28),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1102 u6 6) u24 24) u30 30),Z5643,(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,⟨Z2318,(R Z6854 u4 4),Z2318,Z2318⟩,Z3613,(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5280 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5839,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,Z2652,Z4322⟩,⟨⟨(R u76 Z481 76),(R Z5403 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1815 u107 107),Z6244,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2939 57),(R Z4947 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5549 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2151,Z6650,Z2151,Z2151⟩,(R u62 Z3182 62),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,(R (R Z7195 u16 16) u80 80),Z2401,Z2401⟩,Z3712,(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5313 u90 90) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1643,(R Z5964 u4 4),Z1643,Z1643⟩,Z2676,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R u76 Z588 76),Z5433,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1858,(R (R Z6328 u16 16) u80 80),Z1858,Z1858⟩,(R u121 Z2955 121),(R Z4969 u93 93)⟩,⟨⟨Z897,(R Z5573 u93 93),Z897,Z897⟩,⟨Z2196,(R Z6741 u4 4),Z2196,Z2196⟩,Z3425,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u57 Z1245 57),(R (R Z5707 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7523 u28 28),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3763,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1704 65),(R Z6016 u4 4),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2719,(R Z4909 u84 84)⟩,⟨⟨(R Z646 u93 93),Z5471,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u102 Z1903 102),Z6404,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u126 (R u121 Z2997 121) 126),Z5000⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),Z5613,(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨Z2256,(R Z6804 u4 4),Z2256,Z2256⟩,Z3531,(R (R Z5108 u84 84) u93 93)⟩,⟨⟨Z1368,Z5775,Z1368,Z1368⟩,⟨(R u121 Z2550 121),Z7669,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5251,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2612 u118 118),Z7791,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3877⟩,⟨⟨Z440,(R (R (R Z5381 u63 63) u90 90) u127 127),Z440,Z440⟩,⟨(R u102 Z1757 102),Z6188,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u120 Z2857 120),Z4933⟩,⟨⟨(R u71 Z745 71),(R Z5509 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2089 57),(R Z6560 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3118 u128 128),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1108,(R Z5663 u107 107),Z1108,Z1108⟩,⟨Z2336,(R Z6865 u4 4),Z2336,Z2336⟩,Z3618,(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5292,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1600 u93 93),(R (R Z5846 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2660,Z4452⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z5414 u63 63) u90 90) u127 127),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u40 Z1819 40),Z6284,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u57 Z2943 57),Z4954⟩,⟨⟨(R u65 Z854 65),(R (R Z5555 u93 93) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2160,Z6692,Z2160,Z2160⟩,(R u126 Z3206 126),(R Z5069 u84 84)⟩,⟨⟨(R u71 Z1169 71),Z5688,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R Z7401 u16 16) u28 28) u80 80),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3718,(R Z5179 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5319 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5974 u4 4),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2686,Z4666⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5444,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1865 u104 104),(R (R Z6340 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u121 Z2959 121),Z4979⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5583 u63 63) u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2209,(R Z6757 u4 4),Z2209,Z2209⟩,Z3443,(R Z5090 u84 84)⟩,⟨⟨(R u121 Z1277 121),(R Z5756 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),Z7536,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5344 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1720,(R Z6028 u4 4),Z1720,Z1720⟩,Z2741,(R Z4914 u84 84)⟩,⟨⟨(R Z651 u93 93),(R Z5475 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u102 Z1957 102),Z6440,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3022 57),Z5015⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5619 u107 107),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u76 Z2281 76),(R (R (R Z6829 u4 4) u24 24) u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3566,(R Z5117 u84 84)⟩,⟨⟨Z1373,(R (R Z5782 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2567,(R Z7727 u24 24),Z2567,Z2567⟩,Z3840,(R Z5225 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5269,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1470 u30 30),(R (R Z5822 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2623,Z7827,Z2623,Z2623⟩,(R Z4142 u84 84)⟩,⟨⟨Z459,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z459,Z459⟩,⟨Z1768,Z6212,Z1768,Z1768⟩,(R Z2877 u127 127),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z2117 121),Z6580,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3123 u128 128),Z5047⟩,⟨⟨Z1116,Z5667,Z1116,Z1116⟩,⟨(R Z2345 u110 110),(R Z6879 u4 4),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3644,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5297 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1604 u127 127),Z5855,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2664,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R Z545 u107 107),(R (R Z5422 u93 93) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u40 Z1829 40),(R (R Z6300 u16 16) u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u57 Z2947 57),Z4959⟩,⟨⟨Z873,(R Z5562 u93 93),Z873,Z873⟩,⟨Z2171,Z6704,Z2171,Z2171⟩,Z3323,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R u71 Z1175 71),Z5693,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z7450 u16 16) u28 28) u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3735,(R Z5185 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5325 u90 90),Z290,Z290⟩,⟨(R u65 Z1689 65),(R (R Z5986 u4 4) u24 24),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2697 120),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z609,Z5452,Z609,Z609⟩,⟨(R Z1869 u104 104),Z6350,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u121 Z2963 121),Z4985⟩,⟨⟨Z958,Z5591,Z958,Z958⟩,⟨Z2243,(R (R (R (R Z6783 u4 4) u16 16) u28 28) u80 80),Z2243,Z2243⟩,Z3456,(R Z5096 u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5761,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2525 57),Z7562,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3786,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u102 Z1739 102),(R (R Z6110 u16 16) u80 80),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R Z2766 u118 118),(R Z4919 u84 84)⟩,⟨⟨(R (R (R Z676 u6 6) u16 16) u30 30),Z5482,(R (R (R Z676 u6 6) u16 16) u30 30),(R (R (R Z676 u6 6) u16 16) u30 30)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6460,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u121 Z3046 121),(R Z5022 u107 107)⟩,⟨⟨(R Z1073 u93 93),(R (R Z5631 u63 63) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2285,(R (R Z6839 u4 4) u28 28),Z2285,Z2285⟩,Z3572,(R Z5123 u84 84)⟩,⟨⟨Z1377,(R Z5789 u107 107),Z1377,Z1377⟩,⟨Z2581,(R Z7740 u28 28),Z2581,Z2581⟩,Z3859,(R Z5230 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5275,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u126 Z1546 126),(R (R Z5831 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2637,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1792,Z6226,Z1792,Z1792⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2131 u107 107),Z6632,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 (R u57 Z3131 57) 62),(R Z5058 u84 84)⟩,⟨⟨(R Z1126 u118 118),(R Z5673 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u62 Z2358 62),(R (R Z6988 u6 6) u24 24),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3689,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5303,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5865 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2669,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u76 Z580 76),(R Z5426 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1846,(R (R (R Z6312 u16 16) u28 28) u80 80),Z1846,Z1846⟩,(R u121 Z2951 121),Z4964⟩,⟨⟨Z881,(R Z5568 u93 93),Z881,Z881⟩,⟨Z2186,(R Z6731 u4 4),Z2186,Z2186⟩,Z3339,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),Z5700,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7472 u16 16) u80 80),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3758,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5332 u90 90) u93 93),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u65 Z1698 65),(R Z6000 u4 4),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2704 120),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z626,Z5466,Z626,Z626⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),Z6374,(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,(R u62 (R u57 Z2971 57) 62),Z4992⟩,⟨⟨(R Z968 u84 84),(R Z5608 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2248,(R (R (R Z6791 u4 4) u16 16) u80 80),Z2248,Z2248⟩,Z3515,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨Z1355,Z5770,Z1355,Z1355⟩,⟨(R u121 Z2542 121),Z7614,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803,(R Z5213 u107 107)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5361 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1746,Z6154,Z1746,Z1746⟩,(R u62 Z2777 62),(R Z4923 u93 93)⟩,⟨⟨Z686,Z5492,Z686,Z686⟩,⟨(R u71 Z2019 71),Z6492,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071,Z5029⟩,⟨⟨(R (R (R Z1097 u6 6) u24 24) u30 30),Z5636,(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z1097 u6 6) u24 24) u30 30)⟩,⟨(R Z2289 u107 107),(R (R Z6846 u4 4) u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3591,(R Z5133 u84 84)⟩,⟨⟨Z1389,(R Z5796 u107 107),Z1389,Z1389⟩,⟨Z2586,(R Z7750 u28 28),Z2586,Z2586⟩,Z3863,Z5237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5243,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z1426 76),(R Z5803 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2608 u118 118),Z7778,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3874⟩,⟨⟨(R u65 Z430 65),(R Z5376 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1753,(R (R Z6176 u16 16) u80 80),Z1753,Z1753⟩,(R u120 Z2852 120),Z4929⟩,⟨⟨(R Z703 u110 110),(R (R Z5502 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R u40 (R (R Z2051 u38 38) u39 39) 40) u56 56),(R Z6536 u28 28),(R (R u40 (R (R Z2051 u38 38) u39 39) 40) u56 56),(R (R u40 (R (R Z2051 u38 38) u39 39) 40) u56 56)⟩,Z3106,Z5036⟩,⟨⟨Z1103,(R (R Z5646 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2320,(R Z6856 u4 4),Z2320,Z2320⟩,Z3614,(R Z5150 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5284 u63 63) u107 107) u127 127),Z35,Z35⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),Z5841,(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,Z2656,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z484,(R Z5406 u90 90),Z484,Z484⟩,⟨(R Z1816 u107 107),(R Z6256 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2940 57),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2154,Z6652,Z2154,Z2154⟩,(R u62 Z3191 62),(R Z5066 u84 84)⟩,⟨⟨(R u71 Z1163 71),Z5680,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2402,Z7223,Z2402,Z2402⟩,Z3713,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5314 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1654 u128 128),(R Z5968 u4 4),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2680,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨(R u76 Z592 76),(R Z5434 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1859,(R (R Z6334 u16 16) u80 80),Z1859,Z1859⟩,(R u121 Z2956 121),(R Z4975 u93 93)⟩,⟨⟨Z909,(R (R (R Z5576 u63 63) u93 93) u127 127),Z909,Z909⟩,⟨Z2198,(R Z6745 u4 4),Z2198,Z2198⟩,Z3427,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z5753 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z7524 u28 28),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3775,(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5340 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1706,(R Z6020 u4 4),Z1706,Z1706⟩,Z2725,(R Z4911 u84 84)⟩,⟨⟨Z647,(R (R Z5472 u63 63) u127 127),Z647,Z647⟩,⟨(R u102 Z1905 102),Z6416,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3018,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z1023,Z5615,Z1023,Z1023⟩,⟨Z2259,(R (R Z6808 u4 4) u28 28),Z2259,Z2259⟩,Z3534,(R (R Z5111 u84 84) u93 93)⟩,⟨⟨Z1369,Z5777,Z1369,Z1369⟩,⟨(R u121 Z2551 121),(R (R Z7688 u24 24) u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3833,(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5253,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2613,Z7799,Z2613,Z2613⟩,Z3878⟩,⟨⟨Z446,(R (R Z5383 u90 90) u107 107),Z446,Z446⟩,⟨Z1758,Z6200,Z1758,Z1758⟩,(R u120 Z2858 120),Z4935⟩,⟨⟨(R u71 Z746 71),(R Z5513 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2095 57),(R Z6562 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3119 u128 128),Z5042⟩,⟨⟨Z1110,Z5664,Z1110,Z1110⟩,⟨Z2339,(R Z6866 u4 4),Z2339,Z2339⟩,Z3619,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5293,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5848,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2661,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1821,Z6288,Z1821,Z1821⟩,(R u57 Z2944 57),Z4956⟩,⟨⟨(R u65 Z856 65),(R (R Z5557 u93 93) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2161,Z6694,Z2161,Z2161⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z5071 u84 84)⟩,⟨⟨(R u71 Z1171 71),Z5689,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2449 u107 107),(R (R Z7407 u16 16) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3719,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5320 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5976 u4 4),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u120 Z2693 120),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5445 u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1866 u104 104),(R (R Z6342 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z2960 121),Z4981⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2210,(R (R (R Z6779 u4 4) u16 16) u80 80),Z2210,Z2210⟩,Z3447,(R Z5092 u84 84)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5757 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2515 57),Z7549,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5345 u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1726,(R (R (R Z6044 u6 6) u16 16) u80 80),Z1726,Z1726⟩,Z2743,(R Z4915 u84 84)⟩,⟨⟨Z652,(R Z5479 u107 107),Z652,Z652⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6446,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u57 Z3032 57),Z5017⟩,⟨⟨Z1056,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1056,Z1056⟩,⟨Z2282,(R (R Z6831 u4 4) u24 24),Z2282,Z2282⟩,Z3568,(R (R Z5118 u84 84) u107 107)⟩,⟨⟨Z1374,Z5784,Z1374,Z1374⟩,⟨Z2572,(R Z7734 u28 28),Z2572,Z2572⟩,Z3841,(R (R Z5226 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5270,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1472 u30 30),Z5824,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2632,Z7828,Z2632,Z2632⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z460,(R Z5390 u90 90),Z460,Z460⟩,⟨Z1773,Z6218,Z1773,Z1773⟩,(R u120 Z2911 120),(R Z4939 u90 90)⟩,⟨⟨(R Z754 u80 80),(R Z5524 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u121 Z2119 121),Z6592,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3124,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1119,Z5670,Z1119,Z1119⟩,⟨(R Z2346 u110 110),(R Z6881 u4 4),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3651,(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5298,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5856 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2665,(R Z4554 u107 107)⟩,⟨⟨(R u76 Z574 76),(R Z5423 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u40 Z1830 40),(R (R Z6304 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u57 Z2948 57),Z4960⟩,⟨⟨Z875,(R (R (R Z5565 u63 63) u93 93) u127 127),Z875,Z875⟩,⟨Z2177,Z6708,Z2177,Z2177⟩,Z3331,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u120 Z1212 120),Z5696,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7457 u16 16) u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3737,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u65 Z1692 65),(R (R Z5988 u4 4) u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 Z2698 120),(R (R Z4718 u63 63) u127 127)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5453 u63 63) u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1870 u104 104),Z6354,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u121 Z2964 121),Z4986⟩,⟨⟨(R Z964 u84 84),Z5592,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2244,(R (R (R Z6785 u4 4) u16 16) u80 80),Z2244,Z2244⟩,Z3458,(R Z5097 u84 84)⟩,⟨⟨(R Z1312 u28 28),Z5766,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2535 121),(R (R Z7578 u24 24) u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789,Z5209⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5355 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1740,Z6114,Z1740,Z1740⟩,(R Z2767 u118 118),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z677 u6 6) u30 30),(R (R Z5487 u63 63) u127 127),(R (R Z677 u6 6) u30 30),(R (R Z677 u6 6) u30 30)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6468,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u121 Z3048 121),(R Z5024 u107 107)⟩,⟨⟨(R Z1074 u93 93),Z5632,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u76 Z2286 76),(R (R Z6840 u4 4) u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3574,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨Z1384,(R Z5791 u107 107),Z1384,Z1384⟩,⟨Z2582,(R Z7741 u28 28),Z2582,Z2582⟩,Z3860,(R Z5231 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5276 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5834 u63 63) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2643,Z4206⟩,⟨⟨Z473,(R Z5397 u90 90),Z473,Z473⟩,⟨Z1794,Z6228,Z1794,Z1794⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z4944 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5545 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2136,Z6638,Z2136,Z2136⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R Z1127 u118 118),(R Z5674 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u62 Z2360 62),(R (R Z6999 u6 6) u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3707,(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5306 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R Z5868 u63 63) u127 127),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,Z2670,(R Z4590 u107 107)⟩,⟨⟨(R u76 Z581 76),(R Z5427 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1847,(R (R Z6316 u16 16) u80 80),Z1847,Z1847⟩,(R u121 Z2952 121),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z882,(R Z5570 u93 93),Z882,Z882⟩,⟨(R Z2187 u110 110),(R (R (R Z6733 u4 4) u16 16) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3341,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z1235,(R (R Z5701 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7499,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3759,(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5333 u90 90) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1700 65),(R Z6004 u4 4),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2706,(R Z4906 u84 84)⟩,⟨⟨Z629,Z5467,Z629,Z629⟩,⟨(R u102 Z1899 102),Z6386,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4993 u107 107)⟩,⟨⟨Z974,Z5610,Z974,Z974⟩,⟨Z2250,(R (R Z6795 u4 4) u24 24),Z2250,Z2250⟩,Z3519,(R (R Z5103 u84 84) u93 93)⟩,⟨⟨Z1358,Z5772,Z1358,Z1358⟩,⟨(R u121 Z2544 121),Z7616,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806,Z5215⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u102 Z1749 102),Z6162,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u62 Z2781 62),Z4924⟩,⟨⟨Z695,(R (R Z5493 u63 63) u127 127),Z695,Z695⟩,⟨(R u71 Z2021 71),(R (R Z6494 u24 24) u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3092 u64 64),Z5030⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R Z5637 u63 63) u127 127),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2295,(R (R Z6847 u4 4) u28 28),Z2295,Z2295⟩,Z3593,(R Z5136 u84 84)⟩,⟨⟨Z1390,(R Z5798 u107 107),Z1390,Z1390⟩,⟨Z2589,(R Z7752 u28 28),Z2589,Z2589⟩,Z3864,(R Z5238 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5246 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1427,(R Z5805 u107 107),Z1427,Z1427⟩,⟨Z2610,Z7779,Z2610,Z2610⟩,Z3875⟩,⟨⟨(R u65 Z431 65),(R Z5377 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u102 Z1755 102),Z6178,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u120 Z2854 120),Z4931⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5505 u63 63) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z2083,(R Z6548 u28 28),Z2083,Z2083⟩,Z3107,Z5037⟩,⟨⟨Z1104,(R (R Z5649 u63 63) u127 127),Z1104,Z1104⟩,⟨Z2332,(R Z6859 u4 4),Z2332,Z2332⟩,Z3615,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5285,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1584,(R (R Z5842 u63 63) u127 127),Z1584,Z1584⟩,Z2657,(R Z4408 u93 93)⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1817 u107 107),Z6260,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2941 57),(R Z4952 u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z5552 u93 93) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2157,Z6672,Z2157,Z2157⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5067 u84 84)⟩,⟨⟨(R u71 Z1165 71),Z5685,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2429,(R (R Z7343 u24 24) u28 28),Z2429,Z2429⟩,Z3715,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5317 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5970 u4 4) u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2681,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5438,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1860,(R (R Z6336 u16 16) u80 80),Z1860,Z1860⟩,(R u121 Z2957 121),(R Z4977 u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5577 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2204,(R Z6746 u4 4),Z2204,Z2204⟩,Z3430,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R u57 Z1250 57),(R Z5754 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2507,(R Z7527 u28 28),Z2507,Z2507⟩,Z3776,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5342 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1712,(R Z6022 u4 4),Z1712,Z1712⟩,Z2735,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R Z649 u93 93),(R Z5473 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1914,Z6422,Z1914,Z1914⟩,(R u57 Z3020 57),Z5013⟩,⟨⟨Z1032,(R (R Z5616 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2279,(R Z6811 u4 4),Z2279,Z2279⟩,Z3563,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨Z1370,(R (R Z5778 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2560,(R (R Z7693 u24 24) u28 28),Z2560,Z2560⟩,Z3835,(R Z5222 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5256,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1461,Z5817,Z1461,Z1461⟩,⟨Z2619,Z7801,Z2619,Z2619⟩,Z3879⟩,⟨⟨Z447,(R (R Z5385 u90 90) u107 107),Z447,Z447⟩,⟨Z1762,Z6206,Z1762,Z1762⟩,Z2863,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z5514 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z2097 57),(R Z6564 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3120 u128 128),Z5043⟩,⟨⟨Z1113,Z5665,Z1113,Z1113⟩,⟨(R Z2342 u110 110),(R Z6867 u4 4),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3620,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5849 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2662,(R Z4478 u107 107)⟩,⟨⟨(R u76 Z522 76),(R Z5419 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u40 Z1823 40),(R (R Z6294 u16 16) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u57 Z2945 57),(R Z4957 u107 107)⟩,⟨⟨Z859,(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),Z859,Z859⟩,⟨Z2162,Z6695,Z2162,Z2162⟩,Z3317,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1172 71),Z5691,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R (R Z7413 u16 16) u28 28) u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3722,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5321 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z1663 1),(R Z5980 u4 4),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2694,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5447,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1867 u104 104),(R (R Z6344 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u121 Z2961 121),(R Z4982 u107 107)⟩,⟨⟨Z917,Z5588,Z917,Z917⟩,⟨Z2213,(R (R (R Z6780 u4 4) u16 16) u80 80),Z2213,Z2213⟩,Z3452,(R (R Z5093 u84 84) u107 107)⟩,⟨⟨Z1296,(R Z5759 u107 107),Z1296,Z1296⟩,⟨(R u57 Z2518 57),Z7550,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783,(R Z5206 u90 90)⟩⟩,⟨⟨⟨Z387,(R Z5346 u90 90),Z387,Z387⟩,⟨(R Z1734 u38 38),(R Z6068 u6 6),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2744,(R Z4916 u84 84)⟩,⟨⟨Z659,(R (R (R Z5480 u63 63) u107 107) u127 127),Z659,Z659⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6448,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u57 Z3033 57),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R Z1070 u93 93),Z5626,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u76 Z2283 76),(R (R Z6832 u4 4) u24 24),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3569,(R Z5121 u84 84)⟩,⟨⟨Z1375,(R (R Z5785 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2573,(R Z7738 u28 28),Z2573,Z2573⟩,Z3854,(R Z5227 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5271,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u126 Z1541 126),(R (R Z5827 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2634,(R Z4162 u84 84)⟩,⟨⟨(R Z462 u12 12),(R Z5391 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1787 u3 3) u39 39),Z6222,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z4940 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5527 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2126 121),Z6614,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R Z1124 u118 118),(R (R Z5671 u63 63) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u62 Z2351 62),(R (R (R (R Z6936 u6 6) u16 16) u28 28) u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3656,(R (R Z5163 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1606,(R (R Z5859 u63 63) u127 127),Z1606,Z1606⟩,Z2666,Z4562⟩,⟨⟨(R u76 Z575 76),(R Z5424 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u40 Z1835 40),(R (R (R Z6308 u16 16) u24 24) u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u121 Z2949 121),Z4961⟩,⟨⟨Z877,(R Z5566 u93 93),Z877,Z877⟩,⟨(R Z2183 u110 110),Z6712,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3333,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R u120 Z1217 120),(R (R Z5697 u63 63) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2454,(R (R Z7458 u16 16) u80 80),Z2454,Z2454⟩,Z3739,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5327 u90 90) u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u65 Z1694 65),(R (R Z5992 u4 4) u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2700,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5464 u107 107),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1871,(R Z6362 u28 28),Z1871,Z1871⟩,(R u62 (R u57 Z2966 57) 62),Z4987⟩,⟨⟨(R Z966 u84 84),Z5596,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2245,(R (R (R Z6786 u4 4) u16 16) u80 80),Z2245,Z2245⟩,Z3488,(R Z5098 u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R (R Z5767 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2538 121),(R Z7588 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3792,Z5210⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5356 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u102 Z1743 102),Z6138,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R Z2769 u118 118),(R Z4921 u90 90)⟩,⟨⟨(R (R (R Z678 u6 6) u16 16) u30 30),Z5488,(R (R (R Z678 u6 6) u16 16) u30 30),(R (R (R Z678 u6 6) u16 16) u30 30)⟩,⟨(R u71 Z2016 71),Z6472,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3059 121),(R Z5027 u107 107)⟩,⟨⟨(R Z1075 u93 93),Z5633,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u76 Z2287 76),(R (R Z6841 u4 4) u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3579,(R Z5131 u84 84)⟩,⟨⟨Z1385,(R Z5794 u107 107),Z1385,Z1385⟩,⟨Z2584,(R Z7744 u28 28),Z2584,Z2584⟩,Z3861,(R Z5233 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5278 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1553,(R (R Z5837 u63 63) u127 127),Z1553,Z1553⟩,Z2645,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u76 Z477 76),(R Z5401 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1813 u107 107),Z6232,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z4945 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5546 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2141,Z6642,Z2141,Z2141⟩,(R u126 (R u121 Z3156 121) 126),(R Z5060 u84 84)⟩,⟨⟨(R Z1128 u118 118),(R Z5676 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u62 Z2364 62),(R (R Z7078 u16 16) u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3708,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5309 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1634,(R (R Z5871 u63 63) u127 127),Z1634,Z1634⟩,Z2674,(R Z4594 u107 107)⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1848,(R (R Z6322 u16 16) u80 80),Z1848,Z1848⟩,(R u121 Z2953 121),(R Z4966 u93 93)⟩,⟨⟨Z884,(R (R (R Z5571 u63 63) u93 93) u127 127),Z884,Z884⟩,⟨(R Z2188 u110 110),(R (R Z6738 u4 4) u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3412,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u57 Z1239 57),Z5703,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z7502 u28 28),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3760,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5334 u90 90) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1701 65),(R Z6008 u4 4),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 Z2709 120),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z632,Z5468,Z632,Z632⟩,⟨(R u102 Z1900 102),Z6390,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u126 (R u121 Z2992 121) 126),Z4995⟩,⟨⟨(R (R Z992 u24 24) u28 28),Z5611,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2253,(R (R Z6796 u4 4) u28 28),Z2253,Z2253⟩,Z3521,(R (R Z5105 u84 84) u93 93)⟩,⟨⟨(R Z1363 u28 28),(R (R Z5773 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),(R (R Z7633 u24 24) u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3820,Z5216⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z5373 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u102 Z1750 102),Z6164,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u62 Z2790 62),Z4925⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5494,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u71 Z2022 71),(R (R Z6496 u24 24) u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3093 u28 28) u64 64),Z5031⟩,⟨⟨(R (R (R Z1100 u6 6) u24 24) u30 30),Z5639,(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,⟨Z2310,(R Z6849 u4 4),Z2310,Z2310⟩,Z3609,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨Z1391,(R Z5800 u107 107),Z1391,Z1391⟩,⟨Z2596,(R Z7763 u28 28),Z2596,Z2596⟩,Z3866,Z5240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z1430 76),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2611 u118 118),Z7780,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3876⟩,⟨⟨Z436,(R Z5380 u90 90),Z436,Z436⟩,⟨(R u102 Z1756 102),Z6184,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u120 Z2855 120),Z4932⟩,⟨⟨(R u71 Z742 71),(R (R Z5508 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z2086 57),(R Z6554 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3117,Z5040⟩,⟨⟨Z1105,(R (R Z5652 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2334,(R Z6861 u4 4),Z2334,Z2334⟩,Z3616,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5291 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1585,Z5845,Z1585,Z1585⟩,Z2658,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1818,Z6268,Z1818,Z1818⟩,(R u57 Z2942 57),Z4953⟩,⟨⟨(R u65 Z853 65),(R (R Z5553 u93 93) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2159,Z6690,Z2159,Z2159⟩,(R u126 Z3199 126),(R Z5068 u84 84)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5686 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2431,(R Z7349 u24 24),Z2431,Z2431⟩,Z3716,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5318 u90 90) u107 107),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5972 u4 4) u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2682,(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5442 u63 63) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1864,(R (R Z6338 u16 16) u80 80),Z1864,Z1864⟩,(R u121 Z2958 121),(R (R (R Z4978 u63 63) u93 93) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2207,(R Z6756 u4 4),Z2207,Z2207⟩,Z3441,(R Z5089 u84 84)⟩,⟨⟨(R u121 Z1276 121),(R Z5755 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),(R Z7529 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5343 u90 90) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1715,(R Z6024 u4 4),Z1715,Z1715⟩,Z2740,(R Z4913 u84 84)⟩,⟨⟨(R Z650 u93 93),(R Z5474 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1923,Z6428,Z1923,Z1923⟩,(R u57 Z3021 57),Z5014⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5618 u107 107),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2280,(R (R Z6819 u4 4) u28 28),Z2280,Z2280⟩,Z3564,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127)⟩,⟨⟨Z1372,Z5781,Z1372,Z1372⟩,⟨Z2566,(R Z7715 u24 24),Z2566,Z2566⟩,Z3839,(R Z5223 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5257 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1469 u30 30),Z5821,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2620,Z7813,Z2620,Z2620⟩,Z3881⟩,⟨⟨Z450,(R (R Z5388 u90 90) u107 107),Z450,Z450⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,Z2864,(R Z4937 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5517 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 Z2115 121),Z6576,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3121,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1114,Z5666,Z1114,Z1114⟩,⟨(R Z2344 u110 110),(R Z6878 u4 4),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3632,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5296,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5852 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2663,Z4494⟩,⟨⟨(R u76 Z525 76),(R Z5421 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u40 Z1824 40),(R (R Z6296 u16 16) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u57 Z2946 57),Z4958⟩,⟨⟨Z864,(R Z5560 u93 93),Z864,Z864⟩,⟨Z2166,Z6702,Z2166,Z2166⟩,Z3321,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u71 Z1174 71),(R (R Z5692 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2451 u127 127),(R (R Z7416 u16 16) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3733,(R Z5183 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5322 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z1672 1),(R Z5984 u4 4),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2695,Z4702⟩,⟨⟨Z599,Z5449,Z599,Z599⟩,⟨Z1868,(R (R Z6348 u16 16) u80 80),Z1868,Z1868⟩,(R u121 Z2962 121),Z4984⟩,⟨⟨Z926,(R Z5589 u107 107),Z926,Z926⟩,⟨Z2242,(R (R (R (R Z6782 u4 4) u16 16) u24 24) u80 80),Z2242,Z2242⟩,Z3454,(R Z5095 u84 84)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2524 57),Z7561,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3784,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5347 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1735 u38 38),Z6108,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2761,(R Z4917 u84 84)⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z5481,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z6456 u28 28),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R u57 Z3034 57),(R Z5021 u107 107)⟩,⟨⟨Z1072,Z5627,Z1072,Z1072⟩,⟨(R u76 Z2284 76),(R (R Z6835 u4 4) u24 24),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3570,(R Z5122 u84 84)⟩,⟨⟨Z1376,(R (R Z5788 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2579,(R Z7739 u28 28),Z2579,Z2579⟩,Z3858,(R Z5229 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5273,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u126 Z1542 126),Z5828,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2635,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z467 76),(R Z5392 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6224,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4942 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5530 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2128 121),Z6622,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R Z1125 u118 118),(R Z5672 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u62 Z2354 62),(R (R (R Z6942 u6 6) u16 16) u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3663,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5302 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5862 u63 63) u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2668,Z4570⟩,⟨⟨(R u76 Z576 76),(R Z5425 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1842 u4 4),(R (R (R Z6310 u16 16) u28 28) u80 80),(R Z1842 u4 4),(R Z1842 u4 4)⟩,(R u121 Z2950 121),Z4962⟩,⟨⟨Z879,(R Z5567 u93 93),Z879,Z879⟩,⟨(R Z2185 u110 110),(R (R (R (R Z6716 u4 4) u6 6) u16 16) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3337,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u120 Z1223 120),Z5698,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u40 Z2459 40),(R (R Z7471 u16 16) u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3756,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5330 u90 90) u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u65 Z1695 65),(R Z5996 u4 4),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2703 120),(R Z4904 u84 84)⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5465,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1888,(R Z6363 u28 28),Z1888,Z1888⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z967 u84 84),(R (R Z5597 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2247,(R (R (R Z6789 u4 4) u16 16) u80 80),Z2247,Z2247⟩,Z3512,(R Z5100 u84 84)⟩,⟨⟨Z1341,Z5768,Z1341,Z1341⟩,⟨(R u121 Z2541 121),Z7603,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801,Z5212⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5358 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u102 Z1744 102),Z6142,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2770 u118 118),Z4922⟩,⟨⟨Z683,Z5489,Z683,Z683⟩,⟨(R u71 Z2018 71),Z6484,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3069 u107 107) u127 127),(R (R (R Z5028 u63 63) u107 107) u127 127)⟩,⟨⟨Z1076,Z5634,Z1076,Z1076⟩,⟨(R u76 Z2288 76),(R (R Z6844 u4 4) u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3589,(R Z5132 u84 84)⟩,⟨⟨Z1388,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1388,Z1388⟩,⟨Z2585,(R Z7746 u28 28),Z2585,Z2585⟩,Z3862,(R (R (R Z5234 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5279 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1554,Z5838,Z1554,Z1554⟩,Z2646,(R (R (R Z4312 u63 63) u90 90) u127 127)⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1814,(R (R Z6236 u16 16) u80 80),Z1814,Z1814⟩,(R u57 Z2938 57),(R Z4946 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5547 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2145,Z6648,Z2145,Z2145⟩,(R u62 Z3181 62),(R Z5063 u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z5678 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2367 62),(R (R Z7189 u16 16) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3710,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5312 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1637,(R Z5958 u4 4),Z1637,Z1637⟩,Z2675,(R Z4602 u107 107)⟩,⟨⟨(R u76 Z586 76),Z5431,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1854,(R (R Z6324 u16 16) u80 80),Z1854,Z1854⟩,(R u121 Z2954 121),(R Z4967 u93 93)⟩,⟨⟨Z887,(R Z5572 u93 93),Z887,Z887⟩,⟨Z2194,(R Z6740 u4 4),Z2194,Z2194⟩,Z3422,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5704 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z7522 u28 28),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3762,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5335 u90 90) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1703 65),(R Z6014 u4 4),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2716 u84 84),(R Z4908 u84 84)⟩,⟨⟨Z638,Z5469,Z638,Z638⟩,⟨(R u102 Z1902 102),Z6394,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u126 (R u121 Z2996 121) 126),Z4997⟩,⟨⟨(R (R Z994 u4 4) u28 28),Z5612,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2254,(R Z6802 u4 4),Z2254,Z2254⟩,Z3528,(R (R (R Z5106 u84 84) u93 93) u107 107)⟩,⟨⟨(R Z1364 u28 28),Z5774,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),Z7663,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823,Z5217⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5374 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u102 Z1751 102),Z6172,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2825,Z4927⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5495,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u71 Z2023 71),(R Z6518 u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3094 u28 28) u64 64),Z5034⟩,⟨⟨(R (R Z1101 u6 6) u30 30),(R (R Z5642 u63 63) u127 127),(R (R Z1101 u6 6) u30 30),(R (R Z1101 u6 6) u30 30)⟩,⟨Z2316,(R Z6852 u4 4),Z2316,Z2316⟩,Z3611,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨Z1392,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1392,Z1392⟩,⟨Z2602,(R Z7764 u28 28),Z2602,Z2602⟩,Z3868,Z5241⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24750 ok24750)
