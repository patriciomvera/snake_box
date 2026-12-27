import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3892641799) (lf 7969903248337021779988) (lf 57349)) (node (lf 12819095703) (lf 139646432919592) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 123152416636986) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210993) (lf 1130496975293464602) (lf 7584210993) (lf 7584210993))) (node (node (lf 13490004101) (lf 1008906381418037302) (lf 765703201487142950) (lf 13490004101)) (node (lf 126456052375686) (lf 900819992575393836) (lf 126456052375686) (lf 126456052375686)) (node (lf 14698586323) (lf 1035951073020133472) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 1130514568285077542) (lf 2007261) (lf 2007261))) (node (node (lf 792721505079361672) (lf 1117010364392734806) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833297) (lf 105560230330420) (lf 132503030833297) (lf 132503030833297)) (node (lf 190221619183642) (lf 9150666049822886068324) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162407) (lf 134704670638160) (lf 3162407) (lf 3162407))) (node (node (lf 14564139145) (lf 981870486714007580) (lf 14564139145) (lf 14564139145)) (node (lf 34638576148527) (lf 1035937877672640566) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603336999258325028) (lf 1103492968776024076) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 5903624713299868942348) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335429) (lf 126453166161960) (lf 765694405394120726) (lf 1335429)) (node (lf 15100813469) (lf 131954818023464) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 1144046255204073530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 1130493677161185312) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 117657073008698) (lf 972878685991010346) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 1008916279237279788) (lf 58827831894059) (lf 58827831894059)) (node (lf 117112149942421) (lf 1144046260170244208) (lf 117112149942421) (lf 117112149942421)) (node (lf 3285391) (lf 1130534359763107882) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 1144040758518464614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1008922871206674484) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 1130488177992351752) (lf 15101305037) (lf 15101305037)) (node (lf 3260721) (lf 7453160220494521352200) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897477251082) (lf 8486421093999130017820) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139650796011678) (lf 1144014369366818870) (lf 139650796011678) (lf 139650796011678)) (node (lf 135255904018658) (lf 1103475377126588436) (lf 135255904018658) (lf 135255904018658)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 720660607472500762) (lf 2483101701)) (node (lf 15235063971) (lf 1035947767908483112) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 8265105220901695832128) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 134700912476192) (lf 2007253) (lf 2007253))) (node (node (lf 253959) (lf 136348770959418) (lf 972881985465417790) (lf 253959)) (node (lf 97318390292645) (lf 9150611975841031946284) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134423) (lf 8855446078252865290324) (lf 14430134423) (lf 14430134423)) (node (lf 3293453) (lf 138001864130628) (lf 3293453) (lf 3293453))) (node (node (lf 10256777031044682629126) (lf 1116978477548240924) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322647) (lf 1117018059967332404) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114554583) (lf 1130511267736879112) (lf 17114554583) (lf 17114554583)) (node (lf 3227973) (lf 738665110377365512) (lf 3227973) (lf 3227973))) (node (node (lf 1946378253) (lf 1144008871808172072) (lf 1946378253) (lf 1946378253)) (node (lf 4765294659) (lf 112163608428602) (lf 4765294659) (lf 4765294659)) (node (lf 1621357445350457384) (lf 1103466581167652886) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3416479) (lf 7453250294686092181516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 123154362794036) (lf 747685504442744864) (lf 13221666949)) (node (lf 125355869642914) (lf 1144046255204073512) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 9372026958916594040896) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 137999715713060) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 131954818244720) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 119852807700532) (lf 4228243495) (lf 4228243495)) (node (lf 136903762043081) (lf 9150621006130030886998) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293463) (lf 1130522266477199422) (lf 3293463) (lf 3293463))) (node (node (lf 14563860629) (lf 1008892084880834588) (lf 14563860629) (lf 14563860629)) (node (lf 532539) (lf 1035927976698921014) (lf 532539) (lf 532539)) (node (lf 15101304993) (lf 1103469879031496716) (lf 15101304993) (lf 15101304993)) (node (lf 3260753) (lf 828759097586614280) (lf 3260753) (lf 3260753))) (node (node (lf 990878240020267148) (lf 864791188308672552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 1035944469373550650) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324303) (lf 1103489670912180246) (lf 69826438324303) (lf 69826438324303)) (node (lf 864776899690758172) (lf 6125012668180596998164) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 548869) (lf 13422878760) (lf 693636810684973078) (lf 548869)) (node (lf 53330676293661) (lf 1026926274868150312) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502109321) (lf 125351439925306) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175186096) (lf 1103486372645683226) (lf 16175186096) (lf 16175186096))) (node (node (lf 106507) (lf 1080963975456096310) (lf 101166210400294) (lf 106507)) (node (lf 2751782949) (lf 981879282807029804) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 125357748207716) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 1130534359494672422) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3422724115) (lf 1026943869671735392) (lf 3422724115) (lf 3422724115)) (node (lf 131953275011216) (lf 112163608428596) (lf 131953275011216) (lf 131953275011216)) (node (lf 14832853195) (lf 9372026979807314968678) (lf 14832853195) (lf 14832853195)) (node (lf 3309863) (lf 5682227753418909384712) (lf 3309863) (lf 3309863))) (node (node (lf 972878684649324680) (lf 1080949679992553500) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96111964126363120197550110) (lf 9150503894947532996662) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099004218327990436) (lf 1103500665357533196) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440993) (lf 6493920523659648335884) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335431) (lf 136348770959400) (lf 909828289865531414) (lf 1335431)) (node (lf 12953329809) (lf 1008922871206674472) (lf 12953329809) (lf 12953329809)) (node (lf 120410416455883) (lf 981894682815184960) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 1130496975696117792) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 123154631229498) (lf 7969903260431649685546) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 1117002670294368300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406084) (lf 9150611993433217990732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 1103489672657010736) (lf 3547567) (lf 3547567))) (node (node (lf 10182836931262867980292) (lf 1117024658043895920) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512780695877238806) (lf 1144030862041055284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 6125012661583527231496) (lf 3506485) (lf 3506485))) (node (node (lf 120407060603027) (lf 8486529180390187106332) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 109964048203834) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255904018598) (lf 134702523645972) (lf 135255904018598) (lf 135255904018598)) (node (lf 3473779) (lf 693631313797922828) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630618117) (lf 100064886702132) (lf 792718202181648410) (lf 4630618117)) (node (lf 12013887651) (lf 1035951066443415592) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849485) (lf 8412697187890150195264) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147479) (lf 1103473179177041956) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 109964048203787) (lf 118759604551750) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1116987273641803820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348821) (lf 9371972926716181774420) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 138002266783818) (lf 3244303) (lf 3244303))) (node (node (lf 10671546515) (lf 7822194192156302082076) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 131948912394292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114521759) (lf 134699301863432) (lf 17114521759) (lf 17114521759)) (node (lf 3211591) (lf 7010510420318724866056) (lf 3211591) (lf 3211591))) (node (node (lf 1946329101) (lf 112155286732840) (lf 1946329101) (lf 1946329101)) (node (lf 14161584323) (lf 123158724870202) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 1103472078725873686) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 909828289194442764) (lf 3441023) (lf 3441023)))) (node (node (node (lf 188423) (lf 126450682724363) (lf 87966299504672) (lf 188423)) (node (lf 125355869642884) (lf 109962705928236) (lf 125355869642884) (lf 125355869642884)) (node (lf 1958095) (lf 1008922878186094676) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 137999715794980) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 963886877550231636) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622121) (lf 7114014772) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930389) (lf 8855473103149164445786) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 138001863278660) (lf 3244315) (lf 3244315))) (node (node (lf 12416376969) (lf 1080949679992504348) (lf 12416376969) (lf 12416376969)) (node (lf 532533) (lf 7527136373262611120182) (lf 532533) (lf 532533)) (node (lf 7181475939) (lf 1103473177566429196) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 1071957875511640072) (lf 3391829) (lf 3391829))) (node (node (lf 2214846487) (lf 105557411708968) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1144030862041055290) (lf 125908377215173) (lf 125908377215173)) (node (lf 110621361578709332299202606) (lf 134700241387542) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 981870490002604060) (lf 7969687075554907602964) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 548875) (lf 117656804573224) (lf 6493974572352735019030) (lf 548875)) (node (lf 10625756967207516225552) (lf 1116998268757737512) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 118760746287240) (lf 126450951569466) (lf 118760746287240) (lf 118760746287240)) (node (lf 974947) (lf 137999044624410) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 105562444922938) (lf 1071957877524906022) (lf 1155211)) (node (lf 26940786647049) (lf 94565114003500) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 126457259835494) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718399) (lf 1130507971483648042) (lf 17114718399) (lf 17114718399))) (node (node (lf 10403094675) (lf 1117018060974129252) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 123158724870196) (lf 3557187619) (lf 3557187619)) (node (lf 14698569883) (lf 9372063014101892137072) (lf 14698569883) (lf 14698569883)) (node (lf 3195179) (lf 7010393326728413020168) (lf 3195179) (lf 3195179))) (node (node (lf 32437673631771) (lf 7822284264148849655836) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691372703) (lf 9371909859828724056118) (lf 106115691372703) (lf 106115691372703)) (node (lf 7986864231) (lf 1103466581033435156) (lf 7986864231) (lf 7986864231)) (node (lf 3506533) (lf 666609715362562060) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 94561892663303) (lf 855766397941694486) (lf 1597579)) (node (lf 8265006124671624773776) (lf 1117009263874179112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 927853687049044106) (lf 1117002671636545600) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 138001058627616) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 126452897726522) (lf 96762392526896) (lf 112711552966797)) (node (lf 11476942986) (lf 7896161321232462676012) (lf 11476942986) (lf 11476942986)) (node (lf 1761367) (lf 8412679184486756958292) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 1130514568956166192) (lf 3227913) (lf 3227913))) (node (node (lf 10537312389) (lf 85765396955164) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091735) (lf 1117012562409111604) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114603739) (lf 1130496974085505032) (lf 17114603739) (lf 17114603739)) (node (lf 3211583) (lf 6051252706886319079432) (lf 3211583) (lf 3211583))) (node (node (lf 981870491076804746) (lf 1080949679992946716) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691323553) (lf 981890277923356730) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040425) (lf 134700107087892) (lf 6913040425) (lf 6913040425)) (node (lf 3375481) (lf 7010483400919983849484) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 105562444922932) (lf 84667764621338) (lf 9463472261)) (node (lf 55528357437477) (lf 1080989262411497512) (lf 55528357437477) (lf 55528357437477)) (node (lf 120960038027404) (lf 9371927879724791709760) (lf 120960038027404) (lf 120960038027404)) (node (lf 8523800631) (lf 1103478676735262756) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695889) (lf 1008911876090232839) (lf 972881979022819390) (lf 1695889)) (node (lf 96768634421388) (lf 864791188308672564) (lf 96768634421388) (lf 96768634421388)) (node (lf 1549291054346977364) (lf 9150566962934502342742) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3178773) (lf 138003206307928) (lf 3178773) (lf 3178773))) (node (node (lf 14429708439) (lf 9371720694350722990108) (lf 14429708439) (lf 14429708439)) (node (lf 136902151184567) (lf 1144050653250650164) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144037465285836958) (lf 1103512759717183496) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3342663) (lf 7969741112153366380552) (lf 3342663) (lf 3342663))) (node (node (lf 121506572230797) (lf 123151745187880) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 131954818023482) (lf 1613893) (lf 1613893)) (node (lf 62129856929871) (lf 1103475377260806166) (lf 62129856929871) (lf 62129856929871)) (node (lf 9328607239) (lf 1071933684510670860) (lf 9328607239) (lf 9328607239)))) (node (node (node (lf 1237127) (lf 136348770959412) (lf 6494001601647080685604) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1008900880973856812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553901350691461298487312) (lf 1008923977697722454) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905775325369) (lf 1130496976098770982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5436088337) (lf 1026937272601968724) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 109964048203828) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711885013) (lf 8486529217773582450784) (lf 16711885013) (lf 16711885013)) (node (lf 3178785) (lf 16442327110) (lf 3178785) (lf 3178785))) (node (node (lf 12416458901) (lf 900819991501651996) (lf 12416458901) (lf 12416458901)) (node (lf 434205) (lf 8486367065097252634678) (lf 434205) (lf 434205)) (node (lf 15504023779) (lf 1130500272888872972) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 855758701360300040) (lf 3359063) (lf 3359063))) (node (node (lf 4228112407) (lf 117653516009512) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1117010363385823290) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773452495) (lf 1130534358420930582) (lf 140203773452495) (lf 140203773452495)) (node (lf 1116978478555529244) (lf 720657308937617428) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082344) (lf 747680006213517334) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 123158724870184) (lf 12953329823) (lf 12953329823)) (node (lf 50032947060803) (lf 131948912394298) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 1103500666297057306) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 112159514787898) (lf 1071947978161913894) (lf 1155085)) (node (lf 10920688686960707141640) (lf 864785693569187884) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1531272257522516036) (lf 131954818023530) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 1130514568553513002) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 1080990363735162982) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 131954818023476) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 1130484879457419272) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 5903624711100845686792) (lf 3326251) (lf 3326251))) (node (node (lf 50031738740763) (lf 1026930676673052700) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550622) (lf 9371972910223507357750) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808365639) (lf 1103472078591655956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457387) (lf 8781316788803793485836) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 981879286095626284) (lf 972859988790345750) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1035945568885194792) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 954868681233039424) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 134700912394272) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 9060565050) (lf 1071953475720052784) (lf 253969)) (node (lf 26941055131661) (lf 8855419034664868462636) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419557713788998) (lf 9150566961834990714964) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178765) (lf 1130534360165761072) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 1008892084880736284) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1080987063388209204) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101255839) (lf 138001058430984) (lf 15101255839) (lf 15101255839)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 1026915279751708712) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272032) (lf 105560230330426) (lf 106115624272032) (lf 106115624272032)) (node (lf 8121098341) (lf 134700107169812) (lf 8121098341) (lf 8121098341)) (node (lf 3506553) (lf 828753600296828940) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 116557561364532) (lf 6125057710773940551712) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 1117019159478976552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465227) (lf 9371981922920320254016) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 1103486373316771876) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695879) (lf 1116998270033264704) (lf 1071967769371164742) (lf 1695879)) (node (lf 7449485359) (lf 13422247988) (lf 7449485359) (lf 7449485359)) (node (lf 14564384981) (lf 8855446079352376918102) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 138001460543550) (lf 3162391) (lf 3162391))) (node (node (lf 7896026205551422750854) (lf 109961632186396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341803) (lf 963870381587251254) (lf 4228341803) (lf 4228341803)) (node (lf 53332287299617) (lf 1103464381473275916) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457357) (lf 7231889363602151653384) (lf 3457357) (lf 3457357))) (node (node (lf 121506572181645) (lf 131948911951912) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342723) (lf 1117004865827602490) (lf 112713432342723) (lf 112713432342723)) (node (lf 69826572574799) (lf 134702523662358) (lf 69826572574799) (lf 69826572574799)) (node (lf 85770967089180) (lf 5903633724897170210836) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1188959098322862084) (lf 109963377696822) (lf 828759099465662500) (lf 1188959098322862084)) (node (lf 127005875298467) (lf 1080958476085526572) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 119860190068826) (lf 6107603027) (lf 6107603027)) (node (lf 136905573990584) (lf 1130507971215212582) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 11879456909) (lf 981902375571374166) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 981890277923356724) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711885001) (lf 9150621011627589025888) (lf 16711885001) (lf 16711885001)) (node (lf 3293473) (lf 134703731048522) (lf 3293473) (lf 3293473))) (node (node (lf 14564139157) (lf 109961632235548) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244527) (lf 9371810780636921724982) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 1130507969470382092) (lf 15504007331) (lf 15504007331)) (node (lf 3277145) (lf 909801896486158344) (lf 3277145) (lf 3277145))) (node (node (lf 1319071) (lf 126450682773544) (lf 1319071) (lf 1319071)) (node (lf 8412670170696942895236) (lf 1080983764853276730) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144046262788341966) (lf 1130493676758532122) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 9060122664) (lf 747678906701889556) (lf 9060122664) (lf 9060122664)))))) (node (node (node (node (node (lf 90117) (lf 9060171816) (lf 972858889278717972) (lf 90117)) (node (lf 1302679) (lf 109964048203816) (lf 1302679) (lf 1302679)) (node (lf 12027736546106338197510) (lf 1117015860944044090) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856716849) (lf 1130500273828397082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13490069641) (lf 1035927978913873974) (lf 828759099599880230) (lf 13490069641)) (node (lf 1035927981061849222) (lf 864785690750566444) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 1117015866312949856) (lf 14295916739) (lf 14295916739)) (node (lf 16779215068) (lf 137999850012710) (lf 16779215068) (lf 16779215068))) (node (node (lf 1204243) (lf 1080983766396960858) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 1080969471201902644) (lf 132504104607889) (lf 132504104607889)) (node (lf 190221619118106) (lf 1080990361923174502) (lf 190221619118106) (lf 190221619118106)) (node (lf 3211559) (lf 138004682096720) (lf 3211559) (lf 3211559))) (node (node (lf 828750302433935496) (lf 1008892084880883740) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823216705591) (lf 1117002670965456950) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909316706469) (lf 1130514566540247052) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 6051198665889813790732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597573) (lf 9329000488) (lf 792716003158392854) (lf 1597573)) (node (lf 106113677893777) (lf 136352864600104) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 1144050653250650170) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 1103473178908606496) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017453136398098442) (lf 119855827861562) (lf 7453367404769078444074) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 1026930677746794540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237829) (lf 9150539935839179931724) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 134702523875376) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 131950724382826) (lf 1220629) (lf 1220629)) (node (lf 34638307680279) (lf 1035944469373550644) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101304989) (lf 1103469878763061256) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 675614716265152520) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 8412670146501176623132) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 9150666024534118629430) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 1130496974890811412) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359091) (lf 6272586616372495335436) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 1080958477897957420) (lf 7969714100451206758426) (lf 4630585349)) (node (lf 11476983971) (lf 119853881704488) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 8412679173491640680512) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 137999447359520) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 139647305891898) (lf 1071961177267748926) (lf 385055)) (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577650839) (lf 8486529211176512684116) (lf 16577650839) (lf 16577650839)) (node (lf 3326221) (lf 16443179078) (lf 3326221) (lf 3326221))) (node (node (lf 10256777044238822162438) (lf 774704901304713244) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 1144039658134208564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698602655) (lf 134699301781512) (lf 14698602655) (lf 14698602655)) (node (lf 3260741) (lf 6272640657369000624136) (lf 3260741) (lf 3260741))) (node (node (lf 18143888187405) (lf 3892740136) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 116561655005242) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 1130488178931875862) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 765688907835981836) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 123154631229492) (lf 7969741125347505913888) (lf 13221798021)) (node (lf 1026915284114751620) (lf 819749693805723692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 9372062987713613070400) (lf 7449731143) (lf 7449731143)) (node (lf 17114783959) (lf 1103492970386636836) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731789) (lf 136352864723064) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 123151745237044) (lf 7449468967) (lf 7449468967)) (node (lf 14564384969) (lf 9371981935014948159574) (lf 14564384969) (lf 14564384969)) (node (lf 3326231) (lf 1130534361105285182) (lf 3326231) (lf 3326231))) (node (node (lf 10805764233) (lf 1026906483658752028) (lf 10805764233) (lf 10805764233)) (node (lf 483381) (lf 100062672142390) (lf 483381) (lf 483381)) (node (lf 15101272225) (lf 1130491476795719692) (lf 15101272225) (lf 15101272225)) (node (lf 3293521) (lf 792708305905909768) (lf 3293521) (lf 3293521))) (node (node (lf 990879889489035404) (lf 109963377033256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182403) (lf 116555346772026) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291535) (lf 134700241305622) (lf 69826438291535) (lf 69826438291535)) (node (lf 109961632899100) (lf 6272586620770541846548) (lf 109961632899100) (lf 109961632899100))))) (node (node (node (node (lf 155655) (lf 13422911528) (lf 7453178242589612261398) (lf 155655)) (node (lf 10625612834976808796176) (lf 1035933474257109032) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14497161412) (lf 1080989262411497530) (lf 14497161412) (lf 14497161412)) (node (lf 16175186096) (lf 1130507970409906202) (lf 16175186096) (lf 16175186096))) (node (node (lf 221195) (lf 1116992772206690358) (lf 909828290939273254) (lf 221195)) (node (lf 26940786663433) (lf 1008900880973905964) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 1080989268317175908) (lf 14430134419) (lf 14430134419)) (node (lf 210015244697662) (lf 1130500274902138922) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5570207763) (lf 1117015861950873696) (lf 5570207763) (lf 5570207763)) (node (lf 131954281685136) (lf 116561655005236) (lf 131954281685136) (lf 131954281685136)) (node (lf 14832853147) (lf 9372063008604333998182) (lf 14832853147) (lf 14832853147)) (node (lf 3326247) (lf 5903588682303826657288) (lf 3326247) (lf 3326247))) (node (node (lf 972878685320429704) (lf 1116978477548388380) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 96114251527134608856825886) (lf 9371864823832450269238) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 134155788124324) (lf 1103512759985618956) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490145) (lf 828743704692031500) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 139647305891880) (lf 101165136740374) (lf 1597575)) (node (lf 15100813457) (lf 1026937269984591912) (lf 15100813457) (lf 15100813457)) (node (lf 120410282221763) (lf 1026930679088971840) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 1103478676466827296) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 125351036928007) (lf 972870983906623530) (lf 95118293049477)) (node (lf 94569476931722) (lf 8486421102795223040044) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406036) (lf 9371981929517390020684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 134701986136112) (lf 3383707) (lf 3383707))) (node (node (lf 10182981046450943836164) (lf 1117024658312331376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 1008923970718318644) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265136760400524181660) (lf 1103473177297993736) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522869) (lf 7231817306008113594376) (lf 3522869) (lf 3522869))) (node (node (lf 711654513434574986) (lf 9150611967044938924060) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362477601) (lf 918839882200645690) (lf 4362477601) (lf 4362477601)) (node (lf 1108016365720846502) (lf 1103486372243030036) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506547) (lf 7969687071156861091852) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483200005) (lf 9060171828) (lf 855785094605422618) (lf 2483200005)) (node (lf 15235113123) (lf 1117015860944044072) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 8486484164185122619456) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 1130494776941264932) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 954868683447631936) (lf 130854232637510) (lf 1187979)) (node (lf 96768634470564) (lf 1144008871808679980) (lf 96768634470564) (lf 96768634470564)) (node (lf 66526426882133) (lf 9150621005030519259220) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 16443179088) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 7895981168451274506268) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 136347495776308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465285902542) (lf 137997836746760) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3227975) (lf 747672309632122888) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397525) (lf 116553870114856) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 125357748158522) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 1130493676490096662) (lf 1957999) (lf 1957999)) (node (lf 3506559) (lf 101164465651724) (lf 3506559) (lf 3506559)))) (node (node (node (lf 319495) (lf 9329000500) (lf 972865486348402720) (lf 319495)) (node (lf 1368103) (lf 954857684640104492) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 1026937276695609428) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 1103500666968145956) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473609) (lf 981901276059746388) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 131948912001076) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101272277) (lf 9371981937213971415130) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 1103500669115629636) (lf 3277083) (lf 3277083))) (node (node (lf 14563860617) (lf 1116978477548339228) (lf 14563860617) (lf 14563860617)) (node (lf 532525) (lf 7822284278442500816950) (lf 532525) (lf 532525)) (node (lf 7181492323) (lf 1130494775330652172) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 7231979435594699227144) (lf 3424597) (lf 3424597))) (node (node (lf 4228128799) (lf 13422247976) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 1026938369496236090) (lf 125907571875973) (lf 125907571875973)) (node (lf 140203907735783) (lf 137998776270870) (lf 140203907735783) (lf 140203907735783)) (node (lf 1026906486276390940) (lf 6125039689778361270292) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 286739) (lf 117657073008680) (lf 7010483406417541988374) (lf 286739)) (node (lf 10805829789) (lf 1144019866924613672) (lf 10805829789) (lf 10805829789)) (node (lf 14497161352) (lf 1080990361923141690) (lf 14497161352) (lf 14497161352)) (node (lf 974931) (lf 1130514567479771162) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 13422878778) (lf 909818389160575014) (lf 1269899)) (node (lf 3288670245) (lf 1080958476085575724) (lf 3288670245) (lf 3288670245)) (node (lf 1744981) (lf 1080990367828803686) (lf 1744981) (lf 1744981)) (node (lf 1148555360443678910) (lf 1130511270018580522) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 125357748158516) (lf 3959873587) (lf 3959873587)) (node (lf 14698504347) (lf 1103458883646619656) (lf 14698504347) (lf 14698504347)) (node (lf 3244331) (lf 630578719320277000) (lf 3244331) (lf 3244331))) (node (node (lf 32437539397651) (lf 864776897476165660) (lf 32437539397651) (lf 32437539397651)) (node (lf 140200686117047) (lf 8486484158687564480566) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449927751) (lf 1130488178797658132) (lf 7449927751) (lf 7449927751)) (node (lf 3309929) (lf 7453151215494289850380) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 94567328596012) (lf 7969849206241004863510) (lf 1335443)) (node (lf 1335331) (lf 1144030862041055272) (lf 1335331) (lf 1335331)) (node (lf 981897982156300426) (lf 7896161332227578953792) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 1103486373048336416) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 126450682773515) (lf 972874282441424944) (lf 6346382602072256233604)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 8486466160781729382484) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 134701986218032) (lf 3260681) (lf 3260681))) (node (node (lf 14295474325) (lf 85765799608348) (lf 14295474325) (lf 14295474325)) (node (lf 101717107859607) (lf 1144034160575987764) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101288607) (lf 1103478674856214536) (lf 15101288607) (lf 15101288607)) (node (lf 3244351) (lf 6125039683181291503624) (lf 3244351) (lf 3244351))) (node (node (lf 981871590588432522) (lf 9150666010240467468316) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288670369) (lf 1008911876090232890) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098343) (lf 137998641971220) (lf 8121098343) (lf 8121098343)) (node (lf 3408249) (lf 720652910891106316) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 13422878772) (lf 909811792493494298) (lf 10000343173)) (node (lf 55528894308389) (lf 1117018059967332392) (lf 55528894308389) (lf 55528894308389)) (node (lf 990904631520952460) (lf 8486529200181396406336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798679) (lf 1130500274499485732) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 1008911878976176192) (lf 909831583702794302) (lf 1302667)) (node (lf 3288719403) (lf 100062672109620) (lf 3288719403) (lf 3288719403)) (node (lf 123709622509781) (lf 9371927891819419615318) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195157) (lf 134706147819630) (lf 3195157) (lf 3195157))) (node (node (lf 14429905047) (lf 819740897712701468) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 864791188308705334) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465017401502) (lf 1130534357481406472) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3162443) (lf 8781397851398063046664) (lf 3162443) (lf 3162443))) (node (node (lf 88521223348365) (lf 125351036878888) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 136352864600122) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929839) (lf 1130496975025029142) (lf 62129856929839) (lf 62129856929839)) (node (lf 85770966990876) (lf 909804095912099852) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 1368199) (lf 139647037456436) (lf 828753601907441700) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 1026915279751774252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716473473078771728) (lf 1117010368754810966) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136905708437720) (lf 1130500274633703462) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5436219409) (lf 1035944471588290644) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446953) (lf 918839882200645684) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930377) (lf 8855464099248444571744) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211553) (lf 16844980294) (lf 3211553) (lf 3211553))) (node (node (lf 14563942549) (lf 8264961085922410414108) (lf 14563942549) (lf 14563942549)) (node (lf 368669) (lf 864791191127326774) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 134702523580428) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 8781505937789120135176) (lf 3490135) (lf 3490135))) (node (node (lf 10805829787) (lf 119852807700520) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 1144031961552699450) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139654084813030) (lf 1103469879971020826) (lf 139654084813030) (lf 139654084813030)) (node (lf 94560953106439) (lf 7969714097152671875092) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 1106053) (lf 125353654517800) (lf 7969741119849947774998) (lf 1106053)) (node (lf 15100813471) (lf 125357748158504) (lf 15100813471) (lf 15100813471)) (node (lf 58829979623499) (lf 136347495776314) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 1130522264061280282) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 42334217805837) (lf 116557292929082) (lf 8781623047872106397734) (lf 42334217805837)) (node (lf 1400875) (lf 9150449846254446313516) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 136352864600170) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 138000118448170) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 14161207443) (lf 14161207443)) (node (lf 100067571941522) (lf 136352864600116) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853197) (lf 1103464381204840456) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 6272559592575707807752) (lf 3178801) (lf 3178801))) (node (node (lf 50031738707987) (lf 1035937875927810076) (lf 50031738707987) (lf 50031738707987)) (node (lf 139650863194294) (lf 1035927976967716918) (lf 139650863194294) (lf 139650863194294)) (node (lf 61029808136231) (lf 1130493676355878932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162479) (lf 5682272791614206427148) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1089541) (lf 1026915282100977708) (lf 6125039693076896153626) (lf 1089541)) (node (lf 11208532131) (lf 1080981565829988392) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 137999447277600) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385041) (lf 9329000506) (lf 104465953243198) (lf 385041)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104419557713788950) (lf 9371927890719907987540) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195149) (lf 134702926594110) (lf 3195149) (lf 3195149))) (node (node (lf 47832446984211) (lf 1026906483658653724) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 1117015860944044084) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114603727) (lf 1103486371437723656) (lf 17114603727) (lf 17114603727)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))) (node (node (lf 2214830107) (lf 94565113888808) (lf 2214830107) (lf 2214830107)) (node (lf 106115624206496) (lf 1080969471201902650) (lf 106115624206496) (lf 106115624206496)) (node (lf 7584129065) (lf 137998642053140) (lf 7584129065) (lf 7584129065)) (node (lf 3539321) (lf 7010510422517748121612) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 117656804573236) (lf 6272640670563140157472) (lf 11074117765)) (node (lf 125905692565667) (lf 1144040757645852712) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 1080969471202246720) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 1130507971080994852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 112163608944716) (lf 130849266335814) (lf 1695903)) (node (lf 3154468903) (lf 112155286782004) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509769) (lf 8855464093750886432854) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211543) (lf 1130514569895690302) (lf 3211543) (lf 3211543))) (node (node (lf 10805764245) (lf 954848888547082268) (lf 10805764245) (lf 10805764245)) (node (lf 4228341787) (lf 981884780365168694) (lf 4228341787) (lf 4228341787)) (node (lf 193520556769360) (lf 1130485979237498892) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178833) (lf 765686708141637640) (lf 3178833) (lf 3178833))) (node (node (lf 720662262378037388) (lf 136347495333928) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853827) (lf 1144026463994478650) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826572574767) (lf 138001058545686) (lf 69826572574767) (lf 69826572574767)) (node (lf 85771235524636) (lf 675621312663830548) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 9740061023700435124228) (lf 954863185889493046) (lf 855785095276511268) (lf 9740061023700435124228)) (node (lf 100066766635142) (lf 1116987273641361452) (lf 100066766635142) (lf 100066766635142)) (node (lf 6107619411) (lf 1117012567778066522) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 1130511269750145062) (lf 2089211) (lf 2089211))) (node (node (lf 10805715081) (lf 1008923973335646294) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 1008911876090232884) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9150593986187843240136) (lf 9150666047623862812768) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326241) (lf 138002265931850) (lf 3326241) (lf 3326241))) (node (node (lf 12416458889) (lf 918820090991296540) (lf 12416458889) (lf 12416458889)) (node (lf 69823350956091) (lf 954873084379824182) (lf 69823350956091) (lf 69823350956091)) (node (lf 1035953273856082082) (lf 1103489670241091596) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359067) (lf 1071931485487415304) (lf 3359067) (lf 3359067))) (node (node (lf 10671579287) (lf 7114014760) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 1117012562409111610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139654017630414) (lf 1103473178505953306) (lf 139654017630414) (lf 139654017630414)) (node (lf 9328558120) (lf 8781397857995132813332) (lf 9328558120) (lf 9328558120)))))) (node (node (node (node (node (lf 155653) (lf 9328607272) (lf 5903651740395191353366) (lf 155653)) (node (lf 1564831) (lf 963875879145439272) (lf 1564831) (lf 1564831)) (node (lf 12027736550504854511622) (lf 1144037459110920250) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7583965233) (lf 134702523695130) (lf 7583965233) (lf 7583965233))) (node (node (lf 900799099506311300) (lf 1035927979182309430) (lf 855785095410728998) (lf 900799099506311300)) (node (lf 26940786663461) (lf 109962705977388) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 1144037464077221984) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 1103500667102363686) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 1080983766665396314) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 1116998268757737524) (lf 105564995944592) (lf 105564995944592)) (node (lf 1558295504352788506) (lf 1117019159479009382) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 5460866824533992112136) (lf 3227943) (lf 3227943))) (node (node (lf 972865490509791368) (lf 1035913683047759900) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216705567) (lf 8486421108292781178934) (lf 69823216705567) (lf 69823216705567)) (node (lf 134155788370116) (lf 134699570298892) (lf 134155788370116) (lf 134155788370116)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 131950724382760) (lf 7969786155846221561878) (lf 1138823)) (node (lf 123705863938193) (lf 1117004865827602472) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291233317385788735498) (lf 918844288031883328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 1130494776672829472) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 119856096297018) (lf 93463857643562) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 1035937877001551916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 9150548943038434689100) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 138001058758704) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 136348770959466) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1080980466318344244) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 1130491476527284232) (lf 14832804045) (lf 14832804045)) (node (lf 3326257) (lf 5903651732698609958920) (lf 3326257) (lf 3326257))) (node (node (lf 87421711769747) (lf 8412724189696705167388) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592305) (lf 9372026953419035902006) (lf 4362592305) (lf 4362592305)) (node (lf 130857387704486) (lf 1103478675661520916) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391859) (lf 7010456379322219577356) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 6272640667264605274138) (lf 1409392645)) (node (lf 12013854883) (lf 1144034160575987752) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849541) (lf 9371909865326282195008) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523817079) (lf 1103500666699710496) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 109964048203783) (lf 909834889216999492) (lf 647199)) (node (lf 95119232770189) (lf 1035922479409578028) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108004270019068054) (lf 8855464092651374805076) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162383) (lf 16845832262) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044239291965446) (lf 774704901707366428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 1080990361923141684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114554527) (lf 137997836664840) (lf 17114554527) (lf 17114554527)) (node (lf 3342661) (lf 6494001586253917896712) (lf 3342661) (lf 3342661))) (node (node (lf 2214830101) (lf 105557411659816) (lf 2214830101) (lf 2214830101)) (node (lf 5033746499) (lf 117661166649402) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 1103469879702585366) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3383707) (lf 855785093665898508) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 125353386082356) (lf 792721500045443104) (lf 1105927)) (node (lf 125355399856260) (lf 94561892728876) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695947) (lf 1117004871196672076) (lf 1695947) (lf 1695947)) (node (lf 17114783927) (lf 1130514568150859812) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 136352864755832) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 125351036928052) (lf 7449600047) (lf 7449600047)) (node (lf 16711885015) (lf 9150666042126304673878) (lf 16711885015) (lf 16711885015)) (node (lf 3162395) (lf 138001863196740) (lf 3162395) (lf 3162395))) (node (node (lf 12416458903) (lf 1035913683047710748) (lf 12416458903) (lf 12416458903)) (node (lf 483373) (lf 1080963973643714614) (lf 483373) (lf 483373)) (node (lf 123709823844512) (lf 1103472078054785036) (lf 123709823844512) (lf 123709823844512)) (node (lf 3342673) (lf 855785093397463048) (lf 3342673) (lf 3342673))) (node (node (lf 1302559) (lf 1035927976698888232) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1080980466318344250) (lf 117111747322053) (lf 117111747322053)) (node (lf 110620845065368920025317422) (lf 137998776188950) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 954848891969896476) (lf 7010456383720266088468) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 155659) (lf 116557292929064) (lf 693636811356061718) (lf 155659)) (node (lf 10625756950164884652048) (lf 105560230330408) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118760746287240) (lf 1117018059967332410) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175186096) (lf 1103489671180615706) (lf 16175186096) (lf 16175186096))) (node (node (lf 352267) (lf 1116992772475125814) (lf 101166210482214) (lf 352267)) (node (lf 3288670247) (lf 1026915279751823404) (lf 3288670247) (lf 3288670247)) (node (lf 14698569923) (lf 1117018065336205412) (lf 14698569923) (lf 14698569923)) (node (lf 17114783983) (lf 134702523826218) (lf 17114783983) (lf 17114783983))) (node (node (lf 1812127763) (lf 125353654567012) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 117661166649396) (lf 3691421747) (lf 3691421747)) (node (lf 121510733373595) (lf 1117024657037197418) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424553) (lf 6124949611188743929864) (lf 3424553) (lf 3424553))) (node (node (lf 972878685320413320) (lf 1144000075715264540) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 96114251527134608588390430) (lf 9371900852629469298742) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892455) (lf 1130534357749841932) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 94567060111404) (lf 855766397270605846) (lf 1204363)) (node (lf 15101075617) (lf 1035944469373550632) (lf 15101075617) (lf 15101075617)) (node (lf 981897982156300482) (lf 1035937878343729216) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023603) (lf 1130500274231050272) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 125353386082362) (lf 101166881488944) (lf 112710479093893)) (node (lf 11544125578) (lf 8855355984270085161004) (lf 11544125578) (lf 11544125578)) (node (lf 9003002017000365523092) (lf 9150666036628746534988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 138000521019440) (lf 3178761) (lf 3178761))) (node (node (lf 10537312403) (lf 1144046256076603504) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 1117010363385823284) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101288663) (lf 1130494775062216712) (lf 15101288663) (lf 15101288663)) (node (lf 3359031) (lf 693629114103578632) (lf 3359031) (lf 3359031))) (node (node (lf 8043492070650799079562) (lf 1035913683316555804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 954868679756480570) (lf 106115691389105) (lf 106115691389105)) (node (lf 7584145509) (lf 1130507970007253012) (lf 7584145509) (lf 7584145509)) (node (lf 3539315) (lf 6125039685380314759180) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630683653) (lf 9328607284) (lf 972878684917268506) (lf 4630683653)) (node (lf 1351717) (lf 1144037459110920232) (lf 1351717) (lf 1351717)) (node (lf 120960038027460) (lf 981890278997311552) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800679) (lf 1103475378200330276) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 963875882433953856) (lf 111063023091786) (lf 1187975)) (node (lf 96768634470540) (lf 9150666019036560490540) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526963769431) (lf 9150666041026793046100) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 16845832272) (lf 3293455) (lf 3293455))) (node (node (lf 14429642899) (lf 8412490002516081475612) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 139646433312820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008926177661403294) (lf 1103500665089097736) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3260743) (lf 7453232278088559411208) (lf 3260743) (lf 3260743))) (node (node (lf 88521223397517) (lf 117653515960360) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 126457259802682) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 1103473178237517846) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539327) (lf 855760900383555596) (lf 3539327) (lf 3539327)))) (node (node (node (lf 581639) (lf 131950724382772) (lf 909815091028377632) (lf 581639)) (node (lf 56628540153895) (lf 963864884029063212) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502292496) (lf 1035944475950366804) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 1103512761596231716) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 1008922873824018516) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 136347495383092) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762026697) (lf 1080983764853407834) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293467) (lf 1130534361507938372) (lf 3293467) (lf 3293467))) (node (node (lf 14564139159) (lf 1144000075715215388) (lf 14564139159) (lf 14564139159)) (node (lf 532509) (lf 8043645207327418089526) (lf 532509) (lf 532509)) (node (lf 6913024035) (lf 1130496974353940492) (lf 6913024035) (lf 6913024035)) (node (lf 3473749) (lf 855758700689211400) (lf 3473749) (lf 3473749))) (node (node (lf 2080595991) (lf 112155286781992) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1035945568885194810) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058063) (lf 1103500666028621846) (lf 132507192058063) (lf 132507192058063)) (node (lf 1035913685531148316) (lf 6272613642368306118676) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 548883) (lf 119856096297000) (lf 720658409120333846) (lf 548883)) (node (lf 106113677910173) (lf 116561655005224) (lf 106113677910173) (lf 106113677910173)) (node (lf 118760746287240) (lf 1117019159478976570) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 134700509823002) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 13422911546) (lf 972868784883286054) (lf 1400971)) (node (lf 2751766537) (lf 1116987273641410604) (lf 2751766537) (lf 2751766537)) (node (lf 48933972369429) (lf 1117019164847833190) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 134701583482922) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1144039659006836836) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 126457259802676) (lf 3691405347) (lf 3691405347)) (node (lf 9224362949183415074970) (lf 1130480481410842632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 5534689829625983565832) (lf 3260715) (lf 3260715))) (node (node (lf 50029725442067) (lf 9150449837458353291292) (lf 50029725442067) (lf 50029725442067)) (node (lf 140200686117023) (lf 9371927874227233570870) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449927719) (lf 1103469879568367636) (lf 7449927719) (lf 7449927719)) (node (lf 3391851) (lf 666609716033650700) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 109962706608172) (lf 82468741365782) (lf 1597587)) (node (lf 2617548835) (lf 1008923970718318632) (lf 2617548835) (lf 2617548835)) (node (lf 981896882577490058) (lf 8265096213702441074752) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 1130507970812559392) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 126453166161978) (lf 909823887121399856) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 8855401042256591503444) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 138000521101360) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 109961632088092) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 1026943867054456884) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255887) (lf 1130500272620437512) (lf 15101255887) (lf 15101255887)) (node (lf 3277119) (lf 6272613635771236352008) (lf 3277119) (lf 3277119))) (node (node (lf 1286173) (lf 94561490010152) (lf 1286173) (lf 1286173)) (node (lf 869299194036617376) (lf 1026926274868150330) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7584145449) (lf 1103492969312894996) (lf 7584145449) (lf 7584145449)) (node (lf 3424633) (lf 7969714092754625363980) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 112159514787892) (lf 7969903251635556663322) (lf 11074084997)) (node (lf 55528894341157) (lf 126450951569448) (lf 55528894341157) (lf 55528894341157)) (node (lf 120960037978252) (lf 9371972915721065496640) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986798647) (lf 134702523777060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 1026926277485690944) (lf 7969903271426765963326) (lf 1695883)) (node (lf 3288719399) (lf 1116992771199516724) (lf 3288719399) (lf 3288719399)) (node (lf 119311441764553) (lf 8412724221582542372950) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227925) (lf 138004682702958) (lf 3227925) (lf 3227925))) (node (node (lf 100615985488019) (lf 85765799706652) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 918834384642457654) (lf 16711688377) (lf 16711688377)) (node (lf 1144034166482518174) (lf 1103463281961631756) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3195211) (lf 828755799051681800) (lf 3195211) (lf 3195211))) (node (node (lf 121506840682645) (lf 126450682724392) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953868503918561476612) (lf 1035940071326974010) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 69826572574823) (lf 1103478675795738646) (lf 69826572574823) (lf 69826572574823)) (node (lf 85771235426332) (lf 972854491232206860) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1122313) (lf 100064618299446) (lf 6494019616045590200356) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 1035922479140732972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716473473078755344) (lf 1026940575230492762) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 136905708437688) (lf 134702523793446) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731940489) (lf 1117009264881107028) (lf 9731940489) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 954868679756480564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272265) (lf 9150612004428334268512) (lf 15101272265) (lf 15101272265)) (node (lf 3244321) (lf 134704670638150) (lf 3244321) (lf 3244321))) (node (node (lf 12416360585) (lf 8486322014807327686684) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 8855301946572114755638) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 138001058463756) (lf 15369789603) (lf 15369789603)) (node (lf 3178841) (lf 882780298453483528) (lf 3178841) (lf 3178841))) (node (node (lf 10805829783) (lf 123151745237032) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 1035947767908483130) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957436235982) (lf 1130491477735243802) (lf 131957436235982) (lf 131957436235982)) (node (lf 94560953106443) (lf 6272640663966070390804) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 1138821) (lf 126452897726504) (lf 765694404723032086) (lf 1138821)) (node (lf 10805813393) (lf 126457259802664) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 139646433312826) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 1130534358689366042) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 116557561364538) (lf 828759099868315690) (lf 80999653353768227677749252)) (node (lf 58827026571307) (lf 954873083708735532) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531270608053633044) (lf 139651399532650) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 1103500667370799146) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 1117019160754192486) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 1117004865827602484) (lf 3557072917) (lf 3557072917)) (node (lf 14832853149) (lf 1130485978969063432) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 6124994647185017716744) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 1117002669220626460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139650863194270) (lf 8855473083357955145782) (lf 139650863194270) (lf 139650863194270)) (node (lf 131407143526567) (lf 1103473178103300116) (lf 131407143526567) (lf 131407143526567)) (node (lf 3285391) (lf 6124994649384040972300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 1026915282369413164) (lf 6272613645666841002010) (lf 872488965)) (node (lf 11476967587) (lf 1117010363385823272) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 9371900858127027437632) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 1103492970118201376) (lf 2040053) (lf 2040053))) (node (node (lf 647185) (lf 131950724382778) (lf 909831590682116158) (lf 647185)) (node (lf 26941055082509) (lf 8486529189186280128556) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564384979) (lf 8412724220483030745172) (lf 14564384979) (lf 14564384979)) (node (lf 3244301) (lf 138001461477438) (lf 3244301) (lf 3244301))) (node (node (lf 47832447049751) (lf 1035913683047612444) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 1035953265466703924) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603679) (lf 1130507969201946632) (lf 17114603679) (lf 17114603679)) (node (lf 3178821) (lf 828752500516749320) (lf 3178821) (lf 3178821))) (node (node (lf 15944730714125) (lf 1080958476085461032) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115221553312) (lf 1116998268757737530) (lf 106115221553312) (lf 106115221553312)) (node (lf 8120999977) (lf 1103500665894404116) (lf 8120999977) (lf 8120999977)) (node (lf 3187075) (lf 8781397853597086302220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 119855827861556) (lf 828753601639006240) (lf 13221601413)) (node (lf 125905692565637) (lf 131948912394280) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 1144019866924957760) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 1103489671851704356) (lf 16712130775) (lf 16712130775))) (node (node (lf 927828394321723526) (lf 126457260105830) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 4228243499) (lf 116553870164020) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930391) (lf 9150611998930776129622) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227927) (lf 138001460625470) (lf 3227927) (lf 3227927))) (node (node (lf 10134659209) (lf 963856087936040988) (lf 10134659209) (lf 10134659209)) (node (lf 3959775259) (lf 1008906378532044854) (lf 3959775259) (lf 3959775259)) (node (lf 193520556769312) (lf 1103466580496564236) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211601) (lf 7453250292487068925960) (lf 3211601) (lf 3211601))) (node (node (lf 990879889489084564) (lf 139646432870440) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571876035) (lf 963886874261880890) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324327) (lf 1103486372377247766) (lf 69826438324327) (lf 69826438324327)) (node (lf 85770967138332) (lf 7453160227091591118868) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 1188972292462395396) (lf 963870384875814966) (lf 828755801064947750) (lf 1188972292462395396)) (node (lf 126455045701766) (lf 1144008871808237612) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839151123) (lf 1144034165542338650) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 134701315047462) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 1026938371845161046) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 1026926274868150324) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 8855473108646722584676) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 1130522267282505802) (lf 3195173) (lf 3195173))) (node (node (lf 14563942537) (lf 954848888547131420) (lf 14563942537) (lf 14563942537)) (node (lf 35738356211759) (lf 1008916279908368438) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 134699570216972) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 5534689831825006821388) (lf 3391835) (lf 3391835))) (node (node (lf 12819095707) (lf 131948912001064) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 1144034160575987770) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1974385) (lf 1130494776270176282) (lf 1974385) (lf 1974385)) (node (lf 100059182333963) (lf 81369229738004) (lf 100059182333963) (lf 100059182333963)))))) (node (node (node (node (node (lf 286725) (lf 105562444922920) (lf 7010456384819777716246) (lf 286725)) (node (lf 1318945) (lf 981890277923356712) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1035953265466703930) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974510) (lf 138001058578458) (lf 1974510) (lf 1974510))) (node (node (lf 1138699) (lf 100064887128118) (lf 882806693175001126) (lf 1138699)) (node (lf 22542605918217) (lf 918828887084318764) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 1035953272043389028) (lf 14698602707) (lf 14698602707)) (node (lf 210015244697710) (lf 1130522264866586662) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1812111379) (lf 1812111379)) (node (lf 131954281685164) (lf 1144019866924613684) (lf 131954281685164) (lf 131954281685164)) (node (lf 14832853203) (lf 9150666050922397696102) (lf 14832853203) (lf 14832853203)) (node (lf 3260711) (lf 5534653800828964536328) (lf 3260711) (lf 3260711))) (node (node (lf 972878685320429716) (lf 85769020981276) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823216672815) (lf 918834386655871030) (lf 69823216672815) (lf 69823216672815)) (node (lf 134155788370084) (lf 137998105182220) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408225) (lf 6272559594774731063308) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204359) (lf 136348502523944) (lf 855785094336987158) (lf 1204359)) (node (lf 123708011454621) (lf 963886874261880872) (lf 123708011454621) (lf 123708011454621)) (node (lf 113813212455107) (lf 954873085050912832) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056439) (lf 1103475377931894816) (lf 2056439) (lf 2056439))) (node (node (lf 112710479126669) (lf 123154362794042) (lf 909820588586516522) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 1080973873275338796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510330671253) (lf 9150593979034708475980) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 1130507971886301232) (lf 3514795) (lf 3514795))) (node (node (lf 46732801122309) (lf 139647305891946) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 1117009263874179124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 1103472077786349576) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 6051225685288554807304) (lf 3473717) (lf 3473717))) (node (node (lf 120407194837147) (lf 8486511165991677591580) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592289) (lf 9372062982216054931510) (lf 4362592289) (lf 4362592289)) (node (lf 135255434215590) (lf 1130500273425743892) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424627) (lf 693631313126834188) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 100064618266676) (lf 828753601236353050) (lf 2483134469)) (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 8265123235300205346880) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 1130534359092019232) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 109964048785472) (lf 107764488208452) (lf 647215)) (node (lf 97318390243469) (lf 1080958476085968940) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 9150611997831264501844) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 134703731900490) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 900814493943431196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 1117019159478976564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114521807) (lf 1130514566271811592) (lf 17114521807) (lf 17114521807)) (node (lf 3162439) (lf 828753600028393480) (lf 3162439) (lf 3162439))) (node (node (lf 2214830093) (lf 13422198824) (lf 2214830093) (lf 2214830093)) (node (lf 13624713411) (lf 119860189937722) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 1130491477466808342) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408255) (lf 882806691430170636) (lf 3408255) (lf 3408255)))) (node (node (node (lf 73735) (lf 126452897726516) (lf 855785095008075808) (lf 73735)) (node (lf 1026915284114751620) (lf 864785690750517292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 963886881912307796) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 134701180911652) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 1117004867103031372) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 126450682773556) (lf 1450033) (lf 1450033)) (node (lf 123709622493385) (lf 1035947768177016922) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195163) (lf 134703328395332) (lf 3195163) (lf 3195163))) (node (node (lf 14563942551) (lf 85769020932124) (lf 14563942551) (lf 14563942551)) (node (lf 483357) (lf 1116992771199549494) (lf 483357) (lf 483357)) (node (lf 1859683) (lf 1130493675819008012) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 909828288926007304) (lf 3375445) (lf 3375445))) (node (node (lf 2214846491) (lf 1144014369366392872) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 1117009263874179130) (lf 125907840344261) (lf 125907840344261)) (node (lf 110621361578709332567638062) (lf 1130514567211335702) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 963856091224653852) (lf 693635711173345300) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 286731) (lf 116557561364520) (lf 6272613643467817746454) (lf 286731)) (node (lf 87046201075363972919820304) (lf 1080969471201902632) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490487432) (lf 1144039658134208570) (lf 13490487432) (lf 13490487432)) (node (lf 1974448) (lf 1130511268944838682) (lf 1974448) (lf 1974448))) (node (node (lf 614411) (lf 105562176487482) (lf 972878685722574886) (lf 614411)) (node (lf 2751782921) (lf 1035922479140782124) (lf 2751782921) (lf 2751782921)) (node (lf 14698569875) (lf 1144039663100477540) (lf 14698569875) (lf 14698569875)) (node (lf 17114783935) (lf 138001058709546) (lf 17114783935) (lf 17114783935))) (node (node (lf 10134659219) (lf 1080989264223535204) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 119860189937716) (lf 3959857203) (lf 3959857203)) (node (lf 14698569931) (lf 1144050653250650218) (lf 14698569931) (lf 14698569931)) (node (lf 3162411) (lf 6272523563778688778248) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 900825489059872796) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 8855401025763917086774) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024071) (lf 1103464382010146836) (lf 6913024071) (lf 6913024071)) (node (lf 3457381) (lf 7231790286609372577804) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 94567328546860) (lf 7453340372176197894166) (lf 1335435)) (node (lf 123708011454609) (lf 1080980466318344232) (lf 123708011454609) (lf 123708011454609)) (node (lf 8043708269824413548682) (lf 109964048547904) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 134702523744288) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 125353654517818) (lf 855780691592855600) (lf 112711552835717)) (node (lf 94569476931722) (lf 9150503889449974857772) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834291348) (lf 9372062994310682837068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 1103492971191943216) (lf 3211529) (lf 3211529))) (node (node (lf 14295408787) (lf 1144050654123114616) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 1080983764853276724) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101288655) (lf 1103475376321282056) (lf 15101288655) (lf 15101288655)) (node (lf 3522871) (lf 7453178234893030866952) (lf 3522871) (lf 3522871))) (node (node (lf 981871590655615114) (lf 9150620974244193681436) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389089) (lf 963875879145439290) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121016421) (lf 1103489670777962516) (lf 8121016421) (lf 8121016421)) (node (lf 3252619) (lf 6272613637970259607564) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 105562176487476) (lf 855768596964950042) (lf 4630814725)) (node (lf 29140078370853) (lf 1035953265466703912) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713499443340) (lf 8855419045659984740416) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800663) (lf 1130496975964553252) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302673) (lf 981890281211904064) (lf 104458973921342) (lf 1302673)) (node (lf 95119165653132) (lf 100059450884148) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526963769429) (lf 8855419057754612645974) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 134704671424600) (lf 3326223) (lf 3326223))) (node (node (lf 12282224791) (lf 9150359765465805717532) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 1117024657037197364) (lf 12953526455) (lf 12953526455)) (node (lf 1144037465285902494) (lf 1130522262853320712) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3293511) (lf 747672310303211528) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 119852807651368) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 13422641210) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574827) (lf 1130494776001740822) (lf 69826572574827) (lf 69826572574827)) (node (lf 9060122635) (lf 76971183226892) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 1122439) (lf 136348502523956) (lf 972865486348484640) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 981879282806980652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396716465226540220432) (lf 1117009269243183188) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 206716307161176) (lf 1130534359360454692) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288604689) (lf 1026937272333533268) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 139646432919604) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564368585) (lf 9372026973210245202010) (lf 14564368585) (lf 14564368585)) (node (lf 3326235) (lf 138002265882694) (lf 3326235) (lf 3326235))) (node (node (lf 10805747849) (lf 819740897981153308) (lf 10805747849) (lf 10805747849)) (node (lf 434221) (lf 8412580088802280210486) (lf 434221) (lf 434221)) (node (lf 7181459491) (lf 1103478675124649996) (lf 7181459491) (lf 7181459491)) (node (lf 3490133) (lf 7453340364479616499720) (lf 3490133) (lf 3490133))) (node (node (lf 4228112411) (lf 116553870164008) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 117654858416186) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203907735759) (lf 1130522263792844822) (lf 140203907735759) (lf 140203907735759)) (node (lf 1080949681804935196) (lf 7010483405318030360596) (lf 1080949681804935196) (lf 1080949681804935196))))) (node (node (node (node (lf 548899) (lf 123154362794024) (lf 828753600967917590) (lf 548899)) (node (lf 123705863954589) (lf 119860189937704) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 1144040757645852730) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 137999044706330) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 112159246352442) (lf 8781559997477323096102) (lf 1663115)) (node (lf 3288670217) (lf 1144008871808286764) (lf 3288670217) (lf 3288670217)) (node (lf 48933972254741) (lf 1144040762612105318) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 138000118366250) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 126453166194790) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 13422641204) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 1103463281693196296) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 5682263782215928414216) (lf 3309867) (lf 3309867))) (node (node (lf 50031738724379) (lf 9371810766343270563868) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833759) (lf 9150611981338590085174) (lf 140200551833759) (lf 140200551833759)) (node (lf 6912794663) (lf 1130491477332590612) (lf 6912794663) (lf 6912794663)) (node (lf 3441003) (lf 7969660049559096819724) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 981879285827190828) (lf 909809593470238742) (lf 1597603)) (node (lf 2885984291) (lf 1026938369496236072) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 8486457142587358347328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 1103489671583268896) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 7114014727) (lf 972874282441506864) (lf 7527046280383705464964)) (node (lf 3288703019) (lf 8486484153190006341676) (lf 3288703019) (lf 3288703019)) (node (lf 65426780905495) (lf 9150548947436481200212) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 1103500667773452336) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 963856087935942684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 1035951066443415604) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114603735) (lf 134702523547656) (lf 17114603735) (lf 17114603735)) (node (lf 3309887) (lf 6125057697579801018376) (lf 3309887) (lf 3309887))) (node (node (lf 18143888236565) (lf 94561892663336) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 1035933474257109050) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121016361) (lf 1130514567077117972) (lf 8121016361) (lf 8121016361)) (node (lf 3449251) (lf 6272640659568023879692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 116557292929076) (lf 972862187813601306) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 1080990361923141672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695823) (lf 8855473088855513284672) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 138001058660388) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 1035933476740448320) (lf 972881979022901310) (lf 1302663)) (node (lf 4228259887) (lf 105557411708980) (lf 4228259887) (lf 4228259887)) (node (lf 136903762043093) (lf 8486511197877514797142) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277077) (lf 1130511271360757822) (lf 3277077) (lf 3277077))) (node (node (lf 118209782145171) (lf 864776894657495068) (lf 118209782145171) (lf 118209782145171)) (node (lf 136352328261814) (lf 954863182198292534) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 7010528434717234380808) (lf 3244363) (lf 3244363))) (node (node (lf 121506840682637) (lf 7113965608) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940561512599404548) (lf 112157300195386) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856897071) (lf 1130500273559961622) (lf 62129856897071) (lf 62129856897071)) (node (lf 774704907143184412) (lf 5682272796012252938260) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 9740061023700435124228) (lf 100064886734902) (lf 828755800930730020) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 94565113954348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1035947774485250138) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 138001058676774) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805715085) (lf 1117009265149542484) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 963875879145439284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711950553) (lf 9371972933313251541088) (lf 16711950553) (lf 16711950553)) (node (lf 3277089) (lf 138004682096710) (lf 3277089) (lf 3277089))) (node (node (lf 14563844233) (lf 864776894657544220) (lf 14563844233) (lf 14563844233)) (node (lf 35738356244535) (lf 9150449851752004452406) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1103486371706159116) (lf 15504007363) (lf 15504007363)) (node (lf 3227993) (lf 7453367386077380771848) (lf 3227993) (lf 3227993))) (node (node (lf 12819112095) (lf 125351036928040) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 119853881704506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139654084813006) (lf 1103472078994309146) (lf 139654084813006) (lf 139654084813006)) (node (lf 94567328481320) (lf 828753600833699860) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1204357) (lf 126450682626059) (lf 7453250300183650320406) (lf 1204357)) (node (lf 12953329821) (lf 13422641192) (lf 12953329821) (lf 12953329821)) (node (lf 58829979607107) (lf 1117024657037197370) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 1103472079396962336) (lf 2056437) (lf 2056437))) (node (node (lf 81000833945388945089052676) (lf 117656804573242) (lf 855785095679164458) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 981894681473007660) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522401300) (lf 1117024662405972080) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 1130522265135022122) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 1144040758250029158) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 963886874261880884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305045) (lf 1103466580228128776) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 675614715594063880) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 8265060165114212745244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287656606) (lf 9371981917422762115126) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 135805726941351) (lf 1130494775867523092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309935) (lf 675616915288408076) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409359877) (lf 1035922481624170540) (lf 7010483408616565243930) (lf 1409359877)) (node (lf 12013838499) (lf 1144031961552699432) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 8043744292016778559552) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 1130514567882424352) (lf 2007269) (lf 2007269))) (node (node (lf 253963) (lf 136348502523962) (lf 104465953325118) (lf 253963)) (node (lf 3288702989) (lf 8855464070661142249516) (lf 3288702989) (lf 3288702989)) (node (lf 14564384919) (lf 8486511196778003169364) (lf 14564384919) (lf 14564384919)) (node (lf 3260685) (lf 134703329247300) (lf 3260685) (lf 3260685))) (node (node (lf 10256632915856606773254) (lf 1080949679992406044) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 1080989262411497524) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698602703) (lf 1103489669972656136) (lf 14698602703) (lf 14698602703)) (node (lf 3195205) (lf 7010501413119470108680) (lf 3195205) (lf 3195205))) (node (node (lf 1946378261) (lf 1116987273641295912) (lf 1946378261) (lf 1946378261)) (node (lf 1597507) (lf 1144019866924613690) (lf 1597507) (lf 1597507)) (node (lf 8121098281) (lf 1130534358286712852) (lf 8121098281) (lf 8121098281)) (node (lf 3219847) (lf 828755799320117260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 119856096297012) (lf 747685503771656224) (lf 11074183301)) (node (lf 94569074278532) (lf 1117024657037197352) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 9150666030031676768320) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 134701180829732) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 131954818211952) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 117653516009524) (lf 7449468971) (lf 7449468971)) (node (lf 15101272279) (lf 9371972927815693402198) (lf 15101272279) (lf 15101272279)) (node (lf 3277079) (lf 1103500668712976446) (lf 3277079) (lf 3277079))) (node (node (lf 12416376981) (lf 981870486713958428) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 1026920777309962294) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305049) (lf 1130488178260787212) (lf 15101305049) (lf 15101305049)) (node (lf 3244369) (lf 765686708812726280) (lf 3244369) (lf 3244369))) (node (node (lf 990879889489084556) (lf 100059450884136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 1008922871206674490) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076833871) (lf 1130507970141470742) (lf 61030076833871) (lf 61030076833871)) (node (lf 85771235573788) (lf 675621313334919188) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1188972292932182022) (lf 981884783385329718) (lf 7453250308979743342630) (lf 1188972292932182022)) (node (lf 1035927981061849222) (lf 7084369473998944649260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430150867) (lf 1026943873765376096) (lf 14430150867) (lf 14430150867)) (node (lf 2056413) (lf 137999849930790) (lf 2056413) (lf 2056413))) (node (node (lf 11879587985) (lf 1026938372113596502) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 1035933474257109044) (lf 132504104607917) (lf 132504104607917)) (node (lf 190221619183690) (lf 9150621013826612281444) (lf 190221619183690) (lf 190221619183690)) (node (lf 3309861) (lf 1130534361910591562) (lf 3309861) (lf 3309861))) (node (node (lf 14564139169) (lf 963856087936090140) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956087) (lf 1026930678417883190) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778560549) (lf 137998105100300) (lf 6778560549) (lf 6778560549)) (node (lf 3440987) (lf 5682263784414951669772) (lf 3440987) (lf 3440987))) (node (node (lf 1302683) (lf 136347495383080) (lf 1302683) (lf 1302683)) (node (lf 56630687883331) (lf 1035951066443415610) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584211025) (lf 1103475377529241626) (lf 7584211025) (lf 7584211025)) (node (lf 100064886702120) (lf 909808493958610964) (lf 100064886702120) (lf 100064886702120)))))))
set_option maxRecDepth 524288 in
private def p36375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc197827aa30b1e74375514f8122465c165867b073a0e841978aa5077a087c05951339cae3a941488d38954b19ec06780f71549098e1319185012244cc054914f0596465e12182b0a317094c66a514d8cf60eb4197839a815344cc7378e89051244cc7378e89046a01ac13182b30cf602a405c80c303ca453472391791d720e841ce915786420e8c8c740a9a26639bc744823500d6461404880a904c619ec8ab8eb905863a8404682db231608141d0839d06420eb413787050f5e2aec36480dd08ae03228c5d1571d7245e4564cac91c8d1a8635086df027d455e8998e6f1d1208d48c2809104c60acc17382cb056200cc8b28e1d0116455c8a880ef1c8e457c76a5157a30a024415880290152115c10280dca2a30b54035867b0192451436483a30d3e0e6c382832104dd44ce1029132a277455c3805133a30a098c1638eb9232e354c8a8913b051644cc744513ba30a462c72391991c3a454419091971aa6019c13182c71d720b1475082d323361a5c36c870122923a2419e8df1227646760f6813ea337461413182c71d72465c6a980eb058a3a8416982b30cf61c6c17a83a3073946660e6916aa2a3462c723867b22a20e6a8cbd18b1c8e05ec76a51958aae15428c9c141232312c42aa518f85ea440c137518d8f7a1c028c5c207230a098c163867b07420e741a783bca29f19ec102914f073946263df86e6a30b19ec8c29187840a0e728c2c263229e460e16682d1155f025455740a984c619ec06580cf073a0bf405482cd23030b44557c23d056102a613180cf0cf60e7417e8eb907462abc06880cb056619f405480f701ea10cc7818e47077a354c77f914d065e019c0478e8905aa0a2c89c517f8f7a1d1a8bec6e722f71efc363517983ee19ec8bbc3b10739098e1318ed4a2eb1a5c8b9c6f1041945c633d839d01ba0e8c22b916f841603248b6d1410de145ae33e9169812606ba563cac7037202446c651678cf60e8255dc6330c4e01c403983491575098e33d915f04c63ae41d6839d22c7033c182515f8cf607dc1d7839c84c7451c7508263056a39bc15c8d8d00b60244169867d1c8e45348b38d5322c606d405980cf155e06bc1908331065e38746f88e89021a08e48af5163840a19ec1d0839d065e0e8c8b18e88a2cf016c048867f01ea097c059803302ea07748b2c1fd226d458e14580ef229a01ac10586f50d3e4586358807ea2bf01ac145813f04de457636f879d0e0d456e09f807722b31b648abc7bd0d59454e379883f8f7e1b4a131d1531daa0eb475c820504c620fc33d82611cde0a147449155865e0e828a9c2050cf60e728a8c3af1da9453e1d68ed4a28f0254156513b8206043489d49bb8d461c22131c2050cf6098c1ce47f582f6354a3cac7c70f821e52131c2631da91fce078820a84c70e8c4dd89b70fee0ab475082a10fe61fd413183ad1d7244e478151298e12032435186cc84d319f48a34263a29a391c1318e1d03da37c434d8ed484c3098401082688d3719ec19883af0735098e8a68e4703ca02fc05c883f225219f404981af0366072c0da81cd003e00cc0818dbf1b1a011404e86bb0d7a1a6c34f871d0daa453c1318e6f04a604a28a7d14d1c8e079406180b90cf60e741d183b105ea3ae28a6c1e50cfa079c0f48e1d1be2452e04991468183030c0609149847209ba8a3c1170365451617a914381921c6c8a0c7bd0d8944e607982f50e361a5c36280c908b63bda564c0f11e052b1e0da81b7037236fc6c68ac580b202ca55dc67b01ae0e8241fc83f157319ec55bc20507412abe33d8aad819e0e82555c073154f08ec13d483f907e189c30f83530ce92a961de839c907f18bc30f8585155e20fc3038aa4907f187c31785850c4e16cc2d0883e954b19f45538843158e2ae41f383dd22722ab241fc67d154a20fc5628ab707ce0f7489c8aaa955f18bc30f85851552211433e8abb15920f9c1ee8aaea27f008c89ec03704bd44ee89b8e1c955f2abc89cc43508363bfa89bc67d226b024c0d95133865e3b52898c5eb0d251aa632083e50a4a12a2123c6a90e5d091612282470c75029e29480a689db18f42768672a25f126c353c76f0cde1a9c3dc46ab8d561f0a896c153069144ae322868a8d571aac3d8866ea2532a341b18a72a24f19143375125848200e2891c7c50e59448609981dca23f190423f84d90a4e04cc255511d88f2126a88dc51b0d05446632e84e5222d1e9e3d3861a8ed71edc3b5477b8f8a1dea88bc63d0ce5445630d877f0f6e1e9a3b8c7c50ee1444e1dd911186060372053c223014e077a887c55b0f131ed43db8788a21b18fc2c2510b88ee1262884c01f006a0fd2883cc130b6e27f2882c2f722071c043de871aa20319ec341400180120014000845b096610040a090ff8e9a43f63ce86de848308fc120863aa1f7025c87cc465086d43de30390f588d20372879c52108a143c60fc854c88e3116423850ef8a42115233cc4f30cf143b631e8678a1d718f432c8676a1d319ec60e50e780de03f404250e58e8e153e3de875a8a97153c06d854a897b130425e8186a1c718c431190e18a521a0a155c2430555171e20d85c68d131a243d88cd98f8a1f0a660c6350c5609ec2d34cb5996a33042658cd8996b13342678cb4a1bf192c33744858906121401c45d38ba2174c064428384860a0a86ec47b09fd) (ReplayFast.packedGroup 6 0x1da6091867d17ee19bc3d987c10ed248ac88e8be2a45704cc5748371130d1f3692d87cd245649bc705527984421592937c67d117607fc0d9803316c622e413d926ea4ef044493ac1ff226d49be31786271cf209b42d38c10a4571f34574867b073648ac925926ea4e7168c608526f8cfa19fc30f867b0c62381c6c983af03ba261c0928be3095613ac26c854aa45748cc9158e06a2cf133c5f147c38f861ec23e6c7cd15a70d8c56947cd86c249a43e68ebd22ce07f470347cd8cf61f341d082050f9b1f34705926f1d4e0ecc938c1ff24d7024c33e81b3035e19fc019801f022249ac12f526f812619f417383bb24db07cc10f81aea4d70b1c0f146978d2e39ca3e6c3610f9a49a61b18b008efb1f043be47cda4d21944189925b0e5e0c9c14682891cae396c1d68e528e5f1944397873b0f9a1a2a934c67b169b0d8c5a647898aba1e2433747b58f6e1ed2933c6cd0191499670582691bbd498e8bc9182a4c3376c92fc2691c0d49763e08768a4b727ec1b189d6a4b310dc76d525385623a425b9c3a316e6494c8744acb8c06306254cc67b15222b2c1bd8a98a4af2dcc5dc52559bfa382c31986271b860d341928b7316c52e861d68e0696e719ec5b98377070631725b9c67b17420dec5b9525386fe2d8a928c64f0d15493e76d84611dc5493604982aca49707f41d0524983e604440d9426983f609a28d4c0930cfa46a2921c0930cfa00f401f8d791b5a46a608881cf036144ae07b91a88f871f143e1912a8da71b4c3df86aea463490c91852479c02170c709524385ce490c117922b051a39da922c4690bf5490e173923ea48319ec91e523f8cf611a491ec60f0bed48ee0869210a4730b4c16a8e70a46f11a42a852358522392a919c11122c948c64db8363136948be11d825ea45b0d8c4a24ac5819e034c5624d979b2e48b46ab81b71abd48b60e181b91b25365e6cb8df5037a358a914c67b245148ae33d820524530e841a7839ca44f38fc0f48de6a44b2a441b18a76a447480c6e181e71b8d1a860f28e2903ce07a470082691ba5178e35085e2a44304fc08681051b25178e03586cb0e0e03242f18276a4031ef4387516fa2de48046b6521f88c6487622e8ef2a2a3025415682b1056608cc8a8521b8472166c13b520f8f5e1c12904c13f1ba547fe07580e51a29471e142828b1a5145be15e82b91c9d457e37a869f8f5e1ac234dc06b051647fa34bc26305b208bc33d92130d3e471c34b820104d20cc434d8dfd073638941d181e702d2057c6968d9f00ce06dc8b74697845e471c34f8dcf0d2e07a48af8e24a38f021c045808d1bfa39c40fe91c68d3f03bc9078e248d2f08bc6e7920900d2098c90982d90cf6032436286c90d2e1a7c37886dd243638941d7839b064204fa90dd20900d219f433d813f02820c84258839b0746084490cc5570a95485e2e18e80a42b06d4105521388ba3a0a908c069019246ec0a3520f81d648360bd8d2ca413040c0869208a41703cc0645209a2ca37f2903c0db0741481607780eb1a49480e0f481ed1be9480615a8d66a3ff00fc03b51fd8cf618cc31381f722be0d241d051fb9d02166c77751f98f7e1aea8a1d14305ed47de1909148a3eb37f42cd8e10a3e7016c05951f18e0647be3df8710a37346e438251ed80d647228f5c5cf19d544167408d47239203ac88251e983ce06e4064809f23cf1b143de86b8a3cb024402880b2a3c719ec60b85cf1821478633f816302ba07728efc67f00a2014c0f051dd807a1a8c03d82710d5a005c34b8747080546c623084631ddd1a963a880c90d4a1b3a351c7010e121a5c35186ad0e9e46c28edc6c9019147668d382d90cfa46ac7008e971d3634c4231860319d2304c0cc91d781921b1436486970d3e1ab43a591b1a36201ea8eac0c923a7100c36491d18f5e1d2a8e7c2c505594736035806d1cfd340e04682d90cfa473422e86031a0633a4609829f05ee1c6c34b86c50e0203248e481991bf9473633e867b1d063bcc8e484630e121a8c3a78403080a0f142588efb08ca15528e5c2330561472611c8270a38f44dc8e2c03305614706035826f229208cc1588e8aa37f46647164aa588c63ab2134c09304d108be5529183228e46fc74791bf0cf608bc1de9186845f47041318aa5237e460c33d81f7073a0e8419e822f1ae9470e52e829f13f946de03b8005027d46d6079845d236946ce8d980c8845f376c03991c303da08ba420d1b708ba352a117c06901ca0ae41d182df011a210411780dd08ae032436286970e36467c17c422f8cfa19ec068822f0aa1210604b88410b863b228e1ce07043e45aa8e0cea5237f19ec1978ab6a37b46ec06451afa35e032262bc7af0db9283e33d8c6118b6177462b4a0d8cf6283450985cf141d46ee36e91b98f5e1b228d7c6a10d952a968d78aa4a36f0b648d38d4b236b032430191b38d9a0be4391c6a30e4546c60048402a35f08ec039862f0c4e46b62d0827ca357022c0468e00a34f03cc0758d4aa267016c12f4aa58122465c03982630cf608141ce83a107460cbc19e8aa5077a03748cc9133234e3a3c6ed8ea51c0e0b7c0f6808b08ae01a48a280f31d99469e75291a71cad46a604881d31589469e15a8e8ea29f1ef436c51338cf60e84197914f00a244ca8d2c069008203a48d1c077234303248a0d1410d59467e3018ecca337)) (q (ReplayFast.packedGroup 6 0x4aa607480ed1c854a9e1d482faa54b49a472792a381ae2a9a950c2951cc14a7e2c6827ca397034c8a4826f2396374a94ec0d3229209bc8e58e28a2b7019c8db87850e1209bc009800722b546de03386b50dc246da8dcd1b904e92e5633e867b172a0dec5ad529b9c52498c710516d819245b410852999d4e0c946eb52978cf6492a94ac10d03da02341af8325033a48a4949cc570dd14a465b98bb8a2f70064064917b0d314a3e3c287169ca7394c5578e8aa5134a2470e5263847a498a946c4371cc94a2e3a58400a5130d7c7505287886e3ac23a0c7af0e814a1611e82cc8ea31ce43a8528381220b0c15646ed8e6e1e14376528186c625e28f3d1e7019149fe02d82c524fb08f412f527b8f7e49de36380c8a2fb0d7c064917d033949be01f806701d206dc03c86d3025149b6745835f1d4d49a604a91969aeb06d40dc8ad31ae9498e04a82c1055d496e8af820aa4ab08ec8cd4c0b86c6302a924c35f0339369e03380e12491366e01e803f1b36355c5698da6a493027403c922b8d3e1af2914c10d027d48961af82a2a1d303fc87452038cf647ce0fe839ca1d307cc89b8027006609a404986330c4e45e4874834c95d311e424c4a99811a0a8a0d7c4ad0e1e06bc54c922523e601d46f7834f15d130be1b08c2e95d3480c1b4836115d1480e9348bb8a3e709a404986330c4e07cc89b9199004e498c1a3834d232e0b3407f83b321d30c2c06e827d17c717b43034a99835e1c3c0498a9903e644dc8cc803323e52a66874870f04d2372c0d78093095a0c8403380750c66189c6f78e2101d207a454c834d232e0b3c8d48d9b007e04145f1813e835f43a438784ad00ea480c9158def069e06bc54cc1fd245106be9268e4f1cb62a640d782b71ca506be049867f0cfa0c1406780f9035e44dc08881e2a4571c3c8749203249a024c92d84ad0cfa07cc0d791991cae087c10e922b1cb62a648b783051ca548ae8bc832f1ca60a2c72552038e1e12b4901825f244b09a43198627006608ec8b2834ca407024c33f867d003e017c02d81b1036607cc0f150e98e1e12b403a920321d237bc1a79141a2822ba2901d25b2406093c910c36515d1480e3878093049a07cc8cc9137006648948f9c2b1059d45061b08b00a1d312b438780751bde0d3c70dc36306d22ee26f7c2690c66189c0c19233068d364e03380e903d2082c09f8c570de91da63ce87148e1f1da46c9870f1bde3482387d25b0e1e0a5c7014def82ea381a387c7691b26189c318870f02ee05bc0ae8c09898a300633f867d0cf615942a5470f8e1e34825f7c74b08052d363b287390d85264e6fc896781f20b1c182470f80ce1da46c984ad0642496c14a828f1c0e37e46fe805f04760ccc197825f1b86382c0b882b3058e0b049018df51abe38048d580e9007a0b7403c86ad0f7a1b64387813f00260a923b4c4ad0642496c0918e07069e259c0b2817b1b863484034803f0ed2382c0f892210db21ef435682971c0603fc182807901c2357c16382951bf11da619791790ed1259e70384ad1bea259c0f592230662382a4b3c9671c0619fc09181dd1c0e12b41a789931b2e2b4c6fc80f901220c845f78e0b18020ccc6e19197060a01a49108e0123560acc36f82dd046e1e745a64c01895a381c1a7925b1bfa495414381691a412fbe4b38e030cfe048c0ee8e07095a0d3c4c98d9715a637e407c8321065e0cc46fe8dc3060a01ac11a922105660b0c36f8e0123561e7416d8b4d8e2a0a924c9c99306c2261a4b3c67f024607745a6896706c6261a5a6cdf50cfe048c2568e07069e496c30f863117de12ac5a683a91c160cbc1468dfc969b2d345804bef824637d407784ad1c0e0c840b681811b86488c6908069244200fc5f1c6d90f7a1ab403c4b4d824a30e2569c09101f20b1c8f948b9a2f2380a3e6c21f03b91da66fe828b1c051cb6064914100f1140600f805103c606c2256c4ad15a612b43e6867b07062d32275c16f02ea0ee2256c7cd16e6495c1ba84ad0a02370c275815f02b60ee2275c4ad0a02370c3e68b7324ae19fc30f867d0c4e19ec3188d9309d630042a584bf0956386c70b8be30ab2133c6fa8c1b02ca19da275c67f0c3e18c43968be309d612aa396c67f045a07744c3812515d1140645d867d117249dc5b190e90ca219fc30f86310a0212ac3968bef18351cb633e867b09ae13a42a5450184d212b43e68b7324ae0dd492d867f17c614049308ae9043e0d541dd81e318361cb426384cf0aca3002396cdef030234741438dcb058e0dbc548450197c62ba42568b6321d219443e68b7324ae0c3419492610e5a0d543e28c1b0f6249bc33744ad96c643a432888bb0cfa2fdc3e68b7324ae0dd43b4922b06aa306c2568c0917de2f8c23c926f0a0219ba5f7c67d17ee19fc30f86310956447c2638bef22cf19bc23d85018f661df42804c09917619f445cc1ff035d12b63e68b7324ae0dd43b488bb16c648ac8b383bb15d20c9445c925b0cfe187c3188dfd1b260774553898704f637e46cb81250042094c07c8be3181202d41f684aca2cf0d5460d88bb0cfe187c33e86310432087c116817f035e300425591671c3548ae33e8e0724da0ee23b4c7cd11762dcc92b83750cfa1da460d83551c0e49241dc47698f9a2d8c874865116e6495c3b4926f24562f8a937c4c70cfe133c600822d0ac9) (q (ReplayFast.packedGroup 6 0x1b34628d21f01911b06170867b04de0ddc1bf8a0087170ba41018dcf0ba608146ef82e101b6019c33d838b04e216342fd8df10b3637922e9c0d3046608e41588dd28717019c1748203040a377c0ff8dc31b9e07e46e380e918a2022c17086330c4e0d340f280db0cf61c2438087850f7a1b3438d838b25320eec17d92570bfa174c2fb8df08717080c17481f91b8e03a40ff8dc30116373c1028ddf05c2079403387090f0a1b3406487050f5e1ccc38986c101b618bc313867b2396374c11c835f07160aa42f0929da36e37c28e5c1ff0406370c04581f91b8e03a406982ad25060acc95c8d5a98a3022c17081e501b6034c33e91cb0e121c143c287af0d9a1ccc064838906be374c1588037086e379c38ac4591bd50ba60f2806705d2314496192c505c20c9414792c7259a03840fc8715253a358c38292830f5e38a43998720a59b0794602c32518094b2e2318e3a8e2b4b1c1ba81f907761c52964c2b305594b1e0ff8d9ea58b0ba43e052c385d24b0c3e0c1f9040a38d23d2c7c10f4a186a961c3a318a20ba40ff87151b3d4a6e33d89e713bf0dec4ef471581160c9417081e5019e019c0fc92290dbe1e743838715253a0a2c1438e2d25360c14960c23906be4afe15982a2a5631ebc36e92289b3f07e46fa4c5185d207e47124b958cfa19ec5ca837706fe2ff25b6c67d0cf62db4628838317610ba610282e88d630acc562437980ce0a1c020807685d30ba407481ff03ca019c1bc86b1257e367c7058ea7021a48a46c986d9036a06e43de8d790d5a01e456980411cb5367e0f283790d6203a4602c2e125611ac61bc81ff05d203a40f280671bfa39e408692290d62364c36e8d6b036a06dc3d78d9f0e662b146028e7105ba1c861af838886f307fc17483791bfa39e40dd8720980b0acc0339283058a39cc72582d70522010417a80770d3e1c7a390c6b11ad607fc6fe82e901d207940698067041611c437b838106be1e74738872105620ab4941823d056639cc725829105e91ac60ff8dfd01160ba407481e501a6019c0dc820b08e21bdc1af879d1ce21afc15682b3007a0272238c10d0116264c0ce4379840e07fc07481e500ce19fc33e867b064a382c0868379036a07740ef8c05041601641dd86f50dee1ebc3ce86b10dba1d840a084b10a96155c03c80cf01a601040218e5b1dae0b1c05b83090872111c2fe8edd08e23b6a1bcc1ff064a382c045925301d204e40f280cf01a6019c76e9295007600f402080431af2396c76b80b3016a2b4c159844725323b6c14582d508b24512174c0e9027207fc0f280cf01a6019c33d83a305d20c841cd8379064a382c0458c0524a63b7494a803b007a01040218d791cb63b5c05a8ad3088e4a6476d828b05aa116495ad1a100fd4a560ff8e0b021a022c07480db01a6019c33e80790d5a1ef434a8019077e10dc76d83c51db1494e06982330472494a602c0e903ca06d494a820d0dea1ebc3588c04a52b07fc33d832107360c94705810d03ca019c33e85570a9612c40a086d90f7a1ab4602c67f040e07fc0ef81b50cf60c841cd83251c1604e4074806700f201fc020828b252a4a624c9c67d0cf61ba437387af0f7e1b74379921902810de61d1867b05d20c841cd80e9040e07fc0f280670cfe37f473c808b021a0ddc1bf8e7706f206d40ee819d026605e437486e717d23a1c3d787bf0dba1bcc0a084c904190de60ff8dfd040e19fc33d898d036e08246cf8c0502f21592174c3a301d207fc0f2806706f2264c6fe808b24521b6436f87bd0f3a1ae435686cb256a03241748e4b257b010414a807685d303a406780d300ce0ba403b803b007a35ac56980b31ce60b1491c42e983fe37f404583a301d2033c1748e7315a60c146b582b3257300f495c52b581b618bc313867b24263a248dbc5a70bf5264e07481ff03ca4afc4c98e03236e37e49318e0105b64ac6147915aa36f03a40ff81e501b6019c33d8287046a456c8db82e30f0a387438492bc9327079495f899301d2019c04592290db21b7c3de879d0d5a1b2c38392b11ae24ad401e828700ed4afe074828b05aa456a958c06703ca48a436f879d0e0e1b643de86ad01d2036c33d92b1051e456c03b82e3000e010495b92bd84e64aee2c685faa57306e404e52b79d42498c73752b180ce079491486df0f3a1c5438386cb011603a406d80cf0cf608e416d80c904ee163418285fb05660a9415185df06be0814771499383ca019c4c992290db21b7c3de879d0d5a1c1c14792b0a56b079406d867b1ca608e416d80c904ee2a942c692b38bf63ae21bcc3a3040e07fc33f81df06f2264c045867f040e07fc0ef806703ca264c91486d90f7a1ab436f879d0e0e4ac4143828b0dba1ebc374810d036a067494a8e53053608149365295a506259c7278205252a396a958c0e903ca036c033867b22b601dc16a82db05c6001c0208e5304e64a0c2c685fb1d41264e07481ff03ca264c8ad82d505b6380c9418e00932707fc1458287132548661068e7b896248624c9c9931c050de633f820703fe077c0da80e90272079406d80d300ce19f46fe808b021a48a436c86df0dba1ef43ce87af0d5a1b2c374819d033e0de47408433088e39ec021807886f3022c0f286330c4e08141a68e7916e60de420e80c8a55f0b741698ea6a55b00f401f8d6b2352367a955c2e51d41) (ReplayFast.packedGroup 6 0x64c95186b103ca019c0cd82050f8211c46ef419b83f20654399419383261ac48eb858503fe0ba493491ab03ca019c0cd92bd25461ac42ec81ff05d249a48d581e50d8e1efc373819f021a470c6ef419b83261ac48eb858503fe0ba493491ab03ca019c0cd9219257b032410292b19d220b7c77152198d62079433e867b0d8a1b243de87af0de21b7410287c1258a486496952a38d6204e410092c4a35b07fc17492692356475c0f280670d6216147718e9105be032406d80d701a619f48d64193832607e4399c205036a1ac48eb85850bb207fc1749269235607940338e911dc638d416f81b7037203246d68d790d8e2b4c56287bf1cb60acc34c87110e651ac68eb858503fe0ba493491ab03ca019c94a80c9251a07e4358528da3ae161417480db01ae034c33e92b1235b4a3421b46b183fe0ba493491ab23ae07940338585252a032436487af0dba1b143de86f10d624a8c35881ff05d249a48d591d703ca019c2c2929501921b1c3df87110dce0d7c8d6819ca5474a8c7144d9b887210ca358c6b103fe0ba493491ab23ae07940338585252a032436387bf0e221b9c6cd835f034646b600a801305460acc9674d9b836a07fc17492692356475c0f280670b0a4a5406486c50f7a1ab42ec8e29037235b456992bd1c9d1ac60da81ff05d249a48d591d703ca019c2c2929501921b1c3df87110bb20b9c0cb91ad25a24b5400380411b36393c6b386b105454b560ff82e924d246ac8eb81e500ce161494a872ca57f08dc95f52d380ce0502968c1b91c52388411b82bb054546b617480d70c5e189c11d91aca59f07fc17492692356475c0f280670b0a4a5406486cb0f3a1cd436487af0e96176406780d708064b362c692b985020c1419083a307114ace010827ca5630ba493481ff255706bc952d2471c3910962e18424a54707fc17492691c02079403382031ba648a4238929d86ee082a94ac2dd25554a3636487af0e960efc01b8067253e100a943c32104f5475e2c28ee988c6116c78145858bb20ba493481ff03ca036c069806700ea19fc30f867d0c5e475c22f845b1d36385c77d81f9040a080c21984371c863b746f583c706be103c2c28ee908aa11c45e581b50afe2b4c73451d783f24a3403380d301b60794174926903fe46ac33d85fb0b1a475c94385f70bfa38a472182dd08e603242ab86cf0ea24a52946c06701a6036c0f282e924d207fc8d5867b0bf616348eb92870bee17f433e928d08e6155c94a874b0e9a1ebc3ce86c90dbe032416e8e010406152c6e984b1021a050294ac0670cfa19ec20284b10a954a368eb85d901b619ec2fd858d03fe0ba493491ab03ca019c74d8e1704060d7c16e8deb141a0a542388e69036a06e45698d86a50f19f43af87650f5e1ce43a586cf080603241df83c505ba10dc74c51d78bb20ba40ff91d71c16453470351d78f82036c33d85f70bfa17ec2c681e500ce19f410292c51dba04348eb84030e8e1d343de879d0eb61b7c2398e7b0281475e00480172529470e8a68dda98b71a7c3af45d98bb2316c1028ea698b7176406d867b18b62a9491e8eb898b7176462d8eac98bb170c15482a700260dcc0ce441f85ba0d7c00a80170346107c1544c5b83fe0ba493491ab0bb23a2c16e81e500ce032436487af0e96036c069867d18b6100c1df83c5250d316e06d867b0b1a164c95945d981b619ec91e85d8941b019c8eb45d98bb21f0462e82e924d208bc93985d903fe46ac0f280670cf6470c50680c903f21b246fa8e2907761ebc1af8bbf17721d2c2e18c5aa4b301041488076a38707e47234c5d8bb20e943e04c5b941a036c06980670cfa17740fc8e3f086e38ec1df8402941b07e4965473385d249a474881ff2356036c06980670cfa010411b8019054a0efc2e192588bb30ba406d867b0c1e17dc1178c5b0bb20ea43008ee28bb3183c17480db0cf617dc11782070776316c506926924e607fc62e85d91c3a3a8495c82cb04760ba493481ff251238740f280d700ce09ec76a832106660e246f892b10e6517660ff82e924d246ac0f280db01ae034c033867d0bb2451414891c304f64a9492b80370476170c94651c383fe0ba493491ab03ca019c2ec80c90d961e7439a86c50f7a1bc433e8321071a0e242e7870f189a065c1054c5d83fe0ba493491ab03ca019c7058ee30bb2032494e91448bb319ec2e885d918b9283606d867b0bee0bc417791c3141a3b8a8e1c2ef05e227a417782f101b619ec2fb81ff05d249a4506928898b7081c17480db0cf6183c2fb822f077649a40ff867d2546470c6308c4f1776316c14f8e011d22066c0cb83830406364c6e951c3a4d20ea417691c31d214a8e174926901b619ec30785f7045e49cc10383bb03fe079403392a3235619ec8d98c611776316c2f092891dc54a8e1d48ee3243e0ea40ff8e0b05d249a48d581e500ce450c064929d85221b2472d929d0f5e4a8c6ef86dd064248a2963d1b11dee117c77f52c58406377a961c6c501914ae61d4835f15054a7672d8ebd06664a8a939d2af05ae3a428e5d1ab1c0208e41c55129a2520b8c1728e78a2533a241708ee28d83166c741438ba25209c2174c2e90406373c147838a8ba718bc313927287170ba41018dcf040a377c0fc8dc70c4e036c317867b07164a742e981ff1b86022c17080e903ca019c36087090f0a)))) (q (q (ReplayFast.packedGroup 6 0x48f477b52f38e6619f433d8193056e11942a8846308b63c0c982923c8e6719f433d8193056e11942a885570aaa12c404b8437077e10cc21c873305ba07bc045806701921b1436487bd0f5e1d6c3a592f308da3bca982c0970cfa10dc1e3802b0866037407c90eea5e7019c20042b7856e4bcc77782b725e64bd2977c3a9177146de31786270cf646da966c07f22be084215bc73305ba07bc045806701921b1c3df86e70e220adc9668c5d1ddd4b3615b873305ba022c0f7806701921b143de875b23623bdc958c67d0cf6064c2a885570cf63bcc2fb85fd08e548760f7808b25dd46c62348ef6856f1ccc16e808b03de019c06486c90f5e1d2c36387bf06be064c33e867b056e155425884010e221b9c0458015002e06742c2c37305450ade39982dd011607bc03380c90d8e1efc37387112362317495880730d921ebc3a5835f243a0a8c1598585056e3ac22c2c0d100e6022c0f7806701921b2c3ce87350d921ebc3a586c50f7a1ab42c292cd254516160338584a56346c439982dd011607bc03380c90d8e1efc38886e718ba3a048fd8239256131761af82dd03de022c62e51b18e660b7404581ef00ce032436287bd0eb6064c33e867b260a46c477f84690bee15442fe8efb2567155c23951b180e61ccc16e808b03de019c06486c90f5e1d2c36387bf0e221b9c36287bd0eb60d7c0c9867d0cf6107c8d892a91dd210042c68439083610f425892b311760a9c2aa82b301a211a405b8d8ca60b18bc313867b260a3bfc23491b6a60b1ccc16e808b03de019c06486c90f5e1d2c36387bf0e221b9c36287bd0eb60d7c20f91b10326019c33e867b1dd2100420d84b10552155411c84691d1146c60c980670cfa19ec8cb85550962101c2c685fb1e05465e2348f029dd3019c33e867b080239ec2364733a32e46c498291d71dd21cca982ce9708b63a6a946c3a9131d46c633e8465012e10dc01b82b10cfa19ec0c984650aa2155c04b8437077e10cc21c8e97260a1d1c3de875b08da3a6a8cbd1972362465c17281ef0116019c06486c50d921b2c3de87af0f3a1d6c3a58735251a49a474c8e97071b49a4033867d0cf60f14982838d1d363a2c30184731cf61002982c19300ce19f433d93038aaa12c4200438d878a49a403982e500ce19f433d80d11d364aa4200858d0962152c2ab828108e60c842fe85d506160e8c1c6528da32e0b940f792ff032a4a340f7808b1cfe0b9403380c9012a1b143de871b0d5a3ab4145930305660abc11e83791cc14c0e17282f70c063bca946c2e5011607bc03380c90d921ebc38286c50f7a1ab492c8e8123f63ac41458271000e01da92cc08b00ce032420c8e73012a1b143de86ad00ce0ac411e92591c95106604a806701921b243d7874b0b364aa41588eb504664a320cac0950116019c064926325060ab415882b30466065420c8eee9acf03fc2b244198d8e1efc34c86c50f7a1ae404580671cc235fc0208418832b022c03380c90d8e1efc34c86c50f7a1ae46b3804126023a046b583c503294c06033859b050e0e2a6b3c6c70f7e1a6436287bd0d72022c0338e651ace0f1401e8195832a027297fc2e5011607bc03380c90d921ebc3a58e991ce23a5c8e1c59b25523a6a8cbd1c31dfe1ac47508095232e3a241ba912903de022c03380c90d8a1ef435692fd1d72473e145809500ce01ec01e80411b1a473c73752fd8d8a1ef43568ea1012a465c7448379256d470e0f7808b032619f433d84690aa2155c97892690bee3a5c97b85fd23861d1c3de875b08e63a6a97dc28b25f30c948ad52f7a5e63bbc97ac4591de54bce22f845b1df54aee16b82e11ce5470e33e867b032611a42aa84b100ce470c1e292bb080d4bc633d84690c5e189c8db52ef821a0c949084c218cf6180c3058c210bba3062976c59318214bae2d592e98b36304220cd2bd013a10640cac19500314b9e76e92e5a29a3b32971c5931cfd4b8607480eb01da3b7475a92dfa2f2390a34bc6971ced4b7676c92db873a4b661d68ec4a5af064c33d92cf9cf24b3c1ce52d586420e82968c3c701f21152967c3ad1ced3b8e1318ee29ddb019c7448eb91dda0a2c021807aa57f181c18552bd807a0282881c28b05f6440c8a452b1851e0e2a954c45900ce0f1420152a380ce100a950c0eb01c235c294fc75b08dd4a36145838a957744441d68abaa493001403c521d80ce08cc00b823908064a7c7405219856a48c28ebc095056200dc33e8467086d470e0338e991df602548cb80ed05623a0411e82e11cca032414380410d921a7c03d419383f2064a899d2691d35064e954819285d308ec1639132832707fc0c98e1103f20ba24c9c35f03451616004807883373b641af819a85d30ba40c982051b6649a474b89931db20d7c2c251ada29a3a3a8b0d2691d1d2b1636780c89327080c102819303fe0ba493491ab03ca019c71d8de5158a04344c94db39b660b7476c4db3a4d23a5a562cde51d2e3b6408692488e67487477b46b188b23c0a2ecc7af0d3916160da81930bb207fc17492692356019c71d8e970372066c6bf871315a61ebc950916088e34a54958419b836a38ec0db81b91b6635fc5698ac5257e39820c9c1ff05d249a48d581e500ce16148eb81931c3a380494682df0191064e358858505d249a433e819303362fdc1028e911dc646b42e18eda8337) (ReplayFast.packedGroup 6 0x166c9318a0d25520a1c732524986be49240d152e180ce032436287bd0d5a01ec003838aa5bf025415692dd86020372960c42508423a4421e92831af13b9617080d101aa022c21c843b087a3b946bf928300ba3a5c96080b6a5b307bc04580670012107c03d8e97050e498c7304c21884a10f452ece71250635aa367c401080a0efc1e292d523f63bfa216cd7925063a4215bc0671841065615b92e1032a10b47794195885a065415b86cf23c64b641178a5ca5b30adc0ca867d0cf6064c2aa842d0d9e478c771845d24d212c40458a5d074245e4190833d1ace48ee74b8de505be48ea8f1c1930cf617dc76c839d25b2183a367c42d0326065415b86cf1dc629748ec8a5b8c1618bc313867b1cfe3ab42d5828b0c06296a8ecc67d0cf615442aa867f0c66189c8bc839d074215941d684bf0691297621682b71db1176e06491bb028110b60ca82b70bb610b452e9241045e3b72610c0790012100252ec42d0bb6065415b808b00ce1b3c77184630d822f6c3a587af0d9203240cc86270c5e16ac741860b0b36470a367c195236d10b62ed867d0cf6064c0ca85510aae155425882b70116019c22d842d24d24394771822f1d223a9c16f860308e61d7c3b287af0e721d2c367840501920664610442d88b6176c33e867b032606542a885570aaa12c415b808b00ce29747718bdb23b2066406492cf08594766313862f0b5647648f14a5d80ce43922edc2b714ba176c9734d67831e19ec0f392231c6a0cf41d045db94ba064c33e867b032a154498292690aae155425882b70116019c22d90e51dc6176c76d8e9922f20e8416f8e3f06420cf40f3923b1bcd176e15b8067032a19f433d81930aaa12c42a8855714ba4394771845b011619fc1e284010e8e1d2c3de87af0eb61b24239846d087a106c2ed80c9033222ec5e7930d09b6359a2edd2690cf60b7c2ed8d6d124e03e498650e588b619ec2fb85fb0bfa29862c690e494bb065415b808b00ce46dc771846314ba2984360874b0f5e1b2406481e725ae4b7c71a52d7a2f23b72360c4630cfa19ec0c985550962019c36083bf078a4b548fd8404a5ab19f492cc097086d29861718e828d83118c33e867b0326155425880670d82101a52ec2b7032a46dc77184630cfa19ec0c985510aae1554258808b00ce29842168a5d0b36496473c82df22f203240f38e2494bb019c0ca867d0cf6064c2aa84b10aa2155c15b91b71dc6298421684630c4e18bc2d5808b14ba478a92cc67d23f6166c04b84371ce200dc15851e388c6478c872c40521ca11ca216c4630cfa1b1436487bd0f5e1d6c3a5846d0802101421c83bf085a47ea530c2b7032a46dc77184630c4e18bc2d5867d0cf6064c2a885570aaa12c40458067078a10043a3874b0f7a1ebc3ad86c908e611b420d8a5514bb066406482e325ad29562fe867b183a17548e14195856e18bc313867b08d23b8c0ca8ed91de62954756860b045e180c73f85ab0516296e52b8a5d0bba298252ac1930cf60adc96e8195856e11a4771862f0c4e19ec0ca8edd24b23ad4305822f1d0616ac2cd828b14aa295c2e78a5aa4b3064c33d82b7032a3b741ce83ad1d99065615b84691dc611940ca92590c164b541178edb1d4e170c301835d18314b5623492590c160adc771819505be119422b808b031e019c31786270cf616ac68185c3259e03240cc91c3183a175460c4d038326019c7588e8123f60a2c68152cf8d921ebc3a586c50f7a1d6c033867d0cf60f1495484010b3612c4739854b0c064aca92cc2b708ca49649678edb229a3b22967d2cf056e11a477181950cf6170c60e92d5182217543038c18a5ab18bc31385a0a59f0d740ca5259856e065423281930cf649649678edb073a0eb476452cf88d2189c31785ab056e3b8c0c9867b0b8630442cd92cea4b30adc2348ee3032a0b7c23284570116064c033867b0332032436487af0e961c1496b82390b364aa413b92d51db5065623482b7032a4964934822f1d21496623481950c160adc771846508ae03540c7862f0c4e16ac5eb82ad056646b40cc91c323b3166c6108e72a387478c60951ad97b6022c03392591d623a04145860322852f6e16c82e31ce52f5e03380751d1639c4145859b23b1065615b819524d246b47484195856e11a4771846508ae0354045819300ce18bc31385ab261e2f5c5ea819525063a44738917905c6470c35086a4832b0adc6bc819522f2079c6b14bd58cfe026421e845117a92f5e33d8e9923f63b6c15691e3073a0bfc6094bd58cf62f5c5ed85dd17a94c3e15b84570116064c33d8199032e4c3c975819525063a441ce83ad1d1d065615b84691dc6119422b8d6d032a35aa987c2b708d23b8c23284571d323a040cac2e303294bae01e83c5087a027c35e86bb0f5e1efc3a5875d1dd10ade15b80ed25d63bca985c5c316c54bae15b80e901c203b46c3809101d63ad4984835f01be064c03a867d0c5e189c33d92eb0aa24c348db930b1e0616ac2198e431d06111c2b1859b081a2f32986c07301b94bae23292eaa61746dc399cefb1e06170c39953099b0e4a0c74d52f39d424a0c6c652eb856e03b407080eb017a019c8cb8efb1d6a361c1e292831d3631743df87490b26100a62ec6e70e223172399c62f0c4e4bac74142b7832619f433d82b708ca154439992f3260a3bcc983c67b08ba)) (q (ReplayFast.packedGroup 6 0x1b1c3de87bf0eb61d546818ee31d22180c212890508de366c76d4d0397ae1b3c93484710116019c06486c70f7e1c4437386c50f7a1d6c35681950322182c67786c1032635d41af8d029aeb19f433d8ea10c06465423946cf83222f5c30586c1032a022c033862f0c4e44a42d586cf019207bc7718d671d4d1b3e0c9867d0cf61b243d7874b23221b3a6b3c60317e92f5e87286c18322065433e86c124d211a4117860b19de2f5c0f78ee31d2211943018edb0b8633b25ebc19503221b049348469045e182c67784710116019c06486c50d8e1b243de87bf0f5e1ab437387110e962f5c1ae8d03832a022c033867d03462fe4002801300f60bbc1514cef8cfa19ec9368eb917ee2ff4674c5cf17f12f5e305867d0cf63a2c750860319de33b42ee92a908ca3a62360c191032a063c33e862f0c4e11a430585ab17b62f5c0f78ee317ea180c7538e730d82166c2328ce70b86340a5fac67d0cf633bc67685dd19d11b060338e731ca61b042cd82870d452f5e0c8846917b6022c0c980670cf603245eb86c90f5e1c145fa83a101520c8490d869697eb06442348bdb17ae0a6c04580670192189c31785ab0c1606545fa8d671cf23a24232835f259e47ec8e14bf58c4e18bc2d5867d1ce649b475c859b17e9359e045806701921b1c3df86e70d8a1ef43568195031e0a2c970807b0b360014771928903452f6e8948bdb01512f5e0c880d5031e11a45eb82ad056208f416882b3006e022c03380c90d8a1ef4356875b1ace35d48d691cf1d1135d633e84350872111c23786031dd92f5e313862f0b56182c5eb8ea09acf39cc7298eb9046a4c0263ec0d505620ab411982b3231d31e691c82db1ce51b060c9867b07420c8406a8e731ca60a1c8e0438d86be27ca0c8c19303220e34779838d08ae117c2c2c67d0cf63bec9828550871b115c33e867b08b611642a893051ddd0646360819303220e340f792d71acd0e360c886c125ca06443609269032a019c0458edd0b0a3a6a0c8c6c100e6065404581930cfa35d41c681ef1ace45e407f80dd0122025c4528ed91af23b6c0c892ea871b35d436092690116064c33e867b071a0dd41d08321067a31e48f182630aaa12c491d4c79871a1b040c9867b07420cf46ba81950116019c33e86270c624584872826305be15542a880c9098a155c36284db0f7a31e49888c7c871b35d4360808b00ce0e346d980c90d8a1ef43ad92b11db249a40ca81930cfa19ec2a88ef7260a3a5c1af8bf71327170c777438d9aea1b0493481950116064c033867d0cf6439423880c90d8e1efc3aa838d1d223b8c2128551260a3b6a1c6c6c90f5e1d2c36387bf0dce1b040ca808b0326019c33e867b0aaa1544258930508020e3400a8992a1cb064c033867d0cf615542a884b10aae43926bac6c11aea45347628d750d82064c33d83a1067a0c841ce83a306ea45e46b381950116019c33e846904c611948b082df01921b1436386c90f7a1efc3d786f10eaa1d2c36e91d90962152c2ab8425042238fa212c3c5084947662008015078a051c6f351618d8245348b04d759aea3b64360926908d235d40ca867d0cf63bdc74b835f17ee2ff42e7860717f135d623486c1032a022c0c9806723b207bc0f68ee31bbe119476d83c525821d5c3d7874b1ae94766360926908d211c40ca808b00ce032436387bf0eaa476477184651db60f1496051d98d8249a423484710116019c06486cb0f3a1cd436487af0e961b1c3df87110dce0344039819523b20d7c0d1801500264a8c151858d05664ae28ecc465071b1b2c3ce87350d921ebc3a586c50f7a1d6c93492fd071a3a626bacebd00e60ccc13d8281006616340ac84b1080916161af82dd01921b1c3df86e70e2206840d180130b091b060c986c11aea115c8ec4d759aea1b040c991d89aeb35d436081930cf64b6a973c1930cf60e741d691791c6135d636081930cf60e741d691791aea079c7184d7588d21b0413181930cf60e741d68e77032619ec36083a106420e741d683a322f2022c03382e30b3603248dc86c5050e1ef47188e570de235d410551b9a3720322610c2db22911b066108edd18421b0422b91b719d73bcc2318f028d83308467581ef0116019c8db912901921b243d7874b1e061b047794ceb832a19f431786270cf603542348465232e3bcc7418efb0b56166c6738bf519d6170c1bd85cf25fe312c6748ee585fe0ab2610cee5184239e40ca81930cfa19ec97385550aa246dc25885571dc63b6433e862f0c4e19ec367859b0b561d1c6758ce70f7a4c462e7930f8eb611ca973c195011611a42328ed91dc63b6c2cd83c525524b043a492d98f7e1d52610cc211dcb115c22d845d236e3bda610cc21236e44a47725249812a0372772c67d0cf6064c2aa84b1236e022c0f7806701921b243d7874b0d9e1b1c3df87550e221b9c36287bd0eb61ab42a885571cfe3bdc23684391dca3bbc774c09708653b960ca808b25b210f42128d7f25063a5a367c0670d9d30860f781950116019c23484652252032436286c70d921ef43df87af0eb61d543a58ee51cfe3a0474483c518423ba2772c08b03de019c06486c70f7e1d5438886e70d8a1ef4356846908ca06549248eef1dca4b642105249811607bc03380c90d8e1efc37386c50f7a1ab40ca9249011607bc03380c90d921ebc3a592fd25fe) (q (ReplayFast.packedGroup 6 0x3ab2352cd9b225206541c28d8d04d218cc313834d0d4a1c1c396c4610d611c1e92682b3011e19f404981930366040c8b581b51b4609a403380c90d8a1b243de87af0d721ab436e8cef0e0e1cb4956809d1ad601dc16292348e5b023c03380c90d921ebc38286c50f7a1c6c35c82b3015206bc14582f7228a17345ca838b04ea106c0038235064a02846e582c51ab51c1e0338dd719d239ca352c67d0126064c0d9810304d2364c38343859b36065405481af070a49a468182691b4610646758d030cfa024c0c981b302224a5496380670d4a1cb474c46a58cfa024c0c981b3020609a494a80a9035e019c33d808f0bc6032436487af0dba464c94a8067011e032436287bd0de21ab405481af0cfa024c0c981b3022245ac0da88a30d4a4bac2e18ce714b70ea410545e394b637c220cceb11d16170c75c43859b360654894838504d210646d985e3114510660ca8d9b22520e1433e8093032606cc08180330c4e09a46d1867b0c6235d41588bf6870b189c31785ab258e02a433d8e1d1a06380c7098dfd0b3610643058e172386180c1c28d088833023c0548e0301d61062776d2fb1bc9394e74092fb1bcd36ce0c9867d0c4e19ec31881f103d6371c2aa85510ac613126d1c19301d203ac8df92a09aeb15546ba85509b3711a40ca924096db4abc9398e8a8d4b2a940338da3007e01e20cac0a9035e064c33e8b6d032a382c7718093036600d435285c31acf43e476d46a58d4a06565b681930cfe19f40ca8d6724d22f5c6818097086610dc968930c9acf359c0ca819317ae3632383c0671be23a8474481f1064a33bc36f879d0e0e0a3c8a44d938cfa024c0c981b3020609a405481af00ce023c23085c31ce2374c192813f0dbe1e7436580c901d2038471491991ad936360548e109acf2db489481950152064c033867d0cf615542588d67012e10dc01b8035077e44dc70e8dfd23ea118c203874f0f0a1c2415880a900ce380414791c89acf065433e867b03261554258855116da44a431386311ace09a46bac4df0989359e96380a900ce38746fe8e131a06166c1e29263080e37e43a78235050e1e14384827097af19fc33e8bd69a0702a495549939ba6364c7144195832a228e06a80a9035e064c33e919708ca385c77d81b30b8600cc1588e9a832b065406a80a9035e46c4232899311452fde22b80a9035e019c5fb808d01921b243d786dd19de170c7408ce91bcd33be0338df119d23a225fbc45701aa019c3678e711ba6023c19280c9237648220cac0d901aa2db405481af032619f45fb8269036600cc08882b1252a178c13e858d08ca33ac076845701aa019c0ca86cf0e5b36dc046803f0e59178e06a867d032606cc01982b1020609a405481af0c66189c1a684650bc633ae0f88df11bce296e2e18dd28bc74a540768457015206bc03385e318fa023406486c90f5e1b7452d80670b3637c4674c325027d178e313862f0b5603b422b80d500ce19ec0ca8eff1d021b3c6f38239011a178a673ce47233236322f1c3250bc62e7a63ecea10b3639c25fbc0a9035e38745fb926918f92fde0548e1d05ca03b422b81af1bfa166c5fb8c7d88ca491a5fbc0a900ce498c9418df91abe0a1c8ee4bf585c239c25b6c0a9032619fc33e846916da385c5ebc09322d606cc013811114c3298406e4b6d88d202a40c9867f0cfa2db49788e11012645ac0d9930d022229825b6caa508d24392552c0a9032603a407080ed1c86361c8cc8e1694c303e407f81e294871004520d17f0d591a9605481930cfa382c74880930d49228e05481930cfa38443528e968d9f02a40c9867d1c263a64352d1c503650656033808f0d4a4aa2054c0a901d603b475a8195015203a497345859cf23b8c33e862f0c4e16ac76c859b19cd06560c98195015203ac07080ed0d9e19f475a8edd1e064c241af8bf70b863bec23285848d9f02a407680e101d6037c0ca81930cfa3ad476e8d8726120d7c04888a321e91a5e033910283232e545b640a98d9e06440548cea884b2a9475c438d88ae49020c8c191032a1a5c1c686cf04c608bc212867d0c5e189c33d8a45148617742d58a408eab019c1458c7c871b02a476e838d0eaa02a40c8819506be19ec33e8bfd17ee182c6748f02871b0e3493480a91d351d5605487550116019c34b8191071a49a493980c90d8e1efc38886e722663b740548191032a022c33e835f114a068c0d08013020e06d415182b305720ad46dd8d871cd2490402f80d10165296e90b8e888eab07bc76e438d8eaa1a5c05481950cfa3a0c1c68edc8eab1a5c0548e831d363b74170809505620ab40f7823305662f5a34bc0a903223ad2054c1910152115c22d9306871b0a2c1c6442585161a5a054c42503221b3c3aa822f14b602a23aac755084a298476c926903221b3c3058425032a19f477b8e970c060d7c5fc4a618eaa0644367860b084a06545304bd78116019c06486c90f5e1c140ca828b228a09bc1908b9494c318bc3138ef70b56359a3aac191084a3ab2367c191247d1b0623485f6884b06440ca867d0c5e189c33d8bd70c16109411780a90b56359c5fa8e730b3647ac673442583222f5c30586c1032a064c033867d0cf61b3c9348cef084a07bc77185550aa2180c6b384b10aae2982212cbd70d9e49a423881950322182c67786c10116019c33e80c90d8a) (ReplayFast.packedGroup 6 0x2a41508e791db23b8c2cd85c30b0a30440cb91e113590a861af82a108671ccc77942a186be189c31785ab239a115c15085c318ba30443df86c7019203c4712859b1c750a8622b80d11d12391c11c80f101921b1c3df86e70e220a8c1598ac7033a041c0ae8dbe853b03c493d8c5c845f01ec31786271a5a34f46a38d5306be170c2d592e91a8906be77d80f11c7d065676e80f11c69064e03d8d2501e2352a060c07b1a62058c97891ab1c523a6475084611ce201ac05480c1019203c474d40c19d421184738806b0d921ebc3a58e97078a31f420140a981520b7416d8e7881532fd4748407b8cf6064c03d829d01520e8419e80c1032a45e4911846517ad065606080a90a9e01ea060c0a900f6065411781930182024c039916b0cf60e741d0832f077a088c87a4195818201ec05481930cf60e8419e926922f22f5c219846904c5030603d80a9032619ec1d0833d24d20a749118d0322f248fa054c1930cfa030404b87070182025c0ca829d0172030c03d80a9032619f433d8dfd1c0606bc700839d07420ac41d18321006e1d5421b41af832a02a47018dfd05160304708829d018a02e4061807b00ce06bc13191f50d4647220d7c29d0172030c03d81930cf6119c1ce83a10bee0e8c19085fd0d2d03060c9867d0182024c0d98033056219f40608093032606cc00f803304d2065403d80a9035e0a841318419086646648c1923104be45ba2e8c79d0dad10ce14e80a9035e1a842e192268543065491f40c1832a0a7405c80c300f602a40c980670cf637f4701828b018202548a382b105660e741d0823322ad030614580a91c260a7405c80c300f6064c33d8d031c020e741d083a306421a5c06085fd0e1217cc3c2858d0e9e385c9548e10853b01ec14e8aa5054210cc2a7c701045d10ce03d829d154a0a840c9867b07420cf4190839d074649a404b867d22f210cc8b581b30a9e2f5c0da810308ce264c16f82628867064c03d8aa50ba20a8614e8097032619f40ca82a1036600d421b845708ce2f6c5fb42a1853a065403d80a900ce18bc3138dfd1c22380c14582d50d4a098c2d584630b36472c40f9150853b2a9403d8433032619ec1d0832f073a49a42ef829d22d60a84367c21f07790a8614e819300f619ec1d0807522f237ba14ec07b032619ec1ce80a9035e340c70082d305420a7470184690bee2aec17f88328bbf01ec21981930cf60e84197839d00e6019c33e85df012645ac0d981030a9e0ef411180dd08ae22e4064808d011e1b3a45cc07b032619ec1d0832100ce1b243d786dd027e01ec0c9867b07420cbc05492608a9f19f404981930366040c019916b036a01ec33d83a1067a0c841ce83a324d201cc033917917ae264c0688457011a45c4064854f1b8d177e03d84330326174633d83a1065e02a4703443380f618cc31384330ba209a46d19203252e0eb41a445d181d603a403d80a9117237d2219c07b032619f431986270cf610cc1ce83a107460c842e8809304d245ac0d991fd069206d40198103075a0ac463c89928ba301ec0c9867b073a02a46fe82d51742380a219c1930cfa10cc04981b300660ac4673819500f602a40d7806700ea19ec67482630832118c23092130bbe17442f08e970516280414f910499d3339c22b81952481339e2198bf78cfa024c0c981b3020600cc8b581b504d201ec033867b073a0e848fe82b107460c844c9808d01921b1436487bd0f5e1bc436e820b027e371a219c1950152380c7098dfd08662e5622c8e1688670a2c0548e13011e01ec0c980670cf603248a886c91c021ebc38291f70741065603d80a9032618cc313867b073a0e841d6925f069101ee05481930cfa01ec7058093036600d46b380a900f606540d784331cf249a474885c3247e3b8a451c0670a9e032234dc45f1db1153e03386c90f5e1b74943813e8867023c054807b24ca382c33e8093032606cc0888dad22d606d40ca8da324863a9c34d86af0f7e1aec21981e91c6a3b748cc8d79087a027a219c19500f63a9c05492651c1619f40498193036604446d68da30d361ab43de86d90d8a0b54047810300ce19ec1c2c0c90282115c8c8407b832a02a40c980670cfa19ec1c2809700f649a45b68701114602e406284650aaa4b542198db309620efc21c82691c06384470e84011c2e1d1c2a78a42914719f404b80a90326228c3838e10914719f404b81930e0e228a521c60308dd228e054819300ce19f433d8e0323563874075846301921b243d7874b08ca4b541df93028e03119c920407b8cfa0e140ca80a90326019c33d870101720314232855525aa36cc25883bf078e09a47078e031c2237f4021828b148601ea380c195257602a43808ead1c2239fc07582691dd91c060ca83850cfa025c0c987010e0f06cc01a90f88e034aec35280a900ce38747018dfd23ea118c075828b25c21a8c00782708d4b02a40c9806708ce475c96a8035078e44dc7078e031c2237f4700804301d60a2c03d86ad0f7a1c042cb91c8870b02a40d78d9b0d4a49a4681826919d60e147778d9b0d4a49a4681867d0126064c0d98111032a368c05481af08324a541c28067011e1c1c39680c88e0f02a40d792690e0e170c74b47078d8a1ef435680671b7e00fc14b80768d4b0e146c682690d4a07c46f246a5832a366c1c291291b1a368c13486a51ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x39ba212d2bb03de022c73984251d7201ac75a8ead0bb20f142cd91d2886702548c082ac855303041dd829b257607bc045862f0c4e177c30591cd0b561c041af84330e0e1b1c3df8711055208e462e8e8885530aa42e18e47075218145dd47019d4238a474d83a90daf180c50746cd80f6354c6988d250b860d7c97745dfa57619ec20c8e731d1649b475c88b7183a2ee41bf8c5d0f7e1c0c90d8eac8537177c14d438d8d9a351a14dc0c10536025415682b1047a0b441c680f7005243d21c6c0c1053619ec1c680db24790e3604a82ad056208f4168802905664aec0f7808b00f60e3423480dd01ea34d403d8d2d1a4a48148e3806b0752451214dc29b0bbf036c33d85f70182183a14dc07b0536351c2ef86cd82f63b22352c17b076d1a8636580c8854705a41a6429b81820a6c15185df02f639da151c0c105364aec0f7808b0cfa19ec03585df08d2154435086a506be08e438082b30dae0a8c0bd87170f0a1b34766870788b2482a380c0fb0442479236bc17b1d491a96234867d0cf6155425892bb03de022c7458e9b01e61a92350c4690cfa19ec2aa84b100d64aec33f82cd08a21b5c1af86a11d6a361c15c8a911512106c54346a180d607bc04584590e0235c407980c90d921ebc3508d7e8e0311641af80e7087a487454382b902c6375a36bc4690cfa19ec2aa84b1257607bc0458e8b1ada3a6c07286a588b203243648e970f5e1a861e2928a8bbf19fc33e867b08d2137e2a8855509be15922ecc459019203cc0788e2c85374aec0f7808b00f634b46a58d311a6a01ac079845906be08e406486c70d961efc3ce86e70e221cd415182b305720ad468a8d290122016c14d912b01ee34640598107036a067214dc1ef00f619fc33e867b1a4a0ea423485510aaa1c842b28325097e3472060c0c101a6079414d8e0b1c2637f4047806b05c2176421b8e1d24c64a0c15684611bf2357c15980470bbe06640718d9e8bbf10f470b45d981b646da2e9c07b0b0b34f40bd8ebc8a9f170c948442d89ea159214ec67d16c62d6c20d8b548537022c06081e501b647348db92c722520a6c76d8e791dc63b6492983c5053a377c086854f0b863a4421692631cb6011c00c86990f7e1b1c06480e30f81153e3138e7901b646dc7718ed90b3601ec69e862f0b5619fc2c28c11032e26b475e81f9054305d40ee429d82724b1214dc6270182036c8db862f0b56034c319867b05363a0477f91fb0406174a14dc0c101b646dc89486270c5e16ac96391cd01160794069867f0c6617641a681f90bbe0a7414d926325060ab415881df056608cc15086a11cfe373c7128a5d1c960f1408681b9008e038c00c854f01391a861928de51b8e372c6ad859b01c61a5e144838a85430a849718595054319f45b08b93032e25d214ec6270c5e16ac14e82a11cfe39c41af85c325d9177e313862f0b5619fc33e8e891be23bdc192859716c22e4c94481972506077c4ba45d9840603022e9c34d1bce0c945b08b9b173e0d7c1bd85cf1d322dc47728b9c85430c942e9835f1ba50a76150822f86be4c2a060c0c1045e177c70e8dfd1c26382c941867f0c6618bc31385ab1c22166c14e834d1b860c9422886a0853b08bc03d8d2102d2381a117c0c1053608bc21692631cb6011c73c806b0bbe493c76d808b2252025415882331db20f1414e8ddf021a07b400c86990f7e1b1c06480e71db90a7673c85df1dc63b642cd86270c5e16ac03d8d3d01820a6c2168edb250619fc2288edd02ba058c21e81e11b2e2682117c1ef0116177c89480c10c6618bc31385ab0d2e0d3414e8e811bce3bfc8fd8325045d0a7633f928308a2025493182ad05660ac404581ef053a189c31785ab258e4734119829b0bb21a9436b8a5d1d06392c21e80e7008e39dc8f4817b1c491b5e33f84510cf60c946f58d5b1bca10f45ea859b070632aa352d283053619ec35086d714ba1a9474146a18cfa1a845c946d78cf6166c7798d7f0d4b10f45c385dd17151a865cd841b170917660458df11e064bcc95b8ef7021a176214ed2c7239a0a7234bc6270bbe18bc2d592c7239a030404a82b1006600a415682b32506498c14d867f0c66114414e80fd02d203741a2815902ba05ac0b1853503c2365c76a869714ba3a1c7418e250ab2267c21e8ec88d2f3b147188ecd1da2166c2ac89a68bbf03042348095056200a433d92df0bed17661e28047087a039c05080190a9f176435e429d80f6351c03d8d2d1a9634a468a82e1008e10f40738199a3ce0282060c62f0c4e0304978843703de3b6c73c8e911dc6170c2d58ed90b0a166c0cc8c108183189c060807b0c620a7469e8ebd030205ec604429d8c4e4bc431785ab0a9e10dc31980c1069a0d7c14e8e811bce3bfc8fd832516c10a762a792f1086e18cc31380c1069a02a48d5835f053a177c313862f0b56174c74485c316e639dc1d98bb88ba70c946f28df10bc64ba214ec35f258e47342ef85d31d123a0c14e8e248ba70c946f28df10bc6166c2e945df8c4e18bc2d58b6316c2170c74485971ded153e97884370c66189c060834d1d2239c46e98325054318bc3138e970b5631f4117c35b16c1030606092f1086e0a8411781630cfe19f433d85510aaa12fc2b24437a54a1c3a150d2f1018208bc0b180c125e208bc15081691d910a8631392f10c5e46ac060822f0b56) (ReplayFast.packedGroup 6 0x18bc30f84330b0e03fc039867f0c66189c3188163010a0d1c0be816f04f612ac2058471806e0fea219c0730c66189c5538163068d0a9e1af85a300f6351415383c500f6351403682dd01fe49a48d5867b06b60c144b382b31a5208dc9128713084b1ebc3a584030b1a49121adc07b076634e2153c07b1a9603fc33f8d1508a210f444c81f908d24c32150c0c1033601ec9348d3102f63a3a0cdc2a71db603049348e91033648fc77185c31d4e01ec69e867f0cfa182c76e8603183233b40cb8ebd054226c2153c19b07760304934867b054e3ac471f8e9907520d7c5df8bb9247e109477f42ad84760992153c0c103360eec1539269055a0d6c1af843308e219fc33e867b019e034426f4471a4d20eec1ad80730cfe19f4313867b0c62021423885650a9613140b481530a9e3b52238c67d0cf613d4271854a86b7182c7458ea11c523a6c1d4860306b62eea219c67f0cfa014c02891df00ae365c2298981130e106c4bd441f82a21312156c19b247d0a9e934807b1a6a48fc366419b854e066c03d82ad1a790a9e153807b1a8e066c15642a78336030493491ab054e0ab630380fd0cfe19f4313867b0c620c2c1dc816903021594154c4c50a950a9e0f7926908e201ec6a98d3108c2170c1af88b718ba1efc36381930191066e060807300f619ec23485f70bf617f42c6819b1a7a3b6c71a869b1dba065476c80fd00da0f1420187470f7a1d6c239846f0ab210ec77082a91dad066e060867b08d217ec2c685f70bfa49a48d5867d03de066c74c8efb035e3bbc16e806d08b6032436286c90f7a1ebc3ad874b08e639ec202419b83de030433d84690bf616342fb85fd24d246ac1d380fd0b46066c18282b3055a0b741af841f054e10cc7218e3b01ce0f146b1840312ce1d2471087bf046e1c44912443385ba0acc2d1867b0bf6163407880e31de610cc1e28237244a1c643a88402854f0d7c16e82b30b4607bc2fe80c90d8a1b1c3de87bf0eb61b9c38882a7244a004c00382370346106c0cc846f086739a41638d86883f11a4034806d0fa23794101930c855b168c93480731c523a6c74b80f100da0f1420187470f7a1d6c239846f0ab210ec74f8e930553015c2048084833703042d19269235619ec23485f70bf616340f783a70bfa187c31783a307720bfc156858708660d7c20f819b055216ae2d58e4301ce358a2d5c0f101c6361a154c0fd0cfe0aa22d1c45f25e9066e16e81ef0192066c3648e3b0f5e0f145f7441f80da2004455883104a239820cdc2dd01fa07bc03980c90d8a1b1c36486cb0f7a1efc3d7879d0de21b9c388874b0e6a107c390832104f600bc986820b0806066a219d2691c523a6c97b8e9701e201b41e284030e8e1ef43ad84730ab2060474f43a780f634c40c98d4b1a8a0b7422c806d078a4752156c073069e2a9a117c17b1c0d0306060822f1c0e01ec0bd8d20818308bc70980c11c164aec7018df51c1637f45ca808f055a181470b42ad81de07ac03580c90d8a1ef438d828d254d08be11785d305590e9603d817b1a790ab611780c1077638d491f8ee31d4e18bc31386090b4618041d58a0e85530a848f2429b80de0154042422f80f608bc1c6829b018208bc30586330c4e0e9c15482ad08660d141d2919f0cf62eec630838316e910ce117807b241a022c0f780c125760a6c117860b0552118421982ad0b5605ec33d807b0c66189c6a5860302ca0d3468e832516ca0dec5d242ad855a3a9214ec67b053a0dec5c5443381820a6c11783a7055218cc31385df08660d14747854f86be153a219c60b08660aa61548ed4874f4aec0f7808b07460edc1548461074e0ab42d5c17b012a01ec69691a71a9601ac064860310821b1415987bd055e1c6c11e91c705f50e9e1db82a90c160e9c219c17b083301ec6988d4b06be170c56543a78c1618bc313841924da30642d58a54855b01ec0bd8d34855301ec3fa422f8536030495d81ef011618cc313867b07760aa4069822f1d023ac477f8e3f00d60ea40778203069a379c92b832516a62de41af85e10b9e3a6496491b2845f0aa406980c107760a6c319862704060d3411782ad08660b141d38e251c5a371c7108325050a4a6c36b43a7856618cc313834d03224aec0f7808b0cf60e9c1d480ef24ae107435887011b9e01a48d985cf06b62efa380d2570cf601ac8d991450b9e0a145bc83251b951ac67448e6f00d60a148a243a78c66189c1a68e7325320e9c36b422f8c66189c1a683bb25761ac43808e251c52391c6e38325045d1c060c881ef01160ea40779257083a178c03480c90d961e7439a87010b8639c419286d68e0307bc7448ea1064a1c82358c41924da4a42154c0c105364aec0f7808b0cfa19ec1548e811d623bfc71f806b075203bc35884330e02154438186f70f3a1b2c628470188ae1c02358ceb11c7e0ea477f83bb0cf63a641af8bb9177e10962e7860b17750aa606083bb05364aec0f7808b0552109421986b11c4a391c03592cb012a0ab472182b3058a03cc3018e21050a450a36bc35b16a51ac695d83a90d623a2431786270c163a0c2d586d68d6303bc1d481ef01161ac4230870180d6025415682b3058a46d48a282851cd11ac603580ef075207bc045867d0cf61c042a887030dee1e7436586b101911c0e2ab82108e0301ac04a9197055a0acc1629139050a)) (q (ReplayFast.packedGroup 6 0x19ec1d6918681831ef437240a981923b2405480c91d7902a60608269019206440f986330c4e0d1c054867d012606cc0cac027032902a6060818f0c66189c13480c9068e12b405483b7032207cc8cc867f053a11441c6419181923af406080a9019207140c8818f0c66189c1348347095a0edc0cd927500de0656019827a83230304219806f019209a433f8195019e02140d791a90322061a0d7c67f08a10656060843300de032413480930cfe19f48b581b30222078c0c380f5010a0646204844c819302a4060807b019205ec6a38d3d011e07cc8b581cb036a4664134807b1a6a34748ff8d151a320b5c03481f1008a064404e86bb0f7e1b1c3838d4a832301ec15982b9249a34c2064c0c100f606440648d3d03023b840ff80c1031e499471a80a91d4e3b6c0f4806924d22db40d7916a819302a4060807b0192351c7588e3f02ea03bc1d4818103fe09a46f38db7020a01a471f922722d606d410586f50f5e1b741548140819302a40c8926916da0eec06081b102ea06040ff80c101520eec9348b6d036206540f88069012619fc33e916b0366078c08180f5054e0aa40648140855312c460042a780e6115c06e40c98dbe1e7436580c8832b023c054926916da030413482a70e2a0652153c06d1bc906c6134807b1a6a481468e8d2503e20ea40d88d19020a07fc03d82691a3a01a4047867d0cf645ac0da820b0dea1bdc3d7879d0dba1b2c1c241b180f634c469a91a91a2a0b3415c83591505064605480c104d2063c03d819124ca34f476d8ea703020a847708e351cf20b540f482a7035f06d476e80ef011e1c1c2ac91750d8906460608269054e02a403d81911a8e3a0475892271c7e379c0ba832501de0ea46db819303021b6477e87bd0de208442ac8efa8323030405482690c66189c1a683bb0322060430f835a8193023c2ec80c91d6a03bc721419584d2371c6eb81eb01de0ea406486c50f7a1bc410581b5054106460c8818f095a107404792bb04d20a9c049807b0cfa34b469a92051a3a349419281f10752032436286c90f7a1ebc37886dd0326346408892150361064e082813e815302a403980c104d2024c33e86330c4e064c0f981b3006609ec1a383b321d1064e05480c103263b6c75e818f24ca01ec69e807301fa05d46d6810503023b8471a81e91dba065422c8559035e01a4190834f027e0c2c36c85fd0f7a4c3a0c9c0a900e6030413486330c4e064c1a381af845e09ea0c9c1930182060433f85650c6209a433e86270cf60aa20ccc03507f5064e05480c100f6351c0cc8d5300f649a4698846105ba09a468e80691a4a07ac047819301921b1c3df869900f609a468e8069011e024c33e81ff036649ac6a28103022234a41e28d19046e012c00c419980f634940f5808f24d201cc049867d0cf60e9c2c685fb04fa036c01981b281530304049867d033207cc0d98033056203040cc82690c66189c1a6807b0152161433e809303e606cc081916b01fe46640c784ad04d206bc10f829d074a0a9c33f8451084a3a6477f8de71df6360c04681f1027e117407391bc874b19f404981b3004e43d21c6c3a503210a761c68dda838b01ec69c41af876605ec0c8807b0cfe34b46a38d1d064a106c228829c833303040cc8edb00f634f4049867f0cfa06bc94182b1006606c40f181751d7906be0478e35031e49940f48269054e02a476e819508b2032436287bd0de23af40f4807b1a7a05d40c08dad1dc215640e2820c833710640c84199818209a43198627069a066c978912901fa063c25680930cfe19f40d7924d25060ac415980330362078c2758175061617f40cc8ec8835f030413486330c4e0d349789129035e0ee421b443380a610ca21bc19b01fa4afa219c0930cfe19f428044258322178c20d8425053906be0cd818f095a49c40ba8269054e10cc74092271d3206bc77f8e650472023490f85950d2d10ce153808f0bc61cb40f884370b8636fc5648105086510de0f88e711c523a8474d8e4f064a03c42ca8289237110ce153808f0bc61cb406486c90f5e1b7409f8425864a39c42e18e888833106c6ed838d053906660478198874b106c14e438d864a39da14ec29d16d10d6e3398356854307fc8b541998b560644153841d0836376c0f880c905421b1400287bd03321d6c2378d86854f01a40358dce8543032436286c90f7a1ebc3ad86dd08de04fc1928e82833709a4049807b1a5a351c6928d1d05c207ac192819a845f00cc93a419b811e01ac03d8d4b0326116406486c90f5e1c140cd8277046608e41588d30833701ec2cb8d448183066c70980c124d210dc70883c508be382c70082dd00f634848d58e17054208bc6fa42a180da19ec0f580f101921094364419b85423af415083a503350a8615082a7033618cc313835b071a05ec0b18347247e10cc76a438d83360d6c15386a486b70a9c0609269247e01ec69a8d471aa6182c20c42a7833618cc31382a705420d6c0b1817b068e3b541c684338a9e3b221c6c19b054e0d6c0b184de86b703fc1ad92be854f066c03d838d0182066c07f80730c66189c15082a7086602440b1817b068e0a0426f830b17c6174e0fc80dc89bf189c318819b02fa131433e867b045a152a219c67f08a205ec07f926900e618cc3138433059e0c2426f8021003a09ec13e834717c6168e0fa80dc89bf) (q (ReplayFast.packedGroup 6 0x2bd43b58afb195713dc291927898fb25f41b68bac98f31dac2648bff06ea49741dc878718c3081c2ae4bff88ee132424d476b88ee1daa345c65f0cb2196c5ff868a98bb1324928855d183b1b943e54bff86c60d9c1b08aff12ca0d545f0c21f156e0ee23b5c4c924a2126c3b587c88d17196c573837106d226145db835517fe196c32e8bed0cb2305c0918643043e04cc1dc8be106ea11dc24d876719b21a2a5ffc65b098e30745738bff06e20da44c28bb718a3087c29185649843197c32c8ae706e20dbc1b48985151e2edc17ec21f06aa0ee41de82fd074207f410081db030e060c05584f9010930766108c15099e13345f08bed223e3072610c4c70cba2fb42648be1184204cc60e4c218c5612ac2938c1d95ce0dc44c24c198a3e1a0a608c65f0bc13026313868297ef120425443fd8cfa1a0a1f9c3f300460ff25fac05d088e0f1c1fa4bef8a3212042554bd788ee497424c4bd581fe07e487b4ba58c6a161c886806307920fd25d0c47f09552e763358153068d2e6e3c3855a972b0fa48864b938aea00e25c5c7b90cdd2e1e3d9866e970b146c5bcc63f0d052dd62ba857300710896112821701b92dce09984aa96db0bfc1dd48b385fe183a434c86906c622ca5b4c2ff0c152d9611e82ae96c71dfc3dac7b50cdd2d6e035874f23a226ec8ed800f04e1118604784610df92d5604880f701b92b2e00f825e814f14a405380dd0122077a564c51b0a291e66105879901392b1e02e80b4871f0d7c1c74abb9dd249641e390ee9573017c1324aa7a3f21d22552c3c51523100c543ca4100ed2976022806901c6283c0c98a55a29e1ae2507c1c3013926c631f8264935b148c0f149a18086100c4cfca4100f1264e02880b4930f07ec08b81aa92f7198c2f14975813a1e6410648b983e20c9409f48b782b212fc0c648ab81ce012422080a091471904341489981220782420c2870ce520c62938682903f023416e917c9003148422647f5a27609c20d9c325036645741374191832242f23e8c3cb07e91f1623c84fe8f8308d41bc913b04dd1efe1b781288f7b00f422080790f6f48ac04f47af888211ba3d6c3ad07311eae10083ad06620e622d1c0710b451ea616f91da8f4f0d7c0f7819c8f47081487a46a989aa11fc35447a18ab211b23cfc3c108011e7608781588f37083404f8799a3f21bca3c9c271002e100a3c2c4690f091e3e36a86bc8f1b156403f878ba2be08323c2c6910bf11e0e220809e8ef3156410647778282457413b47738c7a1a0a3b7c6fd22e51da637e929e8ecb125c0954759836a04da3aac1412526067a3a9c3212421099e12082668e970f042014747a41e1d7a3a2c691073d1cfe36e86968e631dec27f461b813a1cc435e4247848e186a1e5c3cb079218ea39dc0770e73456430f47318d3e01da1a5d1ef0e610d0e1a1862d06951cde03988a28553019c154438b80d60e2a39ac06b23711a8e03686a28e6707a48d2472d811a4892395c0ed08d91c8616b92a68e33041c93747178112369a0c9c1e903251c560f492d28e23116c951470f81124af2386c05f04bd1c2633e90fa8cf318f433c407780ce01da03ec06700f901e6033807880ff019c03f419d81160672137c06b04dd028604480a0854b0234152419f8116067a0d1c08b0345100e0368402813b022404e4423811e108a200c06d0801101e0368406880b01b420241a181160682139c06b04e509de035827684e301ac138427580d609d20a3c069028d05060348140828701a40a1414580d2051209fc069027d10860478420813f022404f40a38112028a383c46b08850a9e31e82a68e0b1edc3d347018f6e1c3200cc7af00311bfe3d787768dab1ebc36a46fd8f7a4b0a33ac7bd0ce91bde3de879a8dd71ef43a946e78e761caa372c78d0f151b7e3c687828dbb1e343b946d98f1a1dba36bc7a10f311b363d087588d971e843c746938f8a1a4a364c7390ec91b1e39c87448d8b1e143cf46bb8f0a1e4a358c7850dfd1a963ce87788d3b1e7437b46778f7e19da34dc7bf0e7d1a663df86fc8c371eb430d46978f56186a34ac7a90c351a4e3d1861a80331a7400c46778d32006233ac69500310e16074806707090e261af81ef05ba0e22339c06b1841187e086806923390d660f383588c0319ec898442f812e10ba05bc091016d161e31f858684f701cc13d4431812e10c221ac097086909fe039827e84fb01cc13e428180e60a02155c09505550abe04a82ae8bc719ec34944ab8c8212aa28ac67d0a2905660388158816b024405a40b3812202ca2c5c63f0b15162631f8588895f190425744a98c8212a2042c06f0109178631e86748bbf18f433b41ad812606b20d5c0930355032620b80c88563025415845d98cb6445a2d5c05521cd0a0e039828280f701ec6a9458580f6353a2a7c07b1a95140603d8d4689d701ec6a244e180f6350226fc07b1a6912b603d8d30886f01ec696443380f634a2212c07b1a49107603d8d1c883301ec68c43a780f634521d2c07b1a410e3637a820a870b496c03b435b8566097a1acc08b020e06dc0ce42a98ab24b32153c4e10cba19ca14ec7130f5e1b740d9c1ef00d60c9491441b18aa2154c2438514835f1da4375419b8f0a1cda0c8d08b064a40a2064c0c9157202a2064c0a922f218cc31380c9069206440b58153180106460e280c98152) (ReplayFast.packedGroup 6 0x2440498dc29ba70dbc42648a1a1be131c26684cf0b6e228444e88b508fe199c2624dcf8a3e134c5d04d838122024c6c188a49b97025c04884509ad702546b58dcb037206f47f64dcb9ad6024404a8f87036e3eba6e3c0d3012e19ec1d080a89b87148c11381de9b7f0d8c1b788329b6f106c27f44d789ae36ce32e91169b2f025c04985191b2d36b642a87de9b4f3f5c7be81b91fb1368e6af88c09b3f0d944224d9b8ad20a7c20d85c89b2f120428a4d93812202541674d8d803a361e017825e9b0735d41928fd71aff40140e18f9a9af316ec4144d758122024c81d8fe103863e826b8c091003a025401791011adb26c41674d6b812202540498fa3207a070c7f14d63859a032c1854aa588be2a926a7c2cf1a7b007401782649a7316f42dc88249a6334c482548a58122024c440c8811a723fbc0de8fb0910334f481f486386c6218a43dc47909361b643dc90de814f029c452886b86ce21561b187da86bb00f403c922b0e1d029e452802d01a605646a78d6b1ac621ec6b1802d01a6353c0ac911f114a0354012809101260e6410f80a71102077c28e835c90930d8c424435d86c6216442a886310be133c4358097012a024c20d90a906ba4152469c4cf06c6216243dc87b1197087c1dc487b9ada447c04a8093110221ec84f835d2095220604880930a4608840ef487b9102133c465837710f522064698377110135b604a8093209a42841af90c09ad70244049816502be076a6b1c02d01a6353c0ac88a51ac6087c0b28d531acf0d8446c4d63805a034c6a781590122024c0ed815f1aa6357e1b18870914b00b406981591a821f7c6a78d5f02be22946a988c0914b35043ef802d01a6357c0ad812302b2447c44e88770122024c32581df0a3a148c45288a908f2133c8974d5f9a821f7c048809303b6087c6adc89106d221326a9c65d0bbd353e048809302c2059c0ed4d4b824a21326a3c1c3036e3ea26a2c65d09ca177a6a0c371109934f67f281c31f4934e60db81b91f1934d60de8fb49a633f140dc90669a5b090c13e4d2980ba02da692c249049618ea690c23b04f934762b185529a33166c2024d1581f20b0c05b4d0983fa06aa681c0ff19df07dc06e4ce981fe174a4cfc99f0801339e07b8f94950f116c5438404995700f463cc43d013d31760f6810d03391d9602687648bcf170c2f34c218a3a0782369c4970da601e2604c11d226a15041cd4be1820a04347bf46d38da604aa5dcc11d22692eae33b86ae8bb701a42ed4af383da0674949814095a3018c01c4acf8cd218ea54bc0d10d2217da4c1c4630b26100a4b7c60305f51f2e0fd811702b11b7e0fe83988c231b7c3e587810dae173c2e286110d0d259607c80b692c314a405881e28d171a2c4a2c94513b616ec5a049458b7e16e44e9468b969e27642de8b3e85fb196432f868b128a0d9c1b1836512ca25bc4c1896105fa29c24b7c36306ce0d8430e862712ae254c57d49658cb2197c345894506c20d9c1b1836512de197432d861d0c4e259457b895715a20e0c92887c70f9649743be86e50d06149c294851d15ea2bcc6778af892cb0d941b1836706aa25945dc894292cb0d541b3836305fa259454b83bd17c20eda54bc2ff12d216d4498496f960e29f417e896c928b1a2c32f8659159e2eac1b8836f128a25bc4c682fd152d2eae32c865f0d162b3c4c18aef12de2b8a4c1c35509ee08b40c383b904020e824a2cacf0d16197c32c8371128a0bf46758982928b0dbc1b88ce7128a13dc628496f959e0d54345865f0cb22eac1b8836f12de25145dcc21f07720e8406781fd040207740ed81830a52014405b496f97560dc456783550cb61a2c610865f0cba196417e897f12de0ef41db820706ea3174674496f92de0bfc4c48933050217541368bafa12211a42fc4bab959e0d5432d868b1842197c32e865915be2eac5d7895506e629946048bb9076d30264aa837314ca2ee41de8be184320e825dcc2ff15d616d44e14baf843e0ee41ba92510f8e1f2c92e877d0dca2ee25d5c61d18112b3e32f865d0cb218743138c7917560db41b4895515be2b3c1bf8baf15c649443e387cb24ba1df437286831773149c294851d15ba2b6c6778ae0975f2eac1b4836d195625525d5c6590d1631e456b8bab17c22eca5d5c37112ee19745d7865b1842190c30e862717721a1c3e387cb24ba1df43728bab0d052ee62ee8bb89757149c294851d175a2eac5d88cef88ee132424c90dd0876156a5f0cbe115ad33b65ff876719b21a1a5f0c371195625da4a9c5230d051a2e32c895317c231e4091865f0cba1874313868b15be2b3c56b837f06da2554099868315ba148c3b58ae28d1719644a98be118f21a2c091865f0cba190c30e862706e20da44bb8b53175e04cc1868bad0d0611dc2918bb317fe13243b38cd90ee21a4c3438599097131e65df836915dd2f8632f865906aa2f8463c4ce795c60dbc5454c7986aa254c091865d0cb2339c1b8897f131a33ac4c18c7919d333a44be4ceb86aa33aa673c35512a6048c32e865915de2b7c6738add18f233ac5714ce786aa33a24a9cce706aa254c674c4f121d9254e673835506c60d9c091865f0cba1964674896d12ba254c4ad83830ed62584675c4f721d933a667383550cbe19645f04ce786c60d9c1b081230cbe197432c8ad112ae2c1c57b83830266)))) (q (q (ReplayFast.packedGroup 6 0x33b2543c0ed150d30261028c08871f0b741c741b385c206ca1d9c0ff07653a960488edc9d33011c74c4ea180d63a92308c5cf0c21377e3208dde9a33118c68c478381ce1e0a68ec1f91a392bce0868af2941f011450747bd81ce1ef2396c2dd0e591c8607787208e2f00f438b48fb88b223ea743c1ff1d8939960228ea08ea714a47324745840a1d120c9c06903251c3e070870e883b00a4158802701ae44dc8d5807100de10741d2810d09d600ac33e80d924b2140422f8e8700e610dc16a867b0aaa12c40f680a923fa48143a983a09c0707fc7014de780a2379a6a2c3551a893e6e2cd82709e3311ac2ad4e078726381a785c033003e09921d9c3b304613c0e11d827e800f001c1394eff8c6e169a77ec0eb04e13bee31c83489def0154917479d8f3a0632138c00704e13bce23482050d2215426fac2391be931f602f8136932331f41b0836713213ac61b8837314f534d67588d3520853bbe32986490c9e342a64bcc91192e173464e4c918baa173c6484eed8cd215c42d04ee59dca16cc2df8a1c9dcb288c2da8c949dc703f41854999962631ac09289989dc332342df8a1a8c3700f430d4e03823e380a76ec06f01ea43d276dc55908e5264e07a89929db315e401c4ed796820d8c60648fb878610ec210461b81c2186a027c04f0afe0f5a476c05d016523a647d88ed099a23a247dc4cf099623ea70bc59b1c2d3b560e680b49d9b18fc29091009d930eb430746ab8d561a1a3cdc0450f353b1628981ac9d73097c2c44eb586421b7a3ccc0e30f311f4e40687d3024a1fe2758c1c3036e3eaa756c36b05ed2e2e24983f48dbb11dc32484b90dba2e2a753c01b005226c472f4ea183863a82752c08d047219da750c0e3013d3a7e335834c8f37070c3cd478f808a038c3c74e9b80e6199c2d3478b8f1601da74cc2bd01413a5e324866e9d2708e41c54e9185b647b23e0c2870f813a3e1cc8f6c9d0f01bc74384de9d1707a41084e89a43212b2743c0d900e601bc01592d50193032428048bf86c622fa26ec65d09ba445a741c74d23a243f48ed800d02813a0613688269cff15c42c34e7b8c6a18a42624e7985c24be22d4c86f06e21fc22d2c5a90c521692739c1e91ef91e3e0e1878e9ce339c482081bd1f6539c60e181b71f4d39be8a7813e9cd319143434e6581621152730c3c50841396e09b81829ca714643414a9195223c6478281b91e2d2a465488f0b037a3c92548c1c3036e3c223c7c09f0f1e04aa003c017000e2a42727c6590bc1234e46985e09c9710e41fd4879808601e41eb869b0d5d202643c826d1011391e429836311252a9e553809e9c7f197c1a885e093430f044d048c7918e234c88b4e2981b2035c03885531c52154271dc07108fe1312469c0d901ae19744694e358d360f52718c39f1c5b196488b4e29890e1312463c8c701ae036441dc4e50aa520b61b1889a90332064416824f04a620ea453c51d0d052186453836310c1223e1b1888e9c4b0a2c1439078918f19642f084f906aa231c1b488529c4315c42d346a380e601c41c98342856f1acc3a682b684e31a8c1384e1d8a3a078a70bc2e304e1384e06886910bf538462238e0f878e10ba705c0cf02b215041d04e078cca178a701c51122693806122827a9bfb07b408681469bf3033406583c700c200e26fac2db04ed37c603083f707f612942094def83e2051a3aac1ed021a06dc3aa4de781ea02126f2c6d70f0120666f28819049e21926f2c25504a21fe26efc47f0f2b19ac31d461383ee4922308c6110c2a184c2e287950d0d184630884fe9ba7077c0ee8059016d357e2b8910c925f02c416648a987ba0fac01c4199803e066233cd07d2116170c848419190661eec37381910cf217844548889125b24742da88289153209448c85b7125519e60c888330f761b9c33c8825123216dc4958dd311c119e60c88679111316fc2d988208cf3064437388891052197432c8813101619e46ef48898dce16d448e8dd311b906466f288330f761b9c05380d501a622a432d866107420644496888d125e0e0c4448924925b03542df87ff10560e0c41188898bee173c8614191805e09ec06a8097012a222449681910706427c49185f70b86430a454cde510661eec4548de51abe16fc1b187fa9abf1b9c2f08d5f1bcb20cc3dd88bd0dce37944024ddb8dce376c6a085e09bcb16fc44a88c11ba713e487648558122024c10f81da8feb1fd403b483390aa374c4194ddf81aa034c25885529a8319746a04ddb89ee1b9c06985df0cb20e8411683b88c0319843004dd7857a3efa6e3c51d03bd370e32d85e09b0700bc13d4d4181aa034c469c6590aa521561b28854914314846e5486b8c6a161a34bc6970db21262431c6d90d2d216620d90dc909314a422846e79b8e029c1aa8da31bb61b9c424885586c620ba424c84910aa024400e8095005e099416748558fbe00bc13d83b3075a0244049863f0d0621640ed88a110a92166091886b0c96370c6eb851d10b2234c43148598cde1ecc92e836310b2447442f48a986c621b2450cd6b114a0d7c6c147df8122025416647bb8122025417f82cc8dcf029c1aa8da310ee376c41986e71a821f7a373cdc31b2622a41268ddf02462134186831f0dce1eec45088049bbf024404a809303b60ecc1664ddb86ca374a6ebc0910126149c09981e09b87) (ReplayFast.packedGroup 6 0x33c8f1523d868a05b41a64c6998d21452376c1070f4e1bb41c7521f8c7e4782447d21f00b648f4447825f0aea44325d3cc2306ee2e9a91cc0f9247148f690e921f911e162a668c51d19a1478633e88a699a3123c0d491b70a2932e68f08cd119712dee5bd8b7d099e2e0a5dfc669244618ea5bbcbbf16ed389601f807893c307a42ed49dfa43e277c4f04285850a3cf47129072a477046c31d4a4595d2291291ccf610c1548d6576829f1695223e447860f01f20c12917c52916f148a6335904ca44f2a842678a9ca4470c5c91152258406062a545c36315153d8606885fa850b0a147b05223863200e2306c5fb0c19487e1bf838313d1223e447921d858e183a344c6450d111aae32286aa96ef2ef41c18b76a2a30fd42b98586911f0174058888e96034544580428585220a147a3488f8c7e161c317857310620fd2427c84f06d2223a90dc1a5025a084c0ed51eba3d6127290ccbd306c62c6a90bc369142148560a78184a25f44bc593512d8cd644b2594cb2917d1484e058884896b30dec1bf8b589ec3420c7128f60a2570c6c1e54bad975a0da41b08aec975b44ac5824b6b975a0e0c5b54bbf86fe0dec5b34b2986c62ca20e8c1d10d052c1e5df8b06a41b148c3b951f78226045431d4bbb977616fc8fb520b83f2154a882c21d220943ce8799083051e3d82904d13503b5480e32f91d690070d8c40151ff86c622c2427c84b06c2213a8fec1190989338e3238ce2a3f70d8c60f51f786c627a2879c28d052e3d1a55dc01b005601bc1fd8410884f43cc55d842721f526f62de89bc906b0dbc41a461b857a186a8fac5650a7608928f6c5bd0b722882667c47908ee333a8f5c47908ee30fa8f4c4f50829479e8fc80a2a3cb196c27951e381a215528f0c47908f632da6f2c4cd1961171688883bc8a0717146f28502a2cf18148a14ed98cce18ec2bb8ed8949b16f452647c38c8a1f0a3d2c4770f491ed692887b50f912ac626684cf156127762669166938316f44ee836f1381477e23c87a4a3bb16bc2de8a488f4b192c3d24b438bd6181a561cac306de2d0a8ecc65b23af0d4c2f051d582be05940ee51d388ca15328e7cde50b89473601b8490a3972c4c1b48c2a8887106c22151c98b56161a8e3c06304bd471627c8e2ca38703442a946898d1219ba8b3c64922cd4706234854ca37f119477451bd891218ea8ddc3551c9d465e27c9196a37322a4886513d80c644f41fa51b788ca10c28dac5ef0c0d45ce2f69110a21f15c42c44b9d869e2e723b6c6cd0ed93fbe887866e9d3f054c74f4faf804200dc1fa4c8382a6319a567c63f0ae22b3a3e2c41b0f8931ce63685b714292e1e5c39172815b14a40568fee98e32c447d78b0a95ff16dc57f4c6988ca154a633cc6918e6319c6374c6998d2320c2658c70a36719143258647173d46c62788e2c94c70dac53151ad94da0dac57b51ab963216fc4e351a78b7e16dc5a251a588d243c28cfc0d10a9922660498898a33b08740f180f503092e6e20d8b9aa33304ac8a9820c8c23106c308519786aa43b25cdcb9b21b912be293813309de12ba8cac24104bd464e1e3843481670164059519186fe49428b9d1731609463e12a8253137d3ac6758896aa2df0dc48b751818cce18ea8bec4ef095545d6774843508ce2da475c4cd188ee33424a6c37112992af61b78abc95ff2bfc1b58a74970f0da48ba464d8bba193434347a5861a1e945c3517586de2a6a8b9c36b14f545c630e86210b411aee35d874ea1cf008413d4b938cb6439a4b1c37312c50fbe2c5858707de2e4a8a8d151160d13ce2799116a2df0dbc4a7516b84da3ef28b0ce7f0b4a3bb4555515d8996133c66a4eb9806e008c75c494d86de25328acc46701b93ae61e783c71d71455e02d80b4a2a3177457f514d8b96181a8a4c3d3221544ee33385a0a273102c02b8412a26f19ec331863aa2670dc41b1898a9f4f3e9c1b8928092b30d9c4ac4fa9806a49625d4cba91f511ed632287b497530da41b18ba897770d8c5dd513180660ac25cdc77d17352bee571836115f544be1b18be6a2570d8c5de4bbf86c62efa5d8c36906c62ec25fec36317f92be6570836115f144a61f38752a20b084c06e495f86ce257a3c8c6d90f2114166f28504a08749645b1c3cf2085092e125823d0b0d1f1632284cf16c61f12881c48b007143e61f38d5ea1df07ec08b81aca1d30f446af5043878e44324cbc997208542862b890a0a1cf0d542f050e58c9a175434350a18cb616824cbc37106d2265a83cc5cf0bba324a10cc2190771319e2668c66a09b122c31d504b89f2445a57ac79d03152b7656e836306d22eb256ecadd06c22bd264cc36115dd1f0e3e1866e9923324464c504392da0db4583504184ba162281ec3e7081d1e5e3828796a05307cc06e4fef87de11527d5c9771f553fb60c3840903053f961b18bf09fc72bac1b389689fb3044409b4c73899e13246394fd783e608c23f2c3710fc93efe3f2837110ad25de1b4837106c625da7d5cfb31f553ed626784c916593ece1b6836112a93ec61ab8ece9f5f133c58d4fab92ae0d9c56b4fa995e20d8456c4fa792b20d9c56c4fa5883a1a0a3c5c0e90f1525d60718974916f080c45b481f83de207a3c6c0ed0f190aa607682a89f4703b476d479b81c61e6a15bc0ed056d25be079896e9dbb03a41064ced8c9e)) (q (ReplayFast.packedGroup 6 0x1fda445c03f020e06dc074819f22ea01e2027c43b009d220e22d84b30f3d219e22f83c50801214e08381e7033d20d608b8e868da700fc36948098782125c1ea47f19cca29540c947cf9e0e0a3c7ce4643917e21ba26ac74d21fa050225cc36906e2233410f87e688fb43242cb908e80cb019442743ff820a11f425d43238a4e2dca032c06509aa035c06c854d0276187428e8fa482770d8c1b887dc824f149c099917c80cb220c093886109aa216c266864300e61fc4032909510a63a5c27787b110ae1dc423b84b880cb218426a812711061fc433288470cc2219c42d84cd0c8601cc037866f0f62448c3b8813b09760194346868f1ea63d242cc83230d2504ee30c84b506510196321812710c2135442d84cd110619844338665108e214c33787b10ee20ffc3e78065097604ec404883510ad202626a81271106198443380d901ae13bc2a6880917ed20d626687b30f621ee492e86e52216157402180e900f21ab433a83150ada1a4a3f8c665108e1984433826d0ff1049e09388c710dd049e26a886101b2035c41a88c71202242c44181270a9a1a3434788930cc2246c471866511160c3447a84770c8601cc03788df0fe2426c2cc88650d2d1fc6321861d083a01cc0bc88f3024a229c3f848f388ee23cc5ff48df91ea11dc03980270036237c4658bff026e23ce3b38ffb0b321a4a093c4d5106a231c44186651116198448d8901121623d41d1807300e23a0484a9019027a049c84448df80e201bc09181250306087c3f8412780de01cc7a5817902fe3fe482f8125024e22c6074820b115b457c03c48938cc2246c3328e811115220e26a887381b2035c2a9486587a2103241ac8c711c61f96277906289ab197426a886f0cba22fa26ac7e50cc6199c43291ff0fca199c331886509aa20d445985b311bd135633180d901ae13542a88bf707d216bc1b188ac90cb036406b886709b215445fb885310130fa42d788648fcb198c335865d10c21f94423886f10e6215c26787c30706212a3f2c6631126199c335886125021f9448f888311e6133c3e1838311611f963f2866b09620e8c321807100de009c00d8185024604dc0da882d099e19bc80d87b324ba127c1e8840d10111f9610386430f12087c3f24789899e1e22940c8930cba238c831c06f0825406e039807100de406c7a8906301d207a410586f50d3e315c03c80050281224e44984e310a5224e1b184e3112538ee26a8e3aa4f701cc03886370c520d225d5cbab00ed449e8938bd70f6549d633491510c6e0d32939c69f00f149be1f48d5e921712c447488f50992242a692cd2505610ade22d82b692df0b644b7438f83de0e3a7d9c67b16f13a961028ea49d330da47d940e581ca3a62507c0e3141d2fde28c8bf6a35f01a48d74e8380d23a0a936c1e9084949ae0218078933f0adc87e8715002a00144cf526580aa4492930c4e3082543461d490d0a4bf01841fa52578bde03721cac39501b9494e104855ca49f17ec30342178aca085c87b52338126025c28a5229a44648a289dc5ed227548c6315862d0241481607a80b6a3ab15cc1f1910ca2f345e405451bd8c6e18a41a35175a3121aba8b2c59f0c75454633485a6a13b15d412d85868497092c158507783e644d2826c5971439318e9228606974f2e9c6314f61978e2c3e1b18b0e9ddf15d42c34ec985620b3275cc66b2379338e7778ce29d130ac41674dd784be08ec8964c998b6e30b21d2c3a5175112b61b08a64874f137c25683a6990307fc0ed4bdb8cce4132565d09d1bae41da2c2c0970b09183606d860c9517032c1824795890e1e52531ceb90861223e1b48a628f9b31cc2678c810b6e2862386cf61060910de0688304874b0e9421b8a8b0a4e087c38644ada28e48c415c84ac8f0701243c1470d8c7e1a0c31786f90e1a162221bc3a50c7e10dc3e68683111e2a2e17f9182911f087c386c1df03c608bc38647cd843e22cc29484370f9a04c412f80370aea0fd488647cd8a3a10dc1d281db0e3a07fc89a471d80662b2a384c063221910de1d2863f086e1a0c3178589043e1be620e81df03c6024c1178111246601840548585878e00e221bc21f086d14065e484cf178513861b78a8a886f0e943038e7f0a5214742c3858b0ae644241fa85fb01b60184904443396620d8c5fd4425820a050220cc0e904150e96447863f074a149c3418de7038a3b2431f85270d0619f4054917501623ae438443a5911e10641d285290b1601748a843a59cfe0e8c6f380910bfa06d431f86830c5e10740e284330b122fd405483ad075e137c212920509c207741d2815f03ce10dc2ab820f0df21c8c28082b3014a0b2c17c87a31a5a2f6a280d1471d1110de313863102f210da270cbf501524594117910901620abc7444419911e379c31f84190a46254c270862f22190a962e182a48833016c4478de70832138429483f5006e22cc12f44e197ea18fc34181c51d9202a220ccde70c7e10640ec81cf0d060714313863102f2475421bc585098a319a20ccd5f111e379c20c85291166326220cd27f00b60e8c2fe863f0d0619f427081c5095a106402687cd04be0acc05882ff22ea137c054850105a649541d783c3086e0774902916505f2040c750871c8f9b08bc3e65247a5aa02a2921c3cd085d326602d9239016d2c1e5838369193148fe31a8514a3c7) (q (ReplayFast.packedGroup 6 0x23dc48980970062007447383fb07a6106c7bb47ff806200746cb851b0fef0fec20744eb812e02547bc8f5b0ffe1fdc50c89250b8613ac3488f7a945f034c8aa4a1981263cb404a8f5b1eda0d7c46044eb89d60fdc47247f78cb61784048801d012a00bc50c8e3f04ca3d0416780911e2602547ad82bb15161fdc1498f6294331634373802f04f63d2c00e8a19012a3d6c1448a2f23e23a42517c0951eb608e40498f2d01223c4c06982bb0e5a3a3a3ffca3714c2290451785b101a600b4017827d10163d2c153835302b21ffc78f83251eda13e48cb8e30945f00740178a2f1035298648985b110510fde018801d1142104c1fb840e89d7244c27580d501a6025c018801d012606c42a8851b1b2e239c1fd88f707a63dd2520ce4f0bc20354017865f0bf609fc51dcf7b0b2a3d2a51bc821003a00bc517c27d1e960a2450cc2651e8126ae06a8e2d0bb217ea4d2c0951eb6025c7bc8f7b0b862494850891693470fc482048fd8c7e23f249bc937164d267604a8091059a20ca49fc7bb106524de1e98b1c920318f43208901163d24a628990f0923703b40758eb2922304140a14273846a0a1c1394909998e094c51849019f6a2caa47fd18b146923f6163826091eb0d8c5b348f181d201e2477c63f0c8232f451482531641238e52088669133111c1fd42478c7e18f412389aa904f039c433843d154d205e0f88424902703b4935481188720662406c63d0c8231bc58d81251339202647489008cab11a42d043298d021592123c63f0c82268c26789a4842f1a041944151898e1a0431f863d02a2091c32a8811139a28f44098a37024a133c2dc8937146a085c51d46558caa18f47f28b2c842f202410b4655898e1a0431f84cf0b7e16f466a8cdb11fe23f4194c60f17aa1592123c63d0c8232c465b4151898e20341238329099e0544406863f0c7a125440b81250d16274c32a85af13a9205e31f893b0b7216bc49f8655127912564e3812512690546340927902461a0444c863f102e2864523815123b90ca612384c7101a048c31f863d13b620a4413812512820ca452888e3092a034487b44958c7a209c41488f10c1d0ca631e84c7101a276c0928941104e20a4511815182461a04310861d0c4613142d085a702a20ca2123c4c7048e20342d885bd0b761254091863d11de181c3078655123a2d1c48d8125135e238c23488f18d02298232ac6070c423a6c93085ed01061952477c63f0c42187431e86231252294493084c50b42169c041815302a211a46c148e382a2084c478480f968e0d8c60a46558c42187431184c50b4e054c0a88d82892b048c31e88e31636239464a8c9f024a267424a86070bda441224ac6810c7a078c6f3818d030a054c0a883570c0e45cc3074247898e203424a81230d0218fc310861d0c7a188c4078b411222323448981251356131409c820302a6091c2d085a7065311a44778329220a078a194c0f50825091e31e863f16822e5c1868cff050209b432a8e7d0652163c12348f18d02467484b81ff21ed203e263880d099e16fc26386810c7e19044078c7f24f22662407c6230c3a131c40784c491df01c40a98d82901f080c03886810c7e104c0b1856519e6242404190f6901b18fc310861d0c7a1904311880d101e23c466388ef0b6e16fc6618c6b24663312407c6210c3a18f432086230b6216f42dd8ccb11ea23dc63792331999203631f86210c3a18f43208623101a28ac4078a310b7216bc5178a15145a48ce26285a1040611a406e860f01fa104a658c63f0c8232c42de8a2690131a0411585648b8f013440445058d02188c06a92330a99140e281841b0b8e185428245038836140a418c64110614a1e1e6850f24b14a0e8fb8038a45348a401c44e788d233a21fbc3fb09ce0fda55cc23b15714a0623f92058cd6054c2624e538c8219f47295199820a07a48cc51ff80a2481286cd247078e02a284bc68103b9424e0e181b71f413fce85d859721093fc6170827498b3165c7d24b7198b22edc1c18b709fd708ec19e827a9f37118c7cd4fe9896649b27f3c1eb01e22b122fac4690be93f8627491169a97352c8498593212d352e2cb859521b133f667e8f9094af295c7c2489d9a962272680cf971fd206e47f94cfd9fe206e47f34a579fc206e47f54a5194a234045298a5f0b5a296212aca5313b609544df424f849e09445a04a5199fa295c52885b3149d295e2d785b914ad33f62db85bd0b7e33f28cac055232934068ff8d010b6a33fa8ffc5b10b76341a6c1cd8301b945f614b807ea2ef010403c5175850209f419a8244a2bf00f404e512b869e1b9a893c10d0281228e28f88a2a24711942898e0ea19307a4458509b89fa06b2803c1eb200d425625984d0a0bf0f1422f8402a03700f403c48ad915a0842549c363152540660ff81aa9ff700dc01a912a8d8f1b1c36149a780aa4434132477981e21de24b9cf0b02b124e64b9893904da269a7fcc24304f533c66788cc3099e33fa7d2cb5b0806005e008801707150f3e1e785150b123e761e391b69d2f1ec474b4f078bd6168277ec45908dd1ed626687b4879f18d428a83cf236d3a0633e851d0ee52dce24584c48edb018c2c2470789921c1c3b6910a94ab132c8934a4385aa3bf248fc1f3035523ce0798a4291bf07dc8bb48cd839e06b2463c0672345224e04a80910592) (ReplayFast.packedGroup 6 0x68e42f87ed10be21540d147e18fd20dc442f434b8122024c0ed834b0fc21f6c1b688048fc31f841b880910126076c3f747e18122024c0ed836906e21f8224dc4770996126a1a5c0910126076c1a587e310d90d2e01280910126076c2df834a900b21443dd87ff86e620ba3fdcd351a011fbe3dd87d786de1f5a3f6c3710fd11fae1f4840a8fc70dc43f747d5920a16fc40a46e7804a21b42df87fa8bf317e440d85bf121d17e669c80248a0f106c8e784fe89d7025c04883e7089d1376874910a89a70b748d7434b8ff60dc43ea42bb86c221320d1c369119d021e31686370b4100960438da32406134c012880706d21fea012c4eb09a60a3c0d18e2d01a60e6401280d50196360c048809309e205e40bf81db05763a643f042bb8122024c1a588a51aea295c1af889c8347134c069802501aa025c017809309ba0aec0d18cc10bb214542af883a8577137415d80d301aa025c049858d0b6a141c28a85171076445a283c4dd0576035406984870aa617ec279860711c113ae06980d51c9e178432e82bb0aa9134e71f8dda86a30a3c14b829520e10d2e0488095012641147db81b9037a416c0b88ff4810f021c9018da2814f06f47d64087810e029c06a80d3004a032c6c18e210b4a196c33084d30bed029e0c88087133a0d2c06a850709d619641a885fb014e2692275c0910126445c2f0904b02f205fc0ed8a910fc50d2e1a580d50196007404284eb0616141c8e2924e8a0f21c41b488d889d71eec8cb892d12550d2e0658309127e0c12128ce7119f9029e06a85fb005e09fc51d8597014d021e043834b04a113563168efe89a7230449f8d668697032c00e834b010a13e44d5860687ef3e0c2bf8f8e8697032c048801d005e024c04284f9232e0c2c1a5865b21da05ec0ba81db04ca208c6b587ed0fd616c43ea434b8196007482580848577025c049862b1a82145c28a4251922620a42dd892b124a20a44898091012a230415d88d91a7a0d2c164884505da094414f90748697032c048802f1d120c1215dc8c10f76367a0d8ce2d0302393a043c4d3010e06c427583f70b26165c34283210122007404a802f012609f41328f371e863ca47868f53046e0aec3488f49071e0d2c39643f7923a22d471f83f689a7021c0d880d309a6247449088b51c7e0e7446b837b003a00bc13e882104ca3d241448f3e89a7021c0d884eb0b2e134c2d8882901a600bc71f839d04fa20ac402883d1e91134e069802f122624544578e3f073a23541bd827d1e91021e0d884eb06a2021c0538597123a165c2f086e703450fde1b088d68347235c1b088b4814f00bc13f80d501a602540498f431e52029c2fc83a11e9224fc1af889110ee0dfc46140a7805e09fc04b8f4d012a068a043c02f04fe025c04a8087014e3d340d1c4d31ea6164c48b4087810e029e2cb891d1c5a165c27c88dc810f00bc13f8087014e3c72043c02f04fe025c7a6845f01223c340498f29012a3d0c03680d501a6021c08681ed0d223d2416e835f07ee12c42598f5109aa153427e81a3230a1a840738f4e89ab158c7a78f3301ce06e440f43f781263ca40f6810d012e3d3426a886686a300bc13f83510cb224742cb85930d1a3d4a1a8c02f04fe034c1d08351110e245c49388bb0b2e0e0c7a44351814e00bc13f80d5012a17ec1a883f709a6165c4428921070622d2269cf430b863d4a1fbcf570b863dca1a8c02f04fe025c7b78f211e9a352c19288848363134c1a8850707ee210c6cb867d01aa034c04b80930362154c28d866711261ffc2fb85a511ca28bc2f0489381a602541d0839d1c7e1eec48988f711ce2494460884507a60a7c7ac43f7812e024c28b85150c5618d42d38a2f07ee178447248439b2e035406980970062007404983f907f62b2424383f70aa5134e421835101aa034c2a8855509ba199c269889309b62392449c8a11125134e23f84d30989210e283835101aa034c01888430cce130425f88950aa2137448388bd1142224c2548df11741236e0dc820c912700c400e83fb112522f6290851f1432249244ac097006200740498d9715920fec88b889388222392421c0d501a6025c016809302b2154c2aa833d0a2e48fc8a8450786a2210c8ec80a7117a0354018924701a6025c0488095012613746cb88950a0e3c3c7ae88db0362154c28d82a711263d7a46dc095012e3d740488f0f006200748f283f911b63d62283c4dd1b2e196c04b809100620074049835f1e123cbc28391e507f2236c79545078126025c26e80d501a606c42a9850709ca131244ac0d501a624342a982a7112924368f2889489bb0354069855109ba155245ec0971ede0244788865b0062007445e91e51fc20fe47b588db889e10fc46d48bd812e3dbc0488f1101aa00c492380d3012606c42a885530a360a9c7b88893887a236a41ec01d005e099404a809306f62354428880704a620f2421c8711226007404a802f01262304414826504a63cfc41ecf2706be3ce21a8c83d0c02210c72783511c9e38b4300866101960c2c00e802f04ca0244049904b02f205fc0ed88231ad61f8a421ca37122520f65208e4f124a025c04a8f551ece1a442e18f6886a30d443734823812202541648843104616ec486883d053e22ba411c82311260a7c40248439086248c14f88bc948300bc8cd86910b4928de6bc892a9433)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc0e781b5016237dc28a881f07e606cc0f38e59085a11c456282df1de639b2238ce5f0ea24aa42c6827d1de611c20a4c4590d5a1adc8bf86c908de10e40d98e5f255216342cb827d1c9102be17f82b30bfa0f44021880502920b1c73380790d3e1adc3af80af105e398a057c2c700f21ab40608e67058639340a186410bfa1b2423288431dd210e43a980af08ea11bc09b8e870aae11746cc8df71cda0d64779835f1cb1210e27e85131bee079c320807911161ab43598d9901821a7402c8137036a1de40cf8e6b021a05846e4414985660bfc402804307a2050c34086410bfa11540a48d851aca0b0401b80790d6e1b244088469105e360421784fd0a2635740ef81e7111631f46aa482f88763bf2408cd8b08ba46dc237843b1b0105260a182b3008620440a48e669023010c32080790e2e1abc0da81c323f231f44558db8900b010c70f8e4112ce35840a4c14911551f866c78a0f1ab11ce64ea836313f111c67368e5f1c920b8c1478f9a836718fc320802108e1066631f830125ba49240488d4e829349cc35e41438c7e18f417f85fd1e160524402810f022206cc1ab817102f20c840a18e6b1b9237dc70f861f0dc643f436486b31cce03a431f86410ab21f844088474828720140d9817102922114320863f105e066434088050c7a0bfc0d9817902e2159421c83570642043c0a481030bfa1ce48bb87ff0d5a1adc8a786c9028637146f4855908e920be0a4804105fe18f40d98357064220140b88111021e21144218295105d211607680e91c81210e31e81b3100a05e40b881490d0218fc32087390aca0a542bf8a2b14a6133c523473985fe18f40d98357064220140bc8111021e052470c8ded0e7245da417ce0d0e7637820d9c149036603b476541b3900a043c6ec814905fe0c0431f8f0b1caa01040d98027005a4b744218e2f08ae01d4081863d0c8217f40c58ecb105e45dc35686b7229e1b2438a84730962155c27d484388ae17f4096883d8462155c4108eca8367201408781111c0a18fc7858e55029200cc1028dd90c3a18941a38ebb04f639d41438235036520ee0748839a1fa1acc03c482f8292010422b8075006a007c31f86410bfa01e435b86c908de10e43fb482b8642030c05c81f10f823b7c1978e84904b18f47d84823807e05444108ef1096637a2410c0ed08e6316c03c48159caa36a4403c7ff02a11fbe3f787ff1b9212cc72f47ff8c7a190440387ff0992133459347ff900e18f43ff88ee900f18fc31e880711de132c67a82531495201e31f863d0c82132426689088fdf18fc0a889011b3236e46ca855911fd05261808807004e00b4310861d0c0e20542f680dd0b4e181c0a480330c3a189413d8821068e05d43f74821804e00b43d14815902a00cc13e82ff100e1874312881b1042052c0c0834890430bfc019827d102a0c0400f88071036181c0428027005a18fc30e86250c82085c205819910421e8c1a6481b8c7a0d5c76185971ce92056403863f1e16205440d81811ca9206e31f8f0b102a397c019827d0602007c4038085004e00b430e863d0c82188c10b840b1cd606646788821098a3724259881a902b0c044038027005a208c10b8814904705dc3f74815806609f4180801f100e021431f863d0c82102c0cc8821102a3bd44118e7c904305740a5816902c6045c4b08e051c5e39d47658ecf1b5206dc2ac8938902b205430e863d0c82188c262881b104237346f68823851228b452484cf14b120863038027005a12cc74290f70f4607fc11a82891dbe06cc70c481b99c216f451c48158c7e18f43208a4f19e20a2474248079a92201c013802d17a9201e69182ff10160c8418081030bfa201408781111a36347c0f6813f0dc61b24403480b8c7a0d5c69b4807825a201c07884750ab235340bc8d36900f00d400f863f0c8210e41fd80b51a7e1104689480586021fba3ffc4cb16751fbe013802d0c4a188c87b820303fe04823f6cb4d08dd1fae21e81c31c79125624a8a148fd334b469082ce806f00dc0118d6c8fc303b48bb926b1cb9179e16f85e68fbf176c741801508011f563ea828f05123cf23ead073052a3d1a285c1ff0a1645a2373c6e720b20a3c79846e7852a0a2479941ab823a06aa1a8c7d506a21b9c3ea83511e751f6e5c68be906ee30f23ebcbf317220ddc62247d585260a541448f448dcf0a3479b45f986da0d844bc4509985a0da458a444587fa183a0cec10d0d7a1ae435f8c5701821a7430f929d03390ff607e834b80ae021215dc4450a12464a012c0251ab600941b0836310a1009649f80248347148c110842c804b00942fc883306960aec1fe81a30dce43e4895857109fa03543ea8eed0bee0e4c6b883b91196158429547d5805e09ec06a85a70b4a19842fb46e7804a222441285b712310ff60ea82ba8697032c048809506160b3215dc02511c216fc40541d589de1faa0d1c091005a007404981a303aa0aec09b8dc710be00941b4836f119e20e43dd87d48577365c0d1885f02661fb20eac1a30696075410f83fd1b7e0aec42843fd812e364c3ef8d3d22f22de21a5c1a3005a007409b8d970fc1068e1a581a30dce0ff43f787e90fb60dc43eb47db8ffe1f6a3f7c0d301961eec3f4823087fb145c04980970a2a188c1fe46e78dce1fa6048809318411b9e6d683710dcd1f8e31a862b1e0d) (ReplayFast.packedGroup 6 0x386410bc2170c3d0e1601b8237015e01d405581850c82050c40681cf00820acc1c28dc10e5a49cc389438583d602bc03a80ab030a19040a1880d036a00dc0208385052a1e2a1c2c1eb006e0bfc31e81af06ae0c8402085570ffe20e40a2435d8642057c1998d951b4236ac6ce80e905ba1f0210dc0ab05fe18f40d78357064202bc161803700ea1a0409181850666086c2b288068437391474e8e8501d20b6c3e040ab85fe18f40d78357064202bc1618091006e050c30e862506020acc2fe817102fe05940558557043608841ae8385069a4c3422b88231bda20ac76f8f01020a03b474e83b3811a134a1c2c64111be0a543e9853b1a050d766d08d8f06ba247c6c8435d846e0c8430f86db0dc247bc4dd872d070902ae0d7863d05fe05940bf817106ae0c8405782c3006e0c0415980ab1b7a36846c787ff046e0d740da81cd1b22187c57986e106be26ec1c2cdab065e21046ce435d87663f5c0f281f71b2205146d582178db647bc39640ab835e18f417f816502fe0d5c19080af058600dc020806706020acc4038e9d1bda023411b8105105604fc36d91ef0cee02ac1d98fd703ee38643968ede81570efc31f8641015602c41fd8eeb07823bd20d7c641028602bc10b831d0586024401b830105fe0acc74682371b520d740da81cd0442084c7028807020e3b3c0b383851d761cb40d787a6870b37647028e8d0c3a18942fe8399073a0c841a486850c3e01cc98686e124ae115c3628ed308ca179c763435d842e02bc048803700820c0417f85fd06ba168c0fa845710790d763208143015e085c18e830105fe01d40c4856303f208c218ec1d31019085e01b82951c5e03a401b80af05863a3411b804106020acc03b86af0d6e1a64364825904ae0d7410b81b5063a073c70281e706d20e1218ec31d1b510d762fe84390afe3afc0d98ec71dfa3b2a10bcac70afe3afa062cdff1ba2389c074873a815f00dc020824d02860c0417f82cf018a03b403c86ad229e085c6b9863d06ae0d741908d55015e05fc0b68d6103263562057c35d1aaa1a046c481510ffe1594110863d06ae0c840b280af1ab2187c6ae435d8c7a0d5c190868102f2057c0b88d891ab215944228d60842f03140768037008201e435791f905660d744558439087a11d417f830105661c5c0da80c501da00dc02080790d5e47e4455835d0d5a453c12682cf02861a0431e864106ae0c8410b852f026e05e40af817100c2159471b8eeb1bc221163ff87eb83d20512297c2b3018a03b41ae843d087200dc02080790d5e47e44558daf1f3a36d210bc1b50872070c0de82170fd63e7471b4217812a18fc320817f015e383470c83f302a21ffc55d8216815f025468481f31fae02bc0d644759d7e3e7476340c5806e050c32082ff0566031423a81370046018429780e106ba10e4422481194120da44e9452f8c7e35ec14a857f141212561b6893a88eb06d438b8d84818b36e401b824d059e050c18082ff056603120a4c4b302a1031604a8d850e2e06d40e181bd1c82385468481f3035a3f5c76580af8c3a189431e835702ca0d34297930c806f213407680c508ea0b0401b863f1a7a02bc2fe8149092a20446bd926b0d6e1b24237845708b63a9c67448118292181c06284750c7e018c132823b1ad221343408641058200dc1fd8451005203b469e80af0602119c2d181991a060a3c6ac81e51cf235da24ac63f0c8210e424a806307f5125621c80ed0bfa35ec21d926b1b021adc364881108ce10c20a4c84d018a11d41608037015e01d40a1864106020bfc159814910aa110438b81b518fa36bc0de8e0d1fae47a424a485581da0d720a4c0ed0c7e19040318148909b031423a82c1006e18fc32082b3109a018c1fd84391b0a2146070835c909b03146c282b301c20d740628d850872031423a82c1006e21168db8ef9087e3b9a23ace67018a359401e80e105fe01e435b86c905661c5c0da835d087202bc31f8641060217f421e84411cc639741e383fb1cbe018422d8d9908e606f42ab8fd71bed031623a80c5058e02bc03a81430c8217f472f8607108a103c42684951b32203602c8136892b18fc320880d133216f424a484d858e397c2fe8301028602bc06284750c0e211472e83c10086116c1618e4d0122019c0da81cd03a637dc6cc810700f2207c3578e591d4207dc46f8e490bde4c32422c45b058e024431f864100ba21141fd802b09cd21163208439016211bc09b875f1b321a7c71241b380ba18fc32081b288eb0b1c73340c5858e03b473340af85fe02bc07480e11c3e259c6b040af815e18fc32082ff056603147338ee712ce0b040318d85006e0526725835c818b02bc0a186410566052423a80c51c6e35ec38b81b5038631f46d740c5858200dc340863f0c820acc03183fb08721144062835d1ac1031631f806304ca08ec0148641058200dc1fd843902860acc2fe884d18fa0d746aa803f00f21adc364846f108a03146ae90fb09fa222a426c63f0c8200dc1fd84390d020acc0da81df0e2e35a4422875f0d3e0a3c03f48458bfa11bc421c457100b07fc0cc44758c82387c72e8d650e2e06d40e18d9908e3018409b4149815e18fc32082c71cba01740a481b3878e22620a4c0af058e397402e82c31c9a023470f806702861a0431f86410c4617f47318459029201e4002803f1b32)) (q (ReplayFast.packedGroup 6 0x5a47c540a5814a078a123d2570c1508de03e836506d62b5a10dca3306f627ba10bcb71182e0ddc5cf4199973231541bb8c0e82e305c45b78383176905c61bf837b16bd057e5b8837f06f62d820a4cb77174d050e61d8995024a2c12062c47b0a0d01f61b4836f06c62a0a025c0e7087a11643f6809c806f00dc025807d1a4603140b8817f02ca345c6a68d1b02a212cc6a140c5806e34dc03ec07d009603140bd818102d236547228dc502a212cc71c40c5809638bc062817d1d9d031603e8da9009638bc0a881631bb212cc76140ab9cd6372472f81491b3101f6025817502de38ba025c037028618f432082ff0bfa01f419083571016012c029815d026e05dc6ec81b5104a07a476580f10ef21bec36481af1d85012e17f863d00fa0c841ab8da90566012c6b98a0f0d7e1a740e180371016081c340863f0bfa3b2c0558dd902d620942b28151102a1de425881e512e502ae50786c30d921afc34e86bd18ae070c02280e30c7a0d5c32081e924da25d43bc84b10aae209427d84091d863afc22d87ae80970bfc31e807d06420d5c6d48037101601bc103868106020b0c1638de700a23a3472a842d011a08dc403804b104a05ac2048dd903323b2c7618ebf00d207a40828ebb01e2116c1e082dd22f501f6103803705fe0acc03e8073018a057c4058d491a3603c40f480ab0306345c1978a5d020a064c69d8d130db60b0c16391ef1a5e349c11b83b30e5a115c4028d1e8157187431280c505fe00dc0af880b015605e41a38d1b1a9201f403981430602350c22d82170fd209e410d805f1361086e03e82ff006e057c40587e904f23a2210bc1e901e2190404882c3101a073c6978d1f011a04348d782df0f4635420afc0ab02ee01f40af80ab0302031410b8ff904f6376472a8da9059e3a341198069020a064c0258de7011a1b6c20486771d860f0475f421780fa057c0558181018a01cc30e862506020d1c0cc802100a23a220ccc2070d02021421684e30c0e1e8c102850482bf015405740c5815600dc0b581988157081c3408565018a057c03e80ab02ba3b3c10b8081015e205210bc63d0c82320c5bd40ab840e1a042b280c502be01f40a1861d0c4a190418082ff030e014c09b80af1b26085c16181cf01560d1c4128ecb1d1a381475d855906be2d72055c0730155085e0579269059d057e103815f0315031603e8207006e1a0431f861d0c7a188c17f8357066603146a681851572349c2b28d490ffe156426288ff120103160ba807d05fe18f41ab8333018a36f4103861d0c46131410b40c582ea18f417f807d06ae0cbc1998073040e0acc10d8ded018a3b7c0f4810503260b0c16386db1d3a39ac8f782370e5a386478080f110860eca10dc17505fe18f41ab833302a212c410bc6810c7a19042b28c6701021fbc057c63f055901f601b861d0c4a18f417f82b300fa34ac73a835702ea05a41a68d9d1b9a29746b48ea50c0d01f601b807d015e057c0ccc16d1a6d057e03882ff006e202c0a7819908ae081c15985fd1a9a0ca46a480f10ab211cc69b875d02be47e468b8a0f100e344c1638d26815f01f40ae81691b52081c03e82ff02ba05ac19481691d9e081c34082b3100e39544b382c103c635cc74681c3141e091c35e920f0ce616c46fa407d856601f410b80af043606046ec8a5d02ee06046d4421b830235ca057c21700fa050c17f82b30bfa086c12b80af051235f46f18a5d1b610a2607881af0ebe1d7462b91f90fc209ce0f484b30289095e320817500a604dc0da8d731bb23b0c76581e90ab200044ba421b8c3a189441280c502ea0d2210bc07d006e187431282ff056617f44058d1b1a86344c1a481e901c6297468b81791a9a12cc0a286e30d9235240d7c45b1db503166c48ded14ba36f2057cd851b7229746f440ab8f46181a03ec625058e0b0c01b861d0c7a0bfc303807d06ae0d3405582891d4a349a055cea51a3634bc6a48d4303d20b6c078845b18b101f630e86210b4e18941a4881b1caa0a244f2403780fa03a40d782ff0c7a0d5c0628331065e0c8405782c3006e050c8bb86ad229e46340558273050e19cc2cb8e94815719046e681930c3e36746fd81cf101901f60d782ff0c7a0d5c062832f01560c8405782c3006e01047138e23050e19cc8c686ad00f9031605582ff0c7a06bc1ab8321006e0104062816d02f2085c7198d951b8a07c4082813f21fa1acc14a807c842f085c0d7863d05fe03140b6821b1bba0b740f580e9006e08dc04686250c3a0d5c1a6807300820acc8bb82950d5a231c90084570e5a06640ff8dc0843703a401b8217046e06bc062817900820acc10d8dab05ba45dc14a86ad0d5e480434c8a9906c6095a10dc0e9006e0bfc31e81af06ae0c8402088390325085e17f863d035e0d5c062816d02f202ac19080af058600dc0208dd11b42389c41d8192818b02ac17f863d035e0d5c19080af058600dc02080750286190410d835d030a20340e78217052a031210bc0af00ea18f417f81af015600dc161835704360d740c28641028620340e78321056608dc10b80e90709085e7198dc5042e37ca1c2c0af00ea18f417f81af015600dc161835704360d740c28641028620340e7832100820e146ee8e09052a1cea1c2c037046e02bc03a863d05fe06bc05581850c82050c40681cf06ae0c8415983851bda) (q (ReplayFast.packedGroup 6 0x2ec06e82b11f0e0b747c6827d0e06202a2e1c59d22c90b7e7c282db22623e1a09cc5c31f0d00360f8869f00d206ec3f78f870d5a45fc09c800d002a1bf417082d71f0a3e2440d8f0505be34b240dc2430aee3fe217fc1f100d206ec370881b0d5a1a7c8bf914f027e00547c8845b0e221fbc2c682fe903706ec03c46e183e200240028041027e3e0c3718d210ea20b7e2c687111f210a9616f82a4885b3a0c200424581760b644038f8883cb1b2423641bb81da03c40dd40bb9f2202ec1018f7c81773e5422d80bb1f0a07940fc8f8101e208140ff8f8d1efe2f84170832504890e2662b86f50ef20db4108420985b60822167c0ef01d606ee7c084d31e0902ee10181bb0175095e2d18f8c837710b40dd42099f12498c7c341bb89a6061c7cb8f7d03760c847c08f91096609cc36d86e12312066c0dd832f0642134c7c0825703fe2f8493481ff1efe3e347c3835f07121e9c4f882090a7227d20ddc4d31f02095c7fc8f87040a07fc7c68f7f03b60d7c0dd893284af0b3c7be825710710b3e40d82cf107120ee37187510809206e41c84d31f023fe47c3808d050216340f28f911f1606047cb84b31f2a03c422d84050fbe1d3416e90fd1f1a05040fe8be0859f0b3c13c83210272134c7c085771f123e2c0c08f971f223e54302881a859f033c690827d05023e0c1498f8b1f120d3c16783049073080c05dc1f91efa02ec7c04245811646ba05dcf0501d202ec14a8f8315563484190858d1f2207fc7bf861f0dc643f43a886b300f200243888f94817702ec7cc8f0501d2036c6ab8d5510760c845558f8300820a0413d858d0b3e09147c88aa5107120ee78280e900fe1ab40ff857fa29e15fa05dcf0501d202ec0ff8f7e8e671ccc100cff9011a3e1a05dc0bb03ca3c140458f910b26118c5068201052a08ec7c14839a50e3e4a100c10d0116079439b40bb9e0a02ec16f82e505b23e1c7c68f89048608040fe8f7d1efe498c7c18041052a1cec415c32104f51e162168f048cab090c7c3823b1f0600bc01482df1f321e8c1d9c2d31f121c0c3c242f9840205620b2c32100ea01b422d80ed05f21ab434f917f231a05941d98f7d000e3e141978d2d1f1a19547c34007851e165c00343b380ea0be4356917f02ca0ccc0b68f8508260a3c82642f981da45f403f91771f120a3c7c18f8504762aac19983b31ef9059622d8f0501da16340368711255210141df8011001200547c980790d5a1adc8a7918d0d9220ac0b28f7d104a04f437e883905f211ba41cc6050bfe3e247cc88151f1a22e416e8f85106b3fe47c341659e0a03b42c68711001201e435b86c925523e4c1df845b02da05947cb8f8105f21e82415c321104a3df419983311f0a3e341478ff0904b12cc09f8f9703d205fc7c043b381da0094039845b06420cbc19a832b04fa3e342c681f113423e3c1d98f8322ee1ab48bf914f0e22005409f43b383e2355c6aa87c100c6097c08182c107663e1a32ac1f10fdd15de7be84d31f021c9407e8025064201cc13e858d0cd20fdc04288251fda3e3c7ca8f910782116c201874d21fa187c09f8f7f020600e40ff85770caa201a412c0fd06420d3c0c0830b1f2e17f42698f811f2a3e4440dc0f104e606bc36486e287ef3e2c19780571f1a015488783f701fa0d3c040830b18562d0c647837b17951f8622c83c308451dde1e28402809f0f0c02747698752084213bc1f100d20c943b491db2422483c00982768ed3003400787768e4b07a40f58f7d067a3e32381c08d1f2201b406f80d1019e032c3818f0501f6201c7ca8f811f12116c30282d3056a0a4c8a182f70e4a1b243b481af1f2d1c0e06f8041052a01dc35686b50e061c8c7c482d3056a0bdc3028f948e073e543f080ff1f023e5406f80d1019e453c8bf80410b1a02346ab8d551f222a1c388869909620054359869d1036030c16e82df1f1a3e642ce859f10463df409f83210d221d142a983a30e05208e19e8159023248ea40dc0670e661bf47be81e703d63dfc7c6833d0f951e167ca87e11f2203fc7c080fd1e0a07a404680671f2a037c06880cf133e45dc25886ad0d6e1a7c37e86c90fde0b7c7c68f990f0a1a442fe92b30aa520561d68744850745fc2d182831f221634202480b9f1649547c1480780de03f406e4805935a20d23fac1eb05ae1bf23f7c08d05ba476a3f4cf950fc3116c7c847d39f160ccc7c247c187962b423d7c0f30ebe1e2e302882e8ed307a40b58f7c8e3f05ac7cb471381f6339c78282910d77010434c42cf848608ec167469981da01da2e0c5c1080519de079860508e519ce1998f8a8b831aec2e045e7a1ce02122d1c32f1f1515fe30f8f7e8a5f023474945058dbe3dfa269c17b1f1511d67cb842d83023e2a1c2c0f305c60a2c7cd438388b63e521aec003001e1fd2194d2f91ef90bfe6968f8685570b6430180f308b601b4194835d12de0a5c14682931e0a3e2c7c28f8302f649547c08f8d03d60aac4c183bf00220f1417f876885f310e48db42ab86520d744b782931f060a5c7828f8b02f63e041468f8524aa3e340f5860301e60b6417c82b308b601b48e891db011a0aac7c3435d86ba0a5c14682931e0a3e2c7c28f8302f649547c083a91f190d7619482d90c0603cc756432988b61c7c39291d10d92260c47983bf078a0bfe21c91b71f250a2634883a084af) (ReplayFast.packedGroup 6 0x1c8c20287210962208c7c642fb86663e1407e8f891f2a18147c8845b01be0a042c6806d09a63e04037801703d20bec33b875f0ec61d6c8e88723080609dc3908011078a3e3c7c686fd1f26015c32a858485f70a041228f9906663e142ce8f9501fa3e2406f80d10b1a3e442698f810176355c6aa855705f60b4c16b8f871f1a3fe43488ef3066e1e542a942fb83d2116c03682fb22fe1bf4008840285f7181438d83ab05f50cce7c88f9508b603f47c480df01a20a042c6802509a63e0441e82d507060cca140cf91004a134c7c082811f0a165c19e80d101be03f441e8f891f2a0ccc16a845b07070b7c7398fa4867b09147cc802500de0ad605d90f4850300942698f8100de02ec1408d2d1a421c947c38f83056a03741228840856b02347c8806d01be03f47c48f9505a60ad4149845b22cd0bfe02a927c848b09142c98f9085ef0ad417b4245848a3e52155c2d923b5091623a82ab10d23e442ff81bb08c601b401284d31f0206bc3af86c923a2100c20283c5096212cc7c98f7d05fe11941228ac485573e441558f8901fa17fc0dd84630b9600942698f8101761694986833d07063e3c2048f97035e1d7c8e8884508050e0e7c885cb0b4a009405d82ab1f1203f498685ff037609dc8e8875f08ca20bc7c9433d85563e2407e808507ee179a199c2d508b6165c33b875f23a2483c3c9428d88b607a4259828d00221f7a194c467100d0bfe7c080bb03ce3dfc23288050a26153216fc4d31f02156438f428d83d212cc216427788b61d2a13acf910556210212bc2811f2a066e7c5832106660cbc7be82ff1f19065602080df11e201dc7c0829101fe3e220c7c017017612c42598f7d067a056209ecf7d03e20ca209cc3ab140501ae0f58768802f3e441c1801700d63e0200bcf9104ae3e140168027002e3e642738f890272134c7828597148504e600b8f9904ae3e14013802d00d63e0426984e71e0a0a2c7c4406b833620e409e806b1efa0b7c08189e0802f20e409e8f9100d63df416f8103005a02ec0c78f891f2a005c7c081e9133e3c1440384651f26023c2ed4017802e009c0c78f89027a01ac7be82571f0a20e416f8f910b3609dc7c6802d09a633a41d880ff1e0a119421b830b1a320a1c7c985fd0e9e3e0c36282c10272179200bcf9104ae3e142cd8839027a01ac7be82df002e07a413a8f80831f3e4412b8f850b3620e409e806b1efa0b7c146801703d23e042698f05070a3e5209ec8391f2201ac7be84b31f2e12c412b8f85031e3dfc081819503d207c409e8f811f1a134c2b187471e0a101c7cc8f930b360f147ca87110e9a43f44128f8a832b066c0358f7d04ae3e142bb8f8b06420e3c7c68f9109663e5c03482df0176476c34f870307161c2c14581948717095c7c2818f1efe01ac7be806905be00cc297838b1f0e08d415786df1f06498c15983a3228a3e22381c26d00fe1e121c7c06b1efa095c7c282df02060c941c7457780d63df416f8103071f066c8d74257871e3e440358f7d020600cc381858d080a1d3487e827b064237bc12b438f9f2a20e40c78f7f023e04740358f7d05be040c0198d571aaa0e3c78284d31f0207a42bb8f990b86066c13f8321235d15de7c8806b006609ec2bb82ab1f110e3e0358f7d09623e5441c82df020600cc1c7873703e23e3401987348e8f11a43488d1c880f1194494438f831e3dfc01a80bb011e000c7c9807908ca144c21786b70a9a10e4364855708d90a262c6827c833700cc046881a802f2d6c00b8406831f063c0cd419583023c120c7c1951f32063c7c2806b1efa07b40458f9105be040c41c8f9508b63e2c8d78321064a20547c6419b80d63df40c78f8503360c947c68321032a3e6405d828883373e2416787e90335065641c8f91071e06547c4438f80d63df40c78f85071e3e2c1928f8d0e8e02ec3d6438f871e3e423a3cf9108c601ac7be81ed01160b7c0818321107246ba0c7c03304fa00cc0c787358b4609ea218c69123c50e3e231819b80d63df404581ed02060b7c8d7418f9f1a3e441c1806b031e1cd441c859d1efa07b4045806905be00d400f8027005a00cc05d8d571aaa499c350819b21fa10c46fe84b108d20e3c3428555091e2efc13d438f871e49a47c34735a462021c2d0863502411c2e3d68f8886bb0a3c1ae8734886300cc415419585563e52035cf9100d63e64426802d004e02ec38580dd01be06547c281171efe0b7c2cd846308623e040f38fa48863037c13ac4d31f363c12035c855109a00b401380bb0e16037406f806b1f1a06547c282df006a17ec2fb858d0bfa3e4442f8f93086210e455b8f950642116c237874704e9217e426802d004e02ec38580dd01be06547c281171efe0b7c22f8fa503ce3e0426982711e09215603586911f192136016870b032a1eae41e8f8486630cc47c5470b80d63e340ca8f850e160a347c487ab1f151c2e7c881951f0a44c47c3870b108311a47cc470b8472385c2cd870b0ea22104422c3c5108711947c9484188ae100a41ec0bb051a0a3c7c488071e0901ae41c81171efe022c16f81ef032a3e1403587e924ce4a3c081803305623e1c11c881f06e61cb241cc1bb1f29206e1588f86832b19cc0ca4703806609f216fc2df006609ec16f87031f320b9412b41479036051a381c4690e05206e87f88668e070b7c013802d0066)))) (q (q (ReplayFast.packedGroup 6 0xcc622d899e864707a410642ff8a3a148c77942fb8c6e0c6418b91b885ef152492b42e387ce162a16fc3b9076e139c2f1424588ca091216ac09905722b2a167cb1316120f4c58542ab88aa146c92c844e853b0b0417f42918ef2454c3b2423984720a74396428b83ee0e62144c11103590a0e08881f303590a0607b827580b202d2138c4e3098909be27c82638cbe177a12ccbfd1665095e02f8055031109161e392588487025c0399158847b025c23285d2841307fc8e942018d82098a0ddc0730501066e3148b94832b1b54095418f898e0c8a0b2c5bd1469031e096896081870d9457140bf949a33da05dc2050aa5029631b86290689021e07c805b016e43845694077888e464a01dc1111199005e07782aa801f08ec6908261238e357a006c05d0b09001e0068321000e3e140ca8f7d001e021c5558f83076620d2006c0071f0a06547be82451e0a02fc007808701be005c05d800d1f120b4c16b8f871f1a090c8be80a50afe1ab2006c0071f0a003c0ca8f7d010e00347c6803b1f0e0ecc405403b801a3e340038f8502ca06547be82451e0a02fc04380df002e02ec12180a51efe1cec01d80411f060b0412f400d810e3e540038f8502ca06547be82451e0a003c06380c301be1b8403b86ad001a39ba052cd09055e44d428e80a4800f3e2c00782d51f120b847c682e31f3220541228f05010e037c0c78f8306f21ab48c6800f018e0c840038f90831f003c16a820882cb021c06880cb0f5609147828f950336080205fc00f010e03fc7c482d71f1a0b4c7c382d91f320b547c280c71f2202fc35682830962063c3a38f96817f021c07f8f89001e0b5c7c682d51f0a1c4c405400f8fd2003c05f8f8502ca168c1004165832a3df412b81bb04e21ad439186ad22fe003c05f8f85047a09647c4808719ce09bc19b833f1f2209d47c181651f0e090c16882ae82cb021c06f81650bfa180c54b8f9884eb021c67380cd0196005c6ab8d5504760a047c7828904ed09be0438257032a3df40f68f7f001e005c68482230dbd095e05f8f85047a06547be808701be091478280672346001402091af1f060c84555423d802e02ec6ab8d55011e022c7c98f7f226a143434140bf847a003c0ca8f7d010e037c1228f0504de3e2405f83a304ea1acc35a82570d3a1c8c7c082f503d20dcc20c4257875e3e2a05fc26f1f1208f400781951efa021c1228f05017602fc12b81e91f02339c7c883851f321a441ce4257847a095c04340bf832a3df404380df048a3c1404580bf1efe3ad48ad426f847a003c0ca8f7d010e037c1228f0501fe3e040f4915b1f160c841d682590116141212cc1951efa021c07f8f8103d2095e06f82451e0a019c95a423d810e0344065883c801f06547be808701be09147828f8d03e2003c6028f84801f06547be82451e0a021c0078f8901fe3e0412b8aab1f061ccc100c2451e0a2aac14a8f82801f095c1228f05001e0a4414582cf1f0608ec7c2400f810e037c1228f05032a3df47c681f1001e39e47c2400f84ae0914782800f00822aac7c1400f832a3df47c681f1048a3c14033808701be468c12b8f8d032a3df40468003001e3e1c1008f83047a0b3c12c86ad231a09bc5558f8484df0c9413742cf848a3c14145827b1f09096604380df048a01dc782420184ae06547be8f8d048a3c1414882011f0a0c943fe42018402095e12b82591f090ad62b1840684b309647ca428184761f0212cc24503363c1212bc1951efa3e340f8808701be09146028f04832b065412b8f84832b3e440ca917f1f2a0964258845b0b2e101212bc19522fe096425882451e0a095c2c68f910fd210120cac259010e091478282811f0a095c33386ad01be033406580171aae35540ca926b1f063e3c555823b06761f02140c6ad04eb0914782828f04e3021c06f824500fe3c1212cc017017605643e98f910b2e09647c482d5048a3c141458f910fd2021c06f827084b3005c05d815904b20cc47c642599f22005c05d81590fd20c8412c8f850b2e021c06f82451e0a0b8407f8f8103d60d7212cc017017619cc0ac4235899a133c6194087810e3e420ddc1e91f01021e7ca808703763e1416a82451e0a0a2c167845b0b2e09c20ddcf9500e6021c05d802504ea03720b2c2d305ed021e0438f88827b0a1c11a80410d32096435886b4810f091478280870b1a0bec04385971f21021e1228f05010e01cc7c2828f103a021c09e866900e6135403883491f22091478281651f2904f67c58087027a01cc40a85a4827b091478280731f0a0a3c03888391f1a0b8409e4087804a091478280170176355c6aa8087051e0a547c28f831f164c34555823b066a115c19588390f823e3c4d08f90810f0a0415a85a5056a0a0401280bb261a3e440438f95048a3c1401280171aae35540dd82df1f062aac11d86690f823e3c13b80430ea21adc34c42b5848a3c1415a82fb84ae3e1216fc2451e0a01045528842856b0a047cc82451e0a0b8c41c8f9108c609c2140c0250569091619e82810b1a3e441228f99004a01bc00b8d571aaa03f47c48f9508b60ccc7c2859f05be0a4c7c18f8b00aa2aac11d832b0072170c3e083bf079a3e3c2018f9323a21eba16fc281048a3e641998f850b3e167407e8f891f2a18147c8845b0b1a134c7c080bb1aae355417d8f7d05be19dc3af876323a2) (ReplayFast.packedGroup 6 0x41c0db83a901de47fc162820b20421bcc8c487a68487058c0bd902a83e73fac0f9400f8246047c012823b00aa01bc07e8d2115560a7400782e90b1a099477682b307ba0f9c454842f0206052c81b900d206a40847cf845f037a1ddc3a4918923f21e9c5079031202a07dc87a4147817a01bc02a823b004a047c4128409020a2aac19082651dda1bb41ee842f068e05ec0f8906f20d2207483640bd80de015411d811f104a102410381f10f3202f40a3810504762aac007832104ca0acc1ee8eed14ba10bc7e7881d1fa5051e08f8d47040e102402a806f066a40346f590351f3e40c4555829d020e01b4071882b2042207c22f9036817b0154204811f0f32081c11d882505d247fc4c982c5036a077405e85230a4e403481190312042445c30783bb07520d7c3f08bbd0b7e27a205ec58d0812047c3cc82e9017a081c0f8824304160d6c0a3926d209e433c37187550ea213f4433840521a6115c7084243840e07c437a882318ae090c21240bd817a03bc85884b310763fa20a3c1050812047c3cc820703e216341d4835b209242c42318af30b860ddc0a390b49047041437a86f318ae46240c98fe9064241447fc87a721491e6610381f121ae40e482b8105036e1e647ea82e9216e0ea4077820b0dea1bcc62b918903261e9c1908ff921551e660db80e3008a067404e82b3001d0d6e12184b3075242c219ac23b201a408c7cf901503ce0d6c1d4903103e74954815411f823e34846dd8055015e08ec037827b04ca160c41e411f847601bc012805504ca22a408e811f0b06208c77b8799081202bc0418335155607cc13e4243a06212cc86741f383e60f9c2e98eed107a090c8bc9182866b390c0c3863b066a2aaa178ca5f137e0bc450848239dee081c3cc8025081201540378aab10460dd4426c0af047609940c3858307ce1bb44548335023e18ec33e91930151208e5558321040e1e644118845056640c48578a5d058e3f32411caab0642081c3cc840905ce208c2e188452062433c86b90d3020a07a440e4845a4aa3fb2411c23b055a3bb413e4463a04642dc85890b91fd212cc2314799804a08ec02a806f022e208a1adc1b7008a0d6c3cc4843808a06f463c45c3878e0154037823b0b0a025c05784671556490491185c307ce0ab2217c42f08ce4b52420caab1dc60d3c7f68feb07711f4e22e860308e5118e231883a885f025c233842f0dda1f4a41ec3dd012622a408f8bbe90731e8c1a34835896620ea415c23b0b0a0c640578265030e160c1f383350c76123c8c9482587ce0992411c8a904c920762598146855b0154156481b83f21592100c201015120562b585cd0a0d202e63e84710b1120162258ac68ffb016c13247e986ce0d8c4b54101845604023f0ccb519f633942648ccc83e31f840f681e903e240fa3f0c7e103ce07bc80947e1a00e40123e9c073007209f413d848f159d170e233827d1c1e123c2e147af891e04823c5c0f30f151eb604a90f48f571eac4a085af12791eae2d885bd135d1e56037805325051e4e1b8836f24591e2609681da8f0b015c1fd476993160d944a74763a1fe166a1fbc08d05a6476a1e6c3f707991c7e38f909d11511d3e22888ed08991d2e2338e0e8e8f07fc8b4473b899e4472399c73316291cde4cd85b712691cd61ab81868e6716dc4e3471395da1c4c4c5472d8e5a0612092ccbb024a2cca38fc71f22191cb601a8023026d1c2e00d802700de1c2a392ca030b7a30aa38fcb7504ba162a38dd09d23711c4e0928be68e232bbc4c6812517d11c2e09b81888e07442423846ed8c6e0c648dc45dd986e177461c42e1980e0d8462942dd85c20b7483e419983fa06aa0b8c17103311b8631686250c6618e469246df9fc60d8c1b8898885f3046417c46c7a032145209ac64b0c8a2e42097c12f026a00e22cfc1e70b3d1a1e3338270851b03c414641af81e206ba327c64f0d0d1b16075917c8d631174479469988be3982339c43b0fc109be1a9826e840319ec100465f88b61e7a194c097065108de1598236874f460c1d3465581c2406a315c4d92501176e0db8852850319b42ed41d383a60a02141c1cb0505179e0fd914a8bcb01bc93245df83de1bb22edc64519c5175607b8ac68ba703dc76a42098a2608222d1c05f2249167e07188da8b3707b48934087858e021a2bfc5210ac915de15c915e8a5f010414a86988a4b18ac77d44d38bda4582203c407228110ae2939120880f134c5a584070855143613e8d211ddd0c0e181860e8a0b19ec41844d58cb638845558e7e871b11dc32484cf0cde1e243d987b10f7249743b886e50936442c25d83ff0ab601340f4812901e21b541c644d3a32e2c5a23ac75104ed101e459840688a715c436085a088572d242df89d6883311a49274407a44229da1fbc3f71a0e177468643f78b9e175468243cd9a1634442e68d0e876f146c21583e108a50ece08c831a87630f9c88643af97aa183a1d5c52509510e3e2b8918087170d8c54a425782a644fc12b92231bad0e1622d846e870701241ea86c7013d0de60a5834c867b0dec928433ba2320d5a17fc4690d220bfc10281df06760cf41bc80930b8a0d3c1d043798d221b021aec36313f90d268fd8b4e867f2f441b18b18867b0cec0398691040a11a41d0834f24f645442fd433b8d22461a19bc0e301c23cd2199c6912489)) (q (ReplayFast.packedGroup 6 0x1cc43b343df86b60eae1b18406871b01cc1adcbcb17a216ec4f54351a3762ea2197c03323990c2e5e18501099614dc5e2429986c62c2a143c67b0ee503fe07f8bc083c70d8461440d981b22f0a09dc365153d03fe1b08c2481b30d8461340d786c230aa066cbc106c62c2205bcbcb00e70d8c58940718b7a27aa037c32f1ff101961ef83aa8057006c058848f060214a44b081e10532484c2148e89006641da014c0ff0615006e427801b06aa006c27b88d2804f0f041ea401b8036200c3fc401b9c8e118c03980270a3212342a080b70036213c1a7851d0b520d6c33787b324ba033401483d10b563efa014c06f081d009e231801b109e0d3c032807310c20e8c014802710de215c423885d099e437c3d987b924ba1b9439d8ae907a200ac271885b13ba15740db838c805701bc206402980de38ec27780d7094e1042013c8bf00e6009c1b1889706e214a43ee4027909e118c00d834f10c2009c43f88eb0c96133c7f7846b12060dbc4598836804f213c0398463087214ac10f801b069e01943408861083a00ac013802900e2124405b831b0c76159c1b1889b10ea1e9444f407180e201bc271818502460d8c44d8875099e21ea00dc46300ca006c71d884f00e2138c217821f0e15006e03984630c86213c43986a310c20d6c06c866f0f721b9409d84ef18c2213c43986a306b619bc3d9925d00e201bc00d81830a3a048c21685d2827701c40378c6103150366430807100de131c266818b0972216a06bc0d901ae2fbc2a640738fca01ca00dc07100de009c00d8e5a819b1f9c1b8885a816f242c404407380e6170409d4073909e087c321806f24c2118c2ef88e9050e05e40f184a10bd2213c0f185c3019a01cc037801b016e17c41d683508be3170c20e82e30d06206472c44a1909e078c2e181b50746107403785e916f21a0c250881903d63664693803f116117a620e806f0056006c05886830c7e1fda143c41d0d0601cc037801b005226c46a68e85050e39aa2efc07300de170c3ea45d3905a215a09dc13b0fb1170e20e801b005226c434145c186ce0dc442544f789ee213c038806f045a062a2d5c90b221510b688e842c894301cc03786e68937116c200448f81620b42246c06510e6138c7144475817201e2231c4f520c510be038806f09c6062a216c49b11f10ef64a6896314e50d6e324864b10f90d1e11483bc866b18dc31686330c7238042d342f78c8247dc25085a285db15d411d858685d30bdc1ca897a855b2ac455a84cb1565014e0298084854320044c94299812640a2137c26f23da3b84645426f993e3b842dd8a2284d70dc44a4400f80aa08ec00785ab04be379c7644193832611d437140118fbe004421642658a1e1194921424d88ba0b6430185e8848719ac2628e7b0c6218e40f9411f8b6e047a100ca25195a16ec65441f785da0bcc56641358c9204d2050c459087a11b45a680a083e73ae491441f18b7e1ce208fcc1306c62d12007c00f0476047c69041479cf6269a092c67d0c76123c09241438d0e12248814125891a00e208fc05504ca15c44d340bda3ce1d72007c23b04fa07cc0418025081208ec02a806f155609bc12182ad07ba0f9c1f488a9244610bc12f8125058e0b144c9812d001e02f42e98845109902f609681b5020601bc02a8025048619a4190858d0242122c05e834702f607740f885230c1e1b043428143023e03c40a3813f18ae1bd43bc820b21a242ca0a3d02d203a40242ef8fda828707c4036845b028e050c8e8905f20163f7481785df203d050e37a814301e21de41059025075240ca0a3c13f05d21b8c3a8905f2152435482a85df2001050e808900f01e60fda08fd06520d618143f0400f847601bc01282ad11520f9c0928993025a0154204808303e62aac121800f017b49540c38cef03ee087c2f8839c801f08ec0378025055a22a4555805507ba488c1f38125132604b40f9811f0242122c00781b50cd2090c12f82c5020610bc190858d068e05ec0f8813f0db61b8c8c487510286417c83480bd1ff9050e82990d30f4e429a092c23b00de009415688a902060154555824307ba0f9c21792230b3a19a4190858d03e610240578125049a05ec0ba92550286048400781f10916051c1009002849b01bc01282ad00aa2aac12183dd244619a40f98083107108067fe8fff08be0ba2092caab055a01bc11d8025010607cc334805504860f74911825f024a05ec1a38cef0be2237c764412580aa08ec0378025155619a412182ad07ba097c1f3842f0b3a172c0578143024a17f4100879510823b22100c5fd0401050e41e867f0df20a82092c06f00aa2aac0128243055a0f74911866903e6020c41c823b00de009415688a90f122aac13783e9081207cc02a824307ba488c12f81030afa172c190858d07a20934135807502ea49541a781210f5e122c15882cd05ce21042f58125132e050c4be897f14aa262a0a1c36306c2255a092c1f10ff60944440845b05d2369c092833506f6050c73487c90e020d8c14c89c4866b1c4c73487c70f921df438082990b8227cc4f883c521b904966d381250e210ba641a813e824b369c09281971afd0a7626584cf1469003e0f9800f1fbd090e11d8eed04c907ce012823b00aa01bc13d8265029622a2007c23b0246047c00781f304860154412900d204640c40f89015066a) (q (ReplayFast.packedGroup 6 0x162c2c38eef07d618a4250827d0bc7052c2efc39d0699170e33787b324ba442c4bb8af706c22b7a24fc66f0f66497424f89908b5f32fc2db8a288b4b32cc2db8a268723059413c85b706c62c8a0a7c0bf010214340a7802506060a1a0a7c34f0722053c1a1459d8102493a2aed195081d09e65ee84cd17bd08d60078e20824b08d462084cb1869020628c80bf24de02046af83eb0ae219a401282fb0c7e388413c81248a33125433680ff017d14568ab82cc89df326450144bb8c6e11da24ac8b302750d1613e834488ef34841a643ef8b160f841f740ff874a03fa118c0d101b608c2092c1250a950cf623b833d24a6261223bc36117d90f7e28b868286db0db41ef847709291226012821488ef16dc244421586a2183a05fc215017e0b8623b88110b6e0b8223bc5af0b7a1ce21b6c66d0b5e16f43d5836d14150f7e62985b714110ef62348606842b02fc12188b3074e16f42db8abd1679069e10a851d034e374a1a3c3df0b86286a10cc477077902fe05f834f068e0e4410c4347848602fc1a78be3004a0b3c1a380dc8903120428c86c702221452253c02501b911de2de83a7874e0d8c1b789b6874f270c1b289b48457033c8e1419393822b0a05fc0bf0bc6090c012862b0456081430385eb0325032606483a68457178c05f84ef0486009434a85ed08ee053c89c840b24ea0f6c86c82790b3a08aa23bc2430bc602fc34a85ed09de009406e8083082508ae320826f094d064e2f6822a817f090c2f180bf1686009410280810456034414340bf8b4a09e412185e30102163419080250c021a542e585ed04561a8c09886130cde17e435586890f661ec43dc85df017e49743b886e50aba11dc5ff910b0976064c2ad46a3819e13d40d1881b0816104c402800f0c1e3a248b146958c0e090a2d2c695040a090c2f185a5010200945a1822a8d2b090c2f185a501020094300822b040649d2344c6ab0bf21b742ef422b8aa6155406e84f50456174a321cbd70f8d17a674c864285470a8c1a245df946616f46644131826205942de84119bca32f20b2ca27099a28a20a1c237055904c68ae84cb099e0592040c669004a054c27185df0d0e39ec24584870bd21f8c8a8923704f207e40a18081242a104409884708bf317e434a868906f62fac2de89f08c8b1a2458346138c8a184a321c9770c851a5650285bd1885191e50985bd18a9190e4e285bd15f9184e32485f999be16f451f45f185961ff416645e38e4a0d842f145e98c6a16822f1c36915b1089629182250ac916962f685a48a0f081406e42438a0e19b434585bd0b720d720abc1570485177e01285390a6a037404192608ba7145c2b245c989ea31422e2c27922a1141e2838c0b167d141e2df866d13ee0d8c34542df87260b7a244c36d13510a66244850680e74864038c07100e616f414c407180e22f2a2e1c5b7190d1706554836f163503360668fa685bf19941a782de8b570d8c4f545a98b5216ac21e843b1f8d16ae86284411f9116a67e590cd087e431a2d1d1a50bc5033633d883101990ba62a382e885ef14ec16740d98a46036200dc01b05ed164600d87ac8487006c1214125803604920f9c01b03e5050e00d81428b0b006c2d1412f803604ba2b3c01b0e3d14c600d871a84af006c12b42df80360b7a1d7c01b075d0bee00d82fa847b006c11e450780363b62280c01b22250ba600d82e8801b006c00644f780361f02273c01b0ed912e600d90f4848f006c12344a780362efa250c01b16e90e5600d8394891b006c92b44858036139a231c01b0b0910be00d9222885b006c2e243ef80360fba214c01b1151107600d8612871b006c674435b8036340a1a8c01b25b90c4e00d8b54844b006c112430b80361e8a167c01b22210a1e00d90f681bb006c06e4039803600e2137c01b0909078e00d8cc081ff17e44c7837115e1036600d91f4819b033416740d7962a0dc44cd40cd819a035c28e828681af035c07f826f01b20c2c0f1426f84de0b3e07f80d684df03342a080cd01ae14c463384fb0a3a0fcc8808eeb06c60b3a0f1c1e301ad036606c91bb04dd036613780d7019a18f433d836106ce229c4c740d786a22f2c0388bd2819b04ec06680d9061603fc06680d901ae0c2e33d90e1006e123c557892e8277078c09d429986c6271a0f1c36506c629a209dca8506de2b6206cc26f0c7a033433d90e101b203fe1b1895881b319ec31e90e101af25e41b88ad8819b03348dd80ff01b203348e580d703c610a461740d7978e10a45e740cd819a0a641f9830b01ae0d6c20e85eb237e0c4c5b4813a862717ac21685eb08f20c4c64d841b09fe1e045b486d707190c4e23c83d30bd6381c2de8b69228e287c20d856909fe428c3bf829f15020c4c3258704883b0d6c20e8c7b0b5e31da20ec35b083a31bc2d78c6c885b0d945b48a9c883b11e41ef8c9b192a15a420e85cb0b22381c5b48b8315520c4c3cb8d9a883b15a428343df8b7a16bc50e435b98ea31ac644835b190e17ac1ef435b883611e4646856b0c8e141c2e58e0716fe0c4c34a86d70b920a7c1ad43df86ca0d6e5b48aa281af0c2c14c80d716860d6a1c6cd9b15510d6e1b08c310b5e30b206bc0d706172f2c5e18bc717a60f4c23c8bcf08360c2c20e4299819a0d6c587826f071a0f7c214829906b510a620d83d308f238b4263841d95d2) (ReplayFast.packedGroup 6 0x204336802511660d5c09882470c7e159c84e803504fe334421a81a501b6115c8da839f0152254c307813512ce09e485f90bd1f8a10f407380bd08dd04d604080db073e15f42c585870c6a18a409a833d029a09c209ac3d1010246cc33787b324ba04f409a815f0fb616dc522413da18242fc842907b081204f47b241a5824a01c403e8025048e159c45981e30912183c15181a51f6642742c38e8903b20aaa123c07d0262089645982e083c7493c098c07d1166049403880250262159c2698e7f0c1e0a8c1a84131824a01f403880250c0e17b4307803706a2091c263822503c604c43188376848f01f430385cb168622cc12342ab8c6a18dc10181208547259c90d4279826a2c1a123c1710c89049603e8125019e034424441e3898e020409886670545049609280db004a0a1a092c07d024a085c0f1853d048e01c20f1c07d024a22cc5a1836c824b049492741358102057c2db89de824b01c403e825f1166009484e808103c604d43368d5f1cfe0d5c1e881250c1e181c1a8827b0582172c0fc82030e8a14cc7f6812304f2127c15587d709961f6a13cce690d561f1c92e827905574214813909f20ce42fc85d82db051909e613c8b5906fe0d842658b5684f347ac5b5412584be01f404088b303c6357c1e882791d32049213cc1350b86264212fc5e9116601f20f1c07d00e200940f18b430a6e0ba410b82e1048f3ecc0c985450a55085e0128351048d057e0af821684a3427413d8346846f189419a41e380fa01c4040866d11660d5c92784e3094e0ddc24581e3004207e409b84bc843332042a641a784a2165c053ca572126029c81d419385c60f9c1d8860f15a615cc1554143a2ba104205fc4791b6d01f603e83a70b6e120203ec07d00e249bc05f407d843201c40d18193010201f43008205073101f60c9807100fa0dcc6af8e7f07d6097c1768347028501f60c9808106e639fc5558347026a19bc3d88cd900fa0fec11b8b07235a46445334193832608640388081004a2d0c1d080bf09a6357c73f84a707a20fac0d3825f05da0d1c30385cb083e0ab41b2836f15b609e45718ae1080e1f14577441f826a19bc3d9925d0d562ca4574910b19a502fe1d385bd017e2b941b28a728743033c0688223074214021fdc88f16a60d9453f437980fa08dc2568a668327064c03890f906e701f411b83a70b7a29ca0c9cb4300e243e40c98219004a01c487c86070b9617b430782cf21c60dcc1bb81310d550dde333841e86e7131c3554171810205c41bc85bd0c8e0dcc1bb89e686f302044ef85bd02e10dce50085bd181d09ae1b9836714c90866038821924de2d0c6af8e7f07a20fac12f823b068e0de41358a7d14d62954536426b84d60dc44a88a5512950de61b7837312ba25b452a895a868f199c71042a3a2720cd420583cb07f501c615184af05461ccc03882a30cda114c293834680e30a8c25782a308ee0de4399807118e50de6151866d0a460d1e24a834680e30a8c3368071092a147426d87cd0b6e0a8c1bc8a1f142e15ac8ef44db86c62f32229c2a308a512ee28a82ca88ef0a8c23b44959f660e92240c5190b4911de399845386e21cda1bcc08113c616dc5c0434581ee0b3216fc48117dd0a7e2298a7906ca2baa04dc41b053e026c7e042a3854646ac2d7836317a10a8e24a80710cda2d0c07f40bf86c60dbc54640a587c24432040c02501020b7c05280bf05460d844e185bf15d50a8e4e285bf160502fe1b48bba814b020405f86070bde2d0c1a280a506f212ec2ce863f0cf619942c1802505f618ec5a18477023606ec151923d082512ee01282fb0c0e17bc5a1850d0bf10de60408379175102961a28081017e181c2f780251686199427780a5072e183c403840e814b44342ba827d014a12ec0b484da89df02041bc8081168613bc3994379804a0b7a1a2c081004a02fc5a186650b16161c31b857504fa0d148da84290bf20de42cec3970b3917e63328303072603742f1c20306990d160408b43068a1cca1bcc63706f10d1605f8081068a02045a184ee868b2d0c2c385750c6e19941c9834f068915768d3855c8bbb24c42df89688b3b12242ce44ef86d213ba2d7c5bf0b55169653a836515cd14661b78363151d114e1b78a92823f272c1b189ee81030204229811f0a3115764ea85b313b11466040845306ba16cc39c44db8c6e18a491e841486bb0d744ec411f8b7e047a257c66d1dca28842db8c92853b32d42df8165853a0592229c0bf0cd2114c040cc63017e020428c86691cfe08d427a841286f7136c2094281840a154210dc4a12219020610d8519017e02040a7c3e9095d02062ae814f01022c1c19e837b050216921bdc2810cde1ec466c84070d561f0c3268b0106f62b9a2d2c3630cde1ec466c83691c3619345db455d817e1464012866b02a6138c2ae8081029e16761d3807d15fd15765b9856687231794214840e8437146405f81d5029e020428c80bf04360cf4335815304e2184c435433d8722133c2658cd70b6e28d210dc0bf0a32053c04085f90c2615741e882810cde1ee437287b119b2170c2d285af1652193c3da85dd067a16dc10d455d829e020405f85190b3a17e469080db004a0bec31f910d0c6a18bc314855d0bc6159a052c57504fa0292309c02505f634848c38e9e8bf3167406d80bf0a32053c040802505f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4841908d0c0a183c19f451b849a3ee48448f470342146c06580d120ba0e3484183e18caa1abc8fc82bf0e1d0396841907307c248ac072451b887209347dc908d087a422c2208f9d210d06867dc8f47007a423422d80df08ce146435e86e90dea1d5c3af81c7210e0684236859f087210f4823820ba246422a0d0d08d01be155c1bb84fd09be10f48458513208e06e40f3820b06c2068226fc0df019e399404f869905e5071e0e387bc849b03d407c8f4721061b14846908901ea3d1c07b905d0a3203e4841845b01be034435686b50d6e1bdc39186c909be11cc2ab90f30e42421405d86850d224244173824c8a3312c425f81f1202d13b6258886689bf03e48418605211910b61ba83a9017a0ed4464413981ea0f4407b905d01f2420c84680d1019e032c20790f30c0a0cfc21681388903117427644678d3e19521f0cf47050a1aec83943b7801223c20e2c2b3057a0712179cff704d7084c845425fa4ee07a40b5901684b739940bb8ff6842706d40dc904702223b12108ce87208d078642880e50566071615c907316ca41f20d4ca5b2109032628985e6818f1d6c37880eb0ab208441798fa280f718bc01480a50b0e44341f3807b15a6379c30784df0a9e181419f407b80f60ff48c1407b8cfa18bc313867b015a496423386070b420ab403d40ad8152032492a81c4805318fc058802921c218bc0d2910c805714a43b9826a8053031c0588529042602b43a988491b960f841db81e10056096c26981a92262119c4978607005100ae015825e876f1d4c1f085291b9604b41f741a989020edc0d440c7818e025c90940c7843e031a14ec5810db20a7228ac3050c1d143628984348a0718d431b8120811b02343d4450181d2496c26544ef9d4a0bfa276c5ff08dd095627e854a849f0954276824f231e29ea276ca53049e2b02273d16f1d610c9e328872f064d138658683631789133e5b184cf0869134e12e825b0071001e003807888af18a431b84572379133e20f863f23c222cc09844cd93160d844ca43b3847e0eca120c63b0482047427344cb81d201fa25ec06d011e117c8ed44bb821e0f2c2c244af80c6017474444ad88b210ec39544a7808601e440980e920c1127e197824085db007c176449d8c0e1c3430744998a3a31a221bcfed2219031e05280c707df427401c825d07dd09be31a89a304dd0d161a284ba8763458c21b8554832f2cc44b58a7b163a2bb42039235032d0b8e31f82e30762029438e86350c5e18a42f2903c892b156c60e90e483e744342c3806303e50e2e3f48aed06e2262a1b2c38b14f60d94576438b86de0e2a247c6430c9d123659d8fb5164d12262a485470429120e06d85fa89033ea489a447787a61272206c993158e1032061c4e10185055618c815480cb120c032419b833613b20c7c18f18cd021e47e808688af45d41a6445388a616e44de4453937216fc55f41018106040220fd21f1f55028607380a088370d8c5e443f1869e1b3a155c3f107c60aaa1d6c0a9075a0712113c2270a46374a208d1f710150fee1b18a8887bf29bc1b28ae08187030c53843a78a8a123217bc53d05ed04c63c981308743122c33191fd226d0556332815485e3103c06641f783ee0bc21cfc51b22010e565ec841b17f50dfe0b7841282ab0e5c0aa834c86ef033c8cf42ef82f615920fbc1f718be07dc177437398062f9c2648bf082bf33e42da8cfa80b7016c0af4197832e140a1b6c67b1a490bbe1778a9a867b27fc60f85bb181905960b28a4b147a13245184193a36a064a19ac4690aa90cc69128af485f319f41ef429997b60a6401c42ed806a0fe216ac0cd23c50ab616a82ac85cf0b9c2ca859721950b9e844859321210b8603083f885b7038c8b64007807e00f400342d5992e41e465042c1a196165c84842ad99223272155c4a1085e377a0d4c1a900710a8e27d908e853f02446b1429d8c2a12720d1c1a3074909e62b3849484e303b403c4125824a2c7c2668b2084d714a4894849484bf00a4247424781e24662121c0e7108503ce07987d2844b03842bb40a381e2028a0f8c0e90661078e01a8cd0834b19fc37c40a58ae602920cec33905f105c60338baa827b07bc0ce411f85ce0b5205ec0ef0fe9028e22d87a080fb489c554407180fa01c42ae8363220e16cc0f8407180fa020403881e3034a094493780250ae214c409e8171053a43e46af83dd19a20f4408f80a3017a2c941b18be4823f020403881a503c6094401285710a6204f40b890f91abe0f7466883d124de16fc08f824306c627ec4fa89ed13e208944f94243939a101c4e889c9139e089620d870683c701f41d385bf053d02f635380bc83ab25ec2a38394834b01f4121417189ea148c1108c0116f1057e1638964827b057c03e85dd06ce04f42df89c282bf0dc41b1813d0b7e24ca09ec07d0dbd04d60b78564826309ac4a1836512a9049626784cb165502f66678498814719243258b8e80fb01c40518125029e02f4112807c824b028c03881d504bd02f603e88b3014601c49378b430c8202043368357017a149c0b8839b1d7a1a0a05ec07d1166028c038926f0bd1028e05e807d024a01c48948225017a01c4092807d225202c421c808111662d0c1cd8171036a0acc2fe866d06ae42fc7e280e701461b0c364846f08b642ea05ec125036a01f415985fd00e2) (ReplayFast.packedGroup 6 0x424206cc05f20ba00147a3805701ea3ee4006908f01a2102407e803b0c6e18b406c85a71336384c17340d9a106417484283b5251903460da81b90386411c7fb84a51fb100360028f4701ea3ee401d805f20ba033c00681b5037206ac823400d800a3d1c07a8fb90076000c02f905d00ea42343bc86fb0d92034400683c72112422c21e80a281a3423402f905d0076000c03a8559000a3d1c07a8fb901fa420c0e28974819710f41e3908a80eb07ac0f49085008f067480b400d81ea3ee401d862d0c72032c73a8e77008e01148398ff702261792002c05f00ea0034002818a817b070c10940bb896607c2002c03b00ea017c82e9089034203e48418067001a405c0f4908d08b6037c002869f07ee1b8483e400580ea0012006c07500ce017c82e80030076423406f80cf033a04640ac9085062e02ec7fb818d007e01e484486ad08b6068407c800d2106422c04780bc817700ec00180cf0232056418b819d210a017c82e908d019601840b08df9085e423c845808f08b202ec0da847107b60f8c16f82d4817707ac846878d0ef2031c37a908308ce03e47dc405f80be421c06580d1071a420c06783131f7203ec7a3908d07c210e421e8f9d2115017e06580d1071a420c06783131f7203ec7a3803b0c5a18e484680df1cea39dc22080bb208e1ef442881bd05660af47fb90730226017c2c28267077e15f443c40bb819e03441898fb9211a1104065838d210603ec7a3801110a1012627e80ba80230acc15c8010800742342588003210e01247a388130d5a45fc32f9088817723ec8454049a112000c84380f51f72012484684410962197c3a492d923f2137a001d08d00d6000a008d24d20f900167a3865509963ee407c90f2800712c401d908d0006001484784bf2112405c0088f4701e60adc82e90fd0b36411c10e81988023422401d80df01a2033c07e80fb210641740f4801105b20b4c848907d0d220924157839d116617da002c003000a131c01d862d0c72423407d905d0ab2131407d905d01ea3ee407e908300ae12c401d862d0c7242340658e751cee0ce408c9089010605747fb81c3008a209c84583c708c61794124811f05922ab455080d9128d001600184b1007642340678f4701ca41742ac8005202e0ce408c88b72112018415b869d0d4a134424980bb03ce411c7058bb881771d643bc4005a11a039482e855901be07a41c480e520ba07a4258803b211a037c3f587150b360c84002904718120e8c05d40e5896200ec06880cf06263ee432a86ad229e039480b859b208e06645dc82230a8247ca072c03b067208a41454003896200ec31b862d0c72423406880cb1cea39dc84280031f7203dc82e80fb071a3d1c84182d7020207bc82390890caa1ab48bf849b10ce0efc845850d048210e407241019e8e00f4841808901be0a5c46340f7a10a12c406f820703d603dc7a380fd21060ed416b8101211e12fc8448011202d040607b8f4701fa420c1d482d703d6000c7dc908d0ab2022416d88d10202231207bc1eb00063ee404484b1211a037c033803d01e6423c2ac80bb11e21ab4359914f0dfa1a741be859f1dba051482381b5130e405a001d08d01be03d407c80f71e8e420c82e83a903d603cc84782a90176000c06340f38a32422205dc559115900ee846803b00d7116c844403b83823ee4126908f041e3d1c07b905d211a156407c908300761814410403b807612c4175908703823ee407b905d041e3d1c84680cb1cea39dc01f80411fee41cc84481f1202e130c26084ba80770bac843824d211e083c7a381c11f7203dc82e908d0ab203e4841806701be033c0658e751cee422422d806b21220b6430180f3051a20843ad9017000600fc02080bd0dfa1e747fb9073210a079c0878341208e0f2c2c28511007501ae846908908b607047dc824d211e083c7a380f720ba03e4841806b11e2132c00180c701764212063c06703d602f4063406ba11a07047dc824d211e03dc82e855901f2420c06f86b30d3a02ec03590848177034434884310ba602ea175c1c104b704e47dc41c18382032c068825b20ba0e34841820f07c23d1a15fc4592115070606580d104b641741c69083041e3d1c8468439087a11048459087078e143482382bf03821c5a135ce751cee1a0a12dc20f1e8e00f4126908f211a156447886af0d661adc8fc869d0d92167c823825b210e09ac105c439087a082a135d08d01be033c732809f08da3fdc22c826a84b7083c7a3824d211e00f447886b70d921abc8fc908d0ab2033c2208783095a3994179421384263fda107d08901ea3ee404480fb20ba03f4841824d211e423406f825b210e149c21c843d21160f1c8c9850d09fa411c0dc81e7041e176c0cf8ff7021a146a107c45b00da1564377918501821b2435086f1035e0bac1074527a11a116c07d905d01ea3ee4126908f01461d7c3ae91d125b247e47328ff709be002420085238966146e0ae901689bf03d47dc80fb20ba39947fb80df019e027c26f81b5037213f4144904684b703ec82e80f51f72423422080a30ebe47443a088830b8e405c0ae8ff6849b423406f908900da116c1268fb90a3603f407d908320ba148c84384410092096c8428605070a1d7c3ae91d125b247e432f827709be12c417384fd0861096e07d905d01fa420c04480bd0d72096a291c51b0812)) (q (ReplayFast.packedGroup 6 0x4234000855906fe4172000d08d0142056c80b806b007a423c00084b3211100060508053210e01840249089000207b482381cb1fb102ce21e8fb8800300f4847908d000201fc35680b304e23d1a059c16f014300f4847908d20ba03c4050815d2112405c259845b03d201fc378875b1d1606bc33b83a30bfa3b8c841407fa2fe453c2008015028100260788003012202cc13a8439088e422c047845908da1d7c3ae869f25b223c403f9177001241cc2118ad3058a19e4841830b018e4212050c03d0826011a029c05320ba05bc023803d10c9014e1e8803d008e014c80b815d0829014e846803d211e028403e80530ebe028c8444053a11a00f4029908e814307a4846803d211e06d43bc86f500a747444419088807b42240b9905d02c2405c0f481771e8e019c84680f1008e138c22d80a100c2009405d9047011601648ed80172106014c7dc803d03721c5c1b588b0802f000c00b82d72122017e185908480a705dc7a3817320ba058480b81e9211a03c402384e303e2028403080bb208e022c02c86e9021a0f4425a84b709f2131c0248e7700a6132c356917f229e187c02f9073008203648458447078e0aec8c9850f079e37c206cc3c520be05c42c783150d2e1a4c74b8a3080bf07a456981b500be140202ccf471cee1a7c02c40bb9e8e019c10481ff211602ec34f865500fe3ee487987d5039e2b4a05dc02508b6000c3af84bd01ba11a48488481011a0b6421c843d20fa420c68a8fb8814305dc2078046810f1d8c32f407d800610e4220807384ea3ee202cc65500fe3ee48798053810e1f52023c0530176014c024807d02c2405c0f4807309ca000c0bb8f47008e421c0218067098e048c73b908d1026138435686af229e1a6c050805904ea20347ec84390206411c09f808b0cae036484584490ee5036637583c30ce623ec1eb83d50cea15a423c911d062a218a050d087211a071c7dc407d80a605dc7a38073008e421c0da908d00fa1ef47dc407d9cee07643b9407380a6012427d817302ee41747a380f32119014e03e805300e501f6847804900a631c4024804700a60284843908f1e8e010c1b4836f06e201f438b8fb90b160b1c93f908320fa03ac16980790d6a1c8c87982f480a7011c843800321d6354c84680530a9613f47a388130d5a1bac47d908b08ca482c9128552808f03640248047211e319c84484e10a4612cc80b815b04c60cc206cc049008e13ec84680bd067e393c2ff86c1212102f63038e4f08d2370c9274047a11212c402381771e8e05cc0b0905d01be405a05dc17320b9011e25880d92112012484780e51e8e011c21c80f721fa423422d810120ba02ec3a886b70caa0c747dc40bb81b24224030804910ce100484583bf08c60b842ba80bb0179040622d80a30ebe474434f83b70801011e84480490006497c1e3908b008e219c7dc874d03a62b1c0e7869d20ba06d482381e701f71de484640e580c2000c04240d9a112012408781112212405c823843901b212c42cd86e321fa1b24072908f01ee3d1c0b7905d0146423207bc2b721190396087901701b212c4844817302ee41747a380df83e2423206cc04905da0364884810f202e044408a908901be423c27d85e10cb2152c5648465249e0ab45d740df8966138206cc113009239d473b857117b647dc32d8c67054502ee08881cb1015012602490888143000c02940498092423c84680df01ca036423f84b10092423c84680a1202e1314335866301763d1c0b7905d0ab20a345888c8516fa0e1c186832681770adc05d90fd20ba166c141904681cb03640018d970a8614fc06e40df81be15640ad905c81bf03642588049211e423424984d102ba1a9415b8f4681b30124847908d01421384259901702b641742ac841b1621034632a86b30d6e1a7436480d10966405c0ad905d0ab2167c0519047087a143484540d1856e011c87e86a5211613442ac905d0a1a02f6823815b0b36405a050c049017a423400181330d5209d47dc80e71aa611fc84784932112102c209845b07d205bc0ae905d202e1a1c2ac8a51212a17f437f80a0817b04cc024908f211a124c00190890816104c22d83e507d22b1c0b7815d1f72417480b80e70ab212cc84a8cd5146a1bfc2dd80a18ebe11ca024c0a108720122050d08d094a421c24981771e8e010c40986af0d36009c844405f86c23172024d089094a421c846849300060f04099817704ea3d1c7dc80431026110471a86ae808f238c32a403b85660282008c0e70fda027a006c45d090a4242002c4410705000e01d908d01be000c02f905d00ea0014843820f1e8e129c02186ad0d5e1acc06091f90d3a003482380110f0622c41068fb90aae03e41bb908309fa0ea40cf9085021a011a008c0111f72001409c9086801b0014843805f041e3d1c25386ad0dd6003401d908d019e04740d68e8700910046002908700be083c7a384a70d5a1bac006905d0076423406781b9017a411c845811d035a13f447d400d836a0014843908d001a3d1c3de825a801b06d400290870076000c02f905d00ea423406f80fd01ea420c7dc84410f061afc361869d0d921ac484884ef0351001601d800300be417403a908d01be00147a380fd01ea015c8418fb9011200348478409211201b422d80d101b205dc7fb81db008a004404e86b9085a1bf484282d905fe) (q (ReplayFast.packedGroup 6 0x405c02fc1631e8d01260008ff7211e00ec823810703ce0a44846403b8a2607fc01d81b522d100ee846908f002a3ee423285131c22421c0008ff7092e013406490170e8e073482e8559048d0066224826a802b00047fb81c9000900460008ff7000f070c002c0051e8e01840008ff7000e041c823908d008a082c024400580c2005403180011fee001c0829017020e411c0fd8005211a0114001808502c6102482e908f0ab200442ff86052122420c194908b00760c22008d08d00c2000c00a8063000e00047fb8105202e0214844845b0812423c0b1905d008a02840658010802b00140019073002a0acc15e83092105005684680e700023fdc022809d0d7a4744030801900ae001c08390470126041480b8015000602140b1840920ba423c844855912ea116c20181eb00be0b9a00cc00500321c5c7a3405380c6104c1fa40198566000c184807c800f001c21c80611f3a0062003d08d2112001c847801901ce00047fb80450006027c36186c9014601ca00cc007211a039c0008ff7008a422c21e809f0d7a1b5409580011fee0114846908f211610f4073809f0d861b2422c846d0992209c844400780323d1c84680e700023fdc0228099000e014c38b4019898e01841e8908d01ce00047fb8057081205f482e816b202e422400c908b078e021c032807e810f07a4022879b233210e45c5407f812e001484680e70aae1194104904700fe11ac19f407f80023fdc0228003013e04f428390848033116c03480e7008a022421e83c5013e1e3c35e86b90daa315c00c86eb025249b41888423096a12dc2b7869680c3423484380011fee011484487830d7a1d048e88441010e0f0413b85ad07ad001684680e700023fdc022807f211e018484384970f06001435e80150329018603f908f0bfa423407380011fee011404c908908b6004421c843d2116025c1e380a120ba0aec28682652326411c25584fd01663d1c030800681670f1c26787848143116c0008ff7008a004421e908b087215640d787610d3a167c2869046810f116c043407fa11217f484680011fee011422d807f210e021e220801080ff01fc0018409069501fe2fe908d01ce00047fb80451e8e1ef4843865500921ab435b8439087a0304364908b012e0194844845b08e6155c1049193208e13f42ed806120b901f67a3907321060a1430d40778006111c563826b0a3a01da032c4b100ca10248448f4700fa4232032d08d00fe3d1c26c806480ff4224258807d80fa12fc80b407d800607c4039c23d20b901965fa8fb9078e422422d84b100023fdc02b83f508720194847807302c641747328b4d014501ce0008003047a061a032c0011fee05f40b5905d202e39940f4807f0d7101860008ff7037a041c35686af018247e40cf80011fee06f400181ef210a119420e835b00c1014e357883f0f7d010e0778a5a807b4724307402780023fdc10181f903fe405c82e9047036e0c8a006c81318b612b2000c0012111002602188f080030024063908f014200042ab800d0926147c2548115004e405c25990950eea45fc8a788670b36084484540278002003400480c717ee124c84380a10aae000c0ad90ef20ba411c0ae8f47008603a403c86af0d661a6c34e80270b3e10e4039400d814200347dc8053007a405a029c0530142000429080c7211e002484384b3211a1134043904702223a1a029c003014209d47dc800da11a031c8478009210e0284000855708b601f407380bb08da3d1c3af815d23a2220c80b40098012422400682bb211500360508003001220147dc80010a2e031c847855708be0f140068f4702ba405c0b784b320ba10040f480e300a61d3474181b921fa1a7482382731d160a241be81fd2109003622f80a1000600244028fb90caa1adc3648065211900268469089018e423c050800308b600343af875b0d3e002484580b31f7219547a3815d02de405c82e84b303d201fa059c44704e90036844800d0166031c22d80010aae03447a380ed08da10e4209925e81a3031c09a80008167031c847845b0142000c1e3908b00121d7c0328f47069605bc1ec905d158e02cc05140658002155c07680d9016611b2004c0c7211e0284000855723a21a7c43384b30a46405c7a3815b0caa41740048fb8801b4224063845b014200042ab800301a200d41e3806521162b1c7dc80e7087a00342368f470ebe03948e884ec81a3124c84480e101ca3d1c07680df01da031c847845b0002155c06c846d1f7210e406840e589264224063908f08b600042ab852309c213441f287750dfe45fc3af867710ce1014841908b05ce0ca4299874a81c3124c84480c7211e116c0008557096213443ba86ff22fe1d7c433908b0a5a119421a8e1108723ee4073846c801b195435b86c90d661a7435791f901c20284000855708da11648458e87012e078482390830b3e003482e40d98142423400182750002155c076806a818f00040bb8f470aae4224063908d08b603b405d9087094a036421c846d01bf01643af40d98176421c07680a10002155c0018ac724be3ee41e3865521161adc21e81e4818f13d400040bb814200042ab807d1026316c39540a1800239d473b895280d710e422382bf08d9018683e82252105014e0f48323096601fc37840498caa03843db4047824a123201ec10f1019000601e908f008e) (ReplayFast.packedGroup 6 0xe84690890022423c005800920ba00140b18f4700023fdc01f81f50962001c845845f01da003403c84c90d5e20fc00181590f96040c82381bf0255000e844800b00124174002801302c63d1c0008ff7007e03b403c86ad0d5e47e437584b1002a421c0018e751cee052c00b8fb9100a1a0a00bc00920ba002c0fa9089000e422c0008ff7048610f4823909b0d31004e84480050012417400580072116117c2ab908d00be0036004905d000e422c0008ff7007e03b40068079210e1adc364846d087210f42ea8fb88023002482e816700150016004905d0016059c0088f47036a12c4004905d0026088484480051f72423402e8015210d004e0088f470962002482e80130442002482e800b03ea005c005811b00023fdc01f81b500124174003908b21120f14036808f000a3ee404881cd208e423408380ed002a01e484386ad079219d41198038802f423c0da800920ba063c875854b000a12640e68fb88027104c008c00920ba058c005d0890012417480b8011001612cc0be908e8017002c80b80072116422443380011fee001c84583c508be000c73a87490e9a4b6487e84231222166c40b8321208e4214049830b0cf2380c925868f06d9004680b9089000e422c0008ff71e8e00fc009801110cd004e7a3800b202e422425884b3211e002482e856303f200047fb803f000e422c84483c508be423407680790d5a1adc8bf86eb0d92417c34c8423002611ba00ac00920ba07e4003908b08be204c07686ad0d6e268437586c90ce623ec41780138b9a13f48e090908017002c84640118e9a1d4487e86b708ea1092005c439000e422c004905d087a10ec7dc90870baa075c1354009800e422c0048459211900260049091002e421400a82070002000c009801900160b740088590803301b484440118406061a005c009212211a400b9085002a423c0008ff7000600447dc8091001606dc82381ff01b9002e0f580072116023c37e86f101f5002600480111f7100260049087002e42141728015211e4224036908d03d6001c845808f000603c42ac8fe70ede1b240da806b158d002600a908f000e422c0008ff7092e0024034800b202e006421d908c8033001c84583c300023fdc02683d50e7a1d0c37585d1084204ac27e81b5036e43bc8234009802a423c00b90850012004e078908c8013001c845808f03d60b940048f47078600047fb8497009a476c93b84610daa1d048f786f107aa10e421f8fb900a2264c8ff81b50566010c3b2908300263454152907c8013019c07491a10011005e00a908f211a000c0088fb901220c2c8489089000e422c1e285ff130647443af81ae802b00047fb803b1e8e00fc07480790d6e1b2435680c1229e1a7c01380072116422422f806d011e42340088fb900ba005480b810503d204fc37e801703fe0814823908507020d6200ac02700223ee402e8091211a005400c84e12112001c845845f078a00047fb803b1e8e00fc07480790d5a45fc20186530d6e1b2434f806d098e023c0018e751cee080c00b81e700ea07ac8239085022e1f2c185834121220f2c2cc8039046619d4084810b0e7e0ffa00bc091000e422c22f83c522fe100c036808f00061bf400b80dd210611a4848808d0bae41f4030846e8077009c00a80030695009e003908b2112117c1e280150032421c02480270eba1abc01d840300da081c047908d094e03c44178f4704be17f42c685d70bea4242024d087000e422c844845f00023fdc2ab908d01e210ec006846d1e8e1d743b091f90d3a39947dc82a1036a05ac19190168077006400a8007211642241e2845f0e9247443af80270aae4234078843b08d9009e0008ff7009a001c845908d0d364b6421d88fb07ae13f42be80cd0a9500668448007211600040138ff6802b4224003908b00023fdc00c84f5002a009e25884bf10ce019480b4019800e422c84483c508be01b40008ff7000610248468f4701e200fc03c802500b21ab4374917f08060b9c185908503d61fbc83e859103fe080c8239017036e0d641b090c8802b421c003908b211a10ec0789089002a411c0ff8019070a1d7c3ae91d125b209dc47d82e709fa470200cc025000617fc25c9090802b0094003908b211a10ec07880011fee01341e2845f00da023c0018107036e00147dc80190f16120400a9083212241cc185804f210a1cf440f867520fa08cc16182ae803306dc0f38107009a1d7c3b086d50d3a04a41b487f2802b001c845843b00060e143c585fd21060b1c184400780023fdc024905d002a001c7dc401580321194846804920ba00ec843801500023fdc01384b1097e422480b845b0f3e019687f926c804f422402480150002009c7a3899300ca157c0ee8513237d01960138f4713260124000820903ba14747744027a11a116c01d9087078201b4024905d01e200047fb804d082e204c4d086ad22fe030432f8653004e155c10490470116041c0f381b70e32067c1ac867521ba11ec187856d2229009e846803b210e204c359869d0092417407880970006009c06e406188723452024c003047900ee00a80011fee01dc7dc8065000a070c0de905d056a411a00ac03b002a00647dc403b8076008c8db403b9f3a421c23280011fee00ec8238107002a3ee48478003016a06d43b286d10182012482e8ee909fa067c05c81ed0da6)))) (q (q (ReplayFast.packedGroup 6 0xac0f1827880a33eec1478f10802f1c5c7a4401586f246ec035808b00ae181c0438303127e01c4897807d098e01441e88685074e01cc65c8ae90ece1dec00b805f06c6005202bc08b00ae104a045c0710b8101f6419830305d101d62d1821880d704ec207805780ae4434314808a80af015c346860680af183c30385ef01fa0c1449f8807011a0ff402891ff14c60f7402b81b1010e19ec31f83a7040601d403e858700e23bbc00184a1025a1da41b8806a80fb19ec38e807c811b198c0028445011719ec31f858b221a18d48ca4089872e178a00dd1d5025e15d4886801b0b0d01a640784e1193615ac034406d8cc21964407866506ae3c0c03640878a0a04c201fc03f1abd021631f841080ff44247d7831a80b30f4c12980590c2e18642c0879108ed01e6234920a8027121c0094077995e3294651876b194d01d6692832f056101ce039807900ea22cc03b83de80fb124431f849f072101e6597836317f101d65d88af880e701c412c807317f60d8c03a407786de0fea03ac073166216fc4e74073a38a3d82036c68d05cd01ae2038b1d12d62cc4576809b14f501a66328c7b018a326a033d28505a1002e414800b111901961ab880f0b5228940058b8880c301c41c5405f8ece1dec27f8432803b00742a485470912183c1678378803b007402f87bb072636342c386371739017e33d922f1f55007633d80070062007431f86070bd618ac1fa8ba5221a054c3488456807f0fac1ee842f0c7e15c401f829880bb01c45d6405b84761ff202cc25307a60c7c39387290d960a72029c30b0775014627582e2809f112c880404d89f200e2024c0e71955010e0898c7c807f15e42e2403b80e22d3a01cc5ab138d00ce57d8033167222cc061403380662bec71f8071167500ce4e880330b7e2cea019c033166a274426a85b5166d00d62b38155042900ce2dd89d0805f044c31b802907da202a013c0a507dd00960388c03004a2b8c1b48bb2804b0d5417e85e0802f2cc45968b1d10b2101a004c63f05f20022006c7090b0d00260138009004a003401a853b042900360178027001a46fc00b863f019e036c0ff8205040614f45b680a912a6183c9278e7f1abe016c01c8683114619a42af8033046a104a01cc07106ae052469884cc80670a6c3818184805f009c012802f0a7614f410a402f804e0024012800d237e00d410280a9005e120c303402f801a18fc73f8d5f0bb2196c8f28dc309aa097471084e906561f42013c009005e009c5a18032804f00bc01280090072009c1d8860d006900e60178071170d00be3038009005e478c038914d001a0cd40ff8483044e39fc01c829b23ca44cc0cb4039801200bc19a8483001a46fc01291e3061602a401c8e7f1abe2de42af913f00a500e631f8c18805f2d0c01282f7005d00d68f1828680670ec4307402f802e0eec199860a801314dc29a800d237e0094017924f0cce357c2b88e7f0a720034143860f01f203f4004837b227a373c8ea801a805f14d429c8214804f18fc716855f2201003676680170afe2284290863f001a181c05e84690ce217ec7108e7f1abe135492a832b004e1c7486c81ba801b068c290863f005e39fc17c86830c5e01ec2c48245001900be31f82f9084e2b4c307402780f62de200bc63f0ac20ebc307809722f21a0a00ac3951835004e31f838e801b114491c874e801709b400040099cfe189c11a80ac800f4984002c0050b16161c1f584091cf600940a684a0800b00940048007001e0d1c002830305d2120c1434005800e001407e860e800b001c0028055094214c428a40098c0e001e007805509c6001c04a8d87053e44ac0c8920502a61492003c00b0b060f741f483e7000a003c1a382a70c7e10a4269801509c6020c11f80711a52003c4078017079a001c0bd8257001a3e741168008800f0f344078055001e001c0ba813704ae06947ce8953001300246a54007879a203c0038d4b232638742734007800e004c21e8fd10b2e3ef200bc80f001e44dc01780271c06005a013c00f02f6009a017c00f02ea009e12b81d50019005e0ed8016802b020c185800b01060f9c1ee800509a634a40078347002a05ec0ba85f30a8215249048130802b0054002800b07ba134c4658130802b003c00583dd000a134c214823f068e0a9c00a4019901e05247f94015801a0ccc74f400d860e01c41ab880f03ee00042cb90ac8017002c02a800f005e02546c3829f134e44ac31b912d0321002e02a821b000b18fc153800f068e00142c1800b001a004420483a100aa00542f9835705cd003631f80050016160c1f3800f068e0a9c0064017834e26cc2da8940802b00b40198156801b10241d0800f002a05d40064015881205345b9862d0c4e122c90280830742003c0908017002a004200bcc510a161a0a00ac03509162dcc31681210a1a189c00a81d1081900562f98d4b00e217cc1e680098012001c009846b087a2e8c8b58a5e802742642cb90da801b17cc000800d002301c4407400d8b2a0b02005c00b11661c72005c63f000a10242c183a10916003c1a382a7240a01c44078357001e00042ca8419058100260af8a4a800f28942da8cac800b138c019814d028d000e06981ff0a0600e2000c00920ba4234005800101da017a000c0072116000c84488670ea21adc004905d001600047fb8e2500bd) (ReplayFast.packedGroup 6 0x662e48002802701c476b893704a6004a00ac021003e008c00a831b09220062002c005073d00760028ffa803700148704019800a18ea00bc0052201005601080230af5003e0028682801b394c003c003001a0a9c0069197001a00540cd8073001e30fc56e8007188e132400b848f07a213e42054017801a00040078c4f00e6173c6264007801a001c2798627241900560069197002a003c00684f90bb2281c2d88c4a802b003c00691971891003e1b0836915c1003603884328013464c2054007800e0d8c4af400793020dc45704005801245c400480070c120012004c009002e003431f826100aa26c40ba800700ce05a407a8d3d02f6003c001861d0c4a0c2c1a6801a801b005c004818100e2005c00480070c7e18f40068eb71cd60054149824f05963fe4037817b069e0074508400d803205442588123002e002434082ef001a05a40554019802e009c00c40159d0a188430e863d1dea169c00a40198012060400c4027898e005c00486810c3a188c0b481751b320bbc262800c803b001c76f8eb70752391200dc0090106005c0b48181000e18f439a899d00a500660ba8dbc802f001c751860f1d9618140038ea3001218fc310861d0c7a29441ae85a70526003c72a40098012001c3074009800a0024310861d0b4d002631f863d14a2001c340863f002e3acc00c823b003a016c1308ea908aa35bc00485f08033006400380171a66394414a835c8033001c00b8d331d66000c2c68eab081e104c00c80ed000e007472882950a5e1abc8fc801b1ade010455281b31d5d006e359869d000e05e40bf816d1b4a38ac6ea8e65038611ac1914019800e3a8c00bc58d002e00643028ef10006103c00d801d80c602ba00dc297000e246c31f863d1cce01045528ef90366361416882bd08a6093a00cc017052e0d7200bcd490c0a001c340863f06ba0a4c693823b015e016c130806308aa344c2f88d3f00133fe42208081001100562cb880e802728c41e98a24801b18fc31e8641008e05943ff825302863372003c0710c7a001c01b8364800f18f431f80070d15002e6118c1f0b9e306a004c63f0c7a0802003c3630679001631f863d14a1000e001800519d62ea2001c005240600140018b931751000e004800b000e035c0018004801700146a280070a110026003800909b62c52004c00509aa0332003c009000e0cfa004c005007200042d880b6800f16d401c400580e24862000d203000a000400a84d5093900161aa80bc80073a042a54001a13a22cc31f80050006001c06980db040a00242a1904301524464005807102920d5c13d8001002615c400682988027120c40785952185002e31f81f31d3e15c413e4009800622cc004854b00163a047d5400b8012000c2a5800701a600ac4598faa800f00240018007077a154a003c003000a002400385712276154433e8012800f000c002909d1166002c001909d1166001c038839b04fa0d5c00c4007a13a000c00288b304fa001a005c65d1b66178413e84bf0bbe0cea003c39d1d3d000e84e88b30496000c00e85490a8e01c419d827b0732393c300880f00160d4402b82ca80072d0c1258003000e364c16591b506a1001e90e824b059a0c0400191b5042d000e84e827d04963ecc00288b301a6036c2a281f903fe080c102806b208601c4003825d243a005c2b985830006113c0328e2d02f2393a00bd09d04fa19ec45980090bfa18fc159910d00da13dc31d91f704de01d42958439032600f402f80171c59001e10180cf213a161c2c58e890ae612bc40281d9000500160028007075e009c0028007005a46d400d8549042900b68da82030429009e84e8637168609f48da88b3036200f401a835700f9006e31b910d000a001c5a1862d075e181c19985cb1f660aec37085870c66009c016801b008600bc90f807f240601c4034402d8c6e443484e827d11663ecc00485fd0c7e0acc0c18185094613ec1a9831b00fe047421c8029009e005e026802d00a222044b8850904da005a016c02d0f9e21445488f211e463c54022804a805b00b40448031051e0c9478d8a5d1e1d00c60439081014e3edc7a1907f208a04f4024402d805a029c018835f12f100c679487171f4100b6147832504723c9478487f11e2d009e84e8b4304fa46d44598035238a159c10a8357022607e40c14007916600148da909d001200b4069831b003a107c2a640058c6e00348868639213a00240028093005a00c404b80d301aa022c18d85510c562b2400383f4800b001403c80090a9608ac31b8587221a18b431988b3004e01f41a58085076630440158faa810b00240c58183094a021474084fa80fb18dc2b38113023210da013c62d1166009c82582fb06ad009e31b910d0c5a18cc31f834b004e0d4c88b84f1223601fa013c637001a22cc004802b06ae0cb421791d500f900164599119000a0d5c17d80fe800b446431b800d221a161c319909d1166002400283a5011a0c6c01382ab026e054c557808f230e0d0a047c00f030608c41c68344811b0c64038839b046e09fc00c400589c6159c002814d0226062203cc00900f2181a045c0d301aa154a044d05b051e3cd2043c0f1066e3f0a02fc35709f6319c23e880e80af3c0c1ab80710002203c02b805f11e901f627d872c80d71994044405f84da485a02bcad504da276a015c67d0a3a)) (q (ReplayFast.packedGroup 5 0x3c6424a878700224974885914907a2357c02a4009803a17f41b1804f003a0d8c028805d00560164004800e8017016400e85fd00ba00641b18057004a00d40098045001633b2009c051003a17f41b1804f00560174004801d001f16d401e8010800f009423580308003001c0258013005e008425880330aae000433d80230082005401b8fb51736003a010c01d00a2001c01d800706c600cc01b8001005e155c00a8049008219ec02f8479002602fc00188150f02004436680290042110a01dc363008500ce282804b000d00be02e8023003e00ca011c363000f014402e801f000e0044000802f0b6a008a003c007005600ec33d803c800f004c0188061000200bc012846b0cf6001c02a85bb004500ee000804e800f01140128b791062001c0268b9a807314140304027a23e135c030402187a6015200ac033002a00ea007c007001d007e00c8060800f1474003401d80b6014a002c00500b600ea002c5fd0d160074002805b00c2017401d8021003e0042010c027004200da013c03b0082006433e8049004e497401c803d8052000a01cc4930086011c26e4027892600cc0248787004e00a40238f18805300fc12840278f0e124c0198c711e31007e2da801e8043053c001400580b6001c01380050075007600e803b004e0014003807b17090076459803d06c200e200ac46b0081001600986110082251401480208003000433291d700b5000602d86590bc2445c33d8b43000200140328067002a4714031867b0039019e88c805a80cb016c32c8065222d007600e83f8800b016c32c904b00090196278805a800b016c8d8805b0cb2178488b8001000a0fcc031c18105e1017e2a0800680b701744598050804300841b3803880b30d8c011405780e244ba02ac0711dad002e038800a80a701c41a4405180e20d92027c071067901360388372809701c43f4404980e221c2022c07117e1010e0388b2c808301c458e403d80e22c1201cc07115d900de0388b26806b01c4611403180e22f62017c071183d00b60388be6805701c4460402780e22d42011c07113fd0086038896a803f01c44ed401380e20eac60d4009803219ec33e8009043e008a004c021043e009c058801f0042087c01380b10c5e379c2c3867f001207740ba83b906ea465c0bb842b02ba048c00c86270cf618c40388ed1098a3b5c897807702ca016402340098042087c01380b10c5e18c48d48269003e379c8cb81270b0e00241a78e571fda004c76040098cfa19ec92583b90152060400440278cfe3a2411781de804319fc10f8021043e19f433d801900470fc41dd920705010086163927103bd007e33e91bf0759) (q (ReplayFast.packedGroup 1 0x60288007000a000400b852900c1001e03080070cf6006c000400786c60024005812300ba014400c801d004a00d4016804d008a087c4b08031000e) (ReplayFast.packedGroup 0 0xc002904b0001001617e800180ba000401c801f00020034000802704a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36375 : (runProg 6 (evenMask 217) (s36375,get4 s36375 0) p36375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h87 h90 h93 h99 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4133 u84 84) u93 93),Z7159,(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R (R Z5114 u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u36 36),(R (R Z5568 u93 93) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u52 Z2885 52),Z6248,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z182 76),Z4344,(R Z7573 u104 104),(R u76 Z182 76)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5210 u36 36),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2115 121),(R Z5688 u36 36),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z6428,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4614,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1224,(R (R Z5348 u90 90) u117 117),Z1224,Z1224⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5860,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3498,(R Z6674 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z592 76),(R Z4971 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1564,(R Z5449 u36 36),Z1564,Z1564⟩,⟨(R (R Z2585 u54 54) u58 58),Z6078,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,Z6886,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4172 u84 84),(R Z7233 u104 104),(R u65 Z22 65)⟩,⟨(R u76 Z797 76),(R (R Z5135 u36 36) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1893,(R Z5585 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2951 121),Z6296,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,(R Z4388 u93 93),(R Z7648 u28 28),Z270⟩,⟨Z1038,(R Z5251 u36 36),Z1038,Z1038⟩,⟨Z2171,(R Z5706 u36 36),Z2171,Z2171⟩,⟨Z3324,Z6492,Z3324,Z3324⟩⟩,⟨⟨Z436,Z4708,Z436,Z436⟩,⟨Z1341,(R Z5375 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2388 126),Z5968,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3548,Z6758,Z3548,Z3548⟩⟩,⟨⟨Z623,Z5007,Z623,Z623⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5505 u117 117),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6122,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3830,Z6919,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),(R Z7300 u99 99),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5167 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z5618,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6330 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4416 u93 93),(R Z7737 u28 28),(R u7 Z311 7)⟩,⟨Z1103,Z5301,Z1103,Z1103⟩,⟨(R u111 Z2228 111),Z5771,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3378,(R Z6540 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z515 u12 12),(R Z4919 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1386,(R Z5406 u90 90),Z1386,Z1386⟩,⟨(R u111 Z2439 111),Z6000,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3635,(R Z6799 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u30 Z660 30),(R Z5072 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u1 Z1663 1),(R (R Z5521 u36 36) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 (R Z2689 u36 36) 52),Z6170,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩,⟨Z3875,Z6976,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4286 u90 90),(R Z7418 u104 104),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5191 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z5651,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),(R Z6376 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4504 u36 36),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2276,Z5809,Z2276,Z2276⟩,⟨Z3428,Z6588,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z576 76),(R Z4945 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5426 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u111 Z2484 111),Z6042,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3692,(R Z6829 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R Z703 u94 94),(R Z5089 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1744,(R Z5546 u93 93),Z1744,Z1744⟩,⟨Z2839,Z6202,Z2839,Z2839⟩,⟨Z4072,Z7055,Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4142 u36 36) u84 84),(R Z7181 u99 99),(R u1 Z7 1)⟩,⟨Z774,(R Z5121 u84 84),Z774,Z774⟩,⟨Z1859,(R (R Z5573 u93 93) u117 117),Z1859,Z1859⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6258,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4360,(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z974 52),(R Z5227 u93 93),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u121 Z2123 121),(R (R Z5694 u36 36) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6448,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4652,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5352 u36 36) u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u111 Z2323 111),Z5867,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3505,Z6715,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z596 76),(R Z4976 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1574,Z5462,Z1574,Z1574⟩,⟨(R Z2611 u118 118),Z6086,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3760,Z6890,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4184 u84 84),(R Z7251 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R Z5150 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1899,(R Z5590 u36 36),Z1899,Z1899⟩,⟨(R u121 Z2955 121),Z6304,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,(R Z4396 u93 93),Z7674,Z289⟩,⟨Z1049,(R Z5256 u36 36),Z1049,Z1049⟩,⟨Z2183,Z5741,Z2183,Z2183⟩,⟨Z3339,Z6502,Z3339,Z3339⟩⟩,⟨⟨(R Z461 u12 12),Z4722,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5381 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),Z5976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3569,Z6766,Z3569,Z3569⟩⟩,⟨⟨Z632,Z5042,Z632,Z632⟩,⟨Z1614,(R (R Z5509 u36 36) u93 93),Z1614,Z1614⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6130 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3839,(R Z6927 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4256 u90 90),(R Z7348 u104 104),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z5173 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1959,Z5626,Z1959,Z1959⟩,⟨(R u57 Z3021 57),Z6350,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4423 u36 36),(R (R Z7750 u28 28) u99 99),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),(R Z5308 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2243,Z5778,Z2243,Z2243⟩,⟨Z3385,(R Z6548 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z520 76),Z4927,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1391,(R (R Z5412 u90 90) u117 117),Z1391,Z1391⟩,⟨(R u111 Z2446 111),(R Z6010 u104 104),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3644,Z6809,Z3644,Z3644⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5077 u84 84) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1694 65),(R (R Z5525 u36 36) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6178,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,(R Z6995 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4295 u90 90),(R (R Z7469 u99 99) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5196 u36 36) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5665 u36 36),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z3059 121),(R Z6384 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4554,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1187,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1187,Z1187⟩,⟨Z2280,Z5829,Z2280,Z2280⟩,⟨Z3445,(R Z6612 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z580 76),(R Z4949 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5432,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2512 57),Z6050,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,(R Z6847 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5102 u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z5550 u93 93),Z1752,Z1752⟩,⟨Z2850,(R Z6214 u104 104),Z2850,Z2850⟩,⟨Z4092,Z7064,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4154 u84 84),Z7191,(R u1 Z14 1)⟩,⟨(R Z783 u12 12),(R Z5125 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5577 u93 93) u117 117),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u57 Z2939 57),(R Z6268 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4372 u93 93),(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R (R Z5231 u93 93) u117 117),Z982,Z982⟩,⟨Z2131,(R (R Z5698 u36 36) u117 117),Z2131,Z2131⟩,⟨(R u111 Z3257 111),Z6460,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z5356 u36 36) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2334 111),Z5872,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3519,Z6722,Z3519,Z3519⟩⟩,⟨⟨Z602,Z4981,Z602,Z602⟩,⟨Z1585,Z5480,Z1585,Z1585⟩,⟨(R u52 Z2618 52),Z6106,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3782,(R Z6894 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4197 u93 93),(R Z7260 u104 104),(R u65 Z30 65)⟩,⟨Z808,(R Z5155 u84 84),Z808,Z808⟩,⟨(R Z1920 u117 117),(R Z5596 u36 36),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6312 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,(R Z4402 u93 93),(R (R Z7713 u99 99) u104 104),Z293⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5268,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2189,Z5755,Z2189,Z2189⟩,⟨Z3353,Z6512,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4905 u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1373,(R Z5395 u90 90),Z1373,Z1373⟩,⟨(R u111 Z2430 111),Z5984,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3608,Z6779,Z3608,Z3608⟩⟩,⟨⟨(R Z650 u93 93),(R Z5051 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1640,(R Z5513 u93 93),Z1640,Z1640⟩,⟨(R u52 Z2670 52),(R Z6142 u99 99),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3858,Z6937,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4264 u90 90),(R (R Z7378 u99 99) u104 104),(R u65 Z62 65)⟩,⟨Z877,(R Z5180 u84 84),Z877,Z877⟩,⟨(R (R Z1974 u104 104) u118 118),Z5631,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),Z6358,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4441,(R Z7778 u99 99),(R u71 Z322 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5314 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5794,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3412,(R Z6556 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z526 76),Z4936,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1427,(R Z5417 u90 90),Z1427,Z1427⟩,⟨(R u111 Z2451 111),Z6026,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3651,Z6814,Z3651,Z3651⟩⟩,⟨⟨Z687,(R (R Z5081 u84 84) u90 90),Z687,Z687⟩,⟨Z1712,(R (R Z5529 u36 36) u93 93),Z1712,Z1712⟩,⟨Z2828,Z6186,Z2828,Z2828⟩,⟨(R Z3918 u93 93),(R Z7021 u99 99),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4308 u90 90),Z7490,(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z5201 u90 90),Z940,Z940⟩,⟨Z2054,(R Z5673 u36 36),Z2054,Z2054⟩,⟨Z3107,Z6404,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z343 7),Z4568,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,(R (R Z5340 u36 36) u90 90),Z1197,Z1197⟩,⟨(R u76 Z2284 76),Z5838,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3469,(R (R Z6634 u99 99) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z584 76),(R Z4954 u36 36),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5438,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2535 121),Z6060,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,(R Z6851 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5106 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5557 u93 93),Z1758,Z1758⟩,⟨Z2868,Z6232,Z2868,Z2868⟩,⟨Z4114,(R Z7075 u99 99),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4166 u84 84),(R Z7220 u99 99),(R u1 Z18 1)⟩,⟨(R u76 Z790 76),(R (R Z5131 u36 36) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1876,(R (R Z5581 u93 93) u117 117),Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z6278,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R Z4380 u93 93),(R Z7626 u104 104),Z247⟩,⟨(R Z991 u28 28),(R Z5243 u117 117),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5702 u36 36) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6472,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),Z4700,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R Z5360 u36 36) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),Z5960,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,Z6733,Z3525,Z3525⟩⟩,⟨⟨Z615,(R Z4996 u36 36),Z615,Z615⟩,⟨(R (R Z1600 u87 87) u93 93),Z5498,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2625,Z6114,Z2625,Z2625⟩,⟨Z3806,Z6900,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4224,(R Z7283 u104 104),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z5160 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R Z5613 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z6322 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4406 u93 93) u117 117),(R Z7726 u104 104),(R u7 Z304 7)⟩,⟨Z1079,Z5289,Z1079,Z1079⟩,⟨(R Z2210 u47 47),Z5766,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3372,Z6532,Z3372,Z3372⟩⟩,⟨⟨Z493,(R Z4914 u84 84),Z493,Z493⟩,⟨Z1379,(R Z5400 u90 90),Z1379,Z1379⟩,⟨(R u111 Z2434 111),(R Z5992 u28 28),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3613,Z6794,Z3613,Z3613⟩⟩,⟨⟨Z654,(R Z5067 u84 84),Z654,Z654⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5517 u93 93) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u52 Z2677 52),(R Z6150 u104 104),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3863,(R Z6961 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4276 u90 90),Z7398,(R u65 Z66 65)⟩,⟨Z887,(R Z5185 u84 84),Z887,Z887⟩,⟨(R u7 Z1981 7),Z5646,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),Z6366,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4464,(R Z7822 u99 99),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5328 u36 36) u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2272 76),Z5799,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3422,(R Z6576 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z545,(R (R Z4940 u36 36) u90 90),Z545,Z545⟩,⟨(R u30 Z1449 30),(R Z5422 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2472,Z6034,Z2472,Z2472⟩,⟨Z3675,Z6821,Z3675,Z3675⟩⟩,⟨⟨Z696,(R (R Z5085 u84 84) u90 90),Z696,Z696⟩,⟨Z1739,(R Z5540 u93 93),Z1739,Z1739⟩,⟨Z2833,(R Z6194 u28 28),Z2833,Z2833⟩,⟨(R Z4058 u90 90),Z7038,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4322 u36 36),(R Z7512 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨Z958,(R Z5205 u90 90),Z958,Z958⟩,⟨(R u57 Z2089 57),(R (R Z5683 u36 36) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6416,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4590,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,(R Z5344 u90 90),Z1206,Z1206⟩,⟨(R u76 Z2288 76),Z5845,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3473,(R Z6654 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4967 u36 36) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1555,Z5442,Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z6068,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3729,(R Z6863 u99 99),Z3729,Z3729⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5110 u84 84) u93 93),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1762,(R Z5563 u93 93),Z1762,Z1762⟩,⟨(R Z2876 u87 87),Z6240,(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7100 u99 99),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4134 u84 84) u93 93),(R Z7163 u104 104),(R u1 Z4 1)⟩,⟨(R u111 (R u71 Z749 71) 111),(R (R Z5115 u36 36) u84 84),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1788 u36 36),(R Z5570 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2888,Z6252,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z185 76),Z4350,(R Z7578 u28 28),(R u76 Z185 76)⟩,⟨(R Z969 u87 87),(R Z5222 u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2117 121),(R Z5691 u36 36),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6432 u104 104),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z387,Z4638,Z387,Z387⟩,⟨Z1228,(R Z5349 u90 90),Z1228,Z1228⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5863 u117 117),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3500,(R Z6688 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z593 76),(R Z4972 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1566,(R Z5452 u36 36),Z1566,Z1566⟩,⟨Z2596,Z6080,Z2596,Z2596⟩,⟨Z3739,Z6887,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4176 u84 84) u117 117),(R Z7243 u104 104),(R u65 Z23 65)⟩,⟨Z798,(R (R Z5136 u36 36) u84 84),Z798,Z798⟩,⟨Z1894,(R Z5586 u93 93),Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z6298,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z271,(R Z4390 u93 93),Z7661,Z271⟩,⟨Z1044,(R Z5252 u36 36),Z1044,Z1044⟩,⟨Z2173,Z5715,Z2173,Z2173⟩,⟨Z3326,(R Z6494 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z440,(R Z4712 u117 117),Z440,Z440⟩,⟨Z1353,(R Z5377 u90 90),Z1353,Z1353⟩,⟨(R u126 Z2390 126),Z5970,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,(R Z6759 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z625,Z5015,Z625,Z625⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨(R Z2661 u116 116),Z6124,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3833,Z6920,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4244,Z7303,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R Z5168 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5619,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,(R Z6332 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),(R Z4420 u93 93),(R Z7740 u28 28),(R u7 Z314 7)⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨(R u111 Z2234 111),Z5774,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3380,(R (R Z6542 u28 28) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z517 u12 12),(R Z4921 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1388,(R Z5407 u90 90),Z1388,Z1388⟩,⟨(R u111 Z2440 111),(R Z6002 u99 99),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3637,Z6806,Z3637,Z3637⟩⟩,⟨⟨Z663,(R (R (R Z5074 u84 84) u90 90) u93 93),Z663,Z663⟩,⟨(R u1 Z1666 1),(R (R Z5522 u36 36) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6172,Z2735,Z2735⟩,⟨Z3880,(R Z6977 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4288 u90 90),Z7419,(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R Z5193 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),Z5652,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3056 121),Z6378,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4506 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2277 76),Z5810,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3430,Z6600,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z577 76),(R Z4946 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5427 u93 93) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u111 Z2487 111),Z6044,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3694,(R Z6832 u99 99),Z3694,Z3694⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5090 u36 36) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1746,(R (R Z5547 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2842,(R Z6206 u99 99),Z2842,Z2842⟩,⟨(R Z4076 u36 36),Z7056,(R Z4076 u36 36),(R Z4076 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4144 u36 36) u84 84),Z7182,(R u1 Z9 1)⟩,⟨(R Z779 u12 12),(R Z5122 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5574 u93 93),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6260,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,(R Z7591 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z5228 u93 93),Z976,Z976⟩,⟨(R u121 Z2125 121),(R Z5695 u36 36),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6452,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4666,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5353 u36 36) u90 90),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u111 Z2325 111),Z5868,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3506,Z6716,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z597 76),(R Z4977 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1577,Z5463,Z1577,Z1577⟩,⟨(R (R Z2612 u116 116) u118 118),Z6098,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3762,(R Z6891 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4188 u84 84),(R (R Z7252 u28 28) u104 104),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R Z5151 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1902,(R Z5592 u36 36),Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6306,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R Z4397 u93 93),(R Z7678 u104 104),Z290⟩,⟨(R (R Z1070 u87 87) u93 93),Z5263,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2185,Z5746,Z2185,Z2185⟩,⟨Z3341,(R Z6506 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z462 u12 12),Z4724,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R Z5383 u90 90),Z1369,Z1369⟩,⟨Z2396,Z5978,Z2396,Z2396⟩,⟨Z3570,Z6771,Z3570,Z3570⟩⟩,⟨⟨(R Z646 u93 93),Z5045,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 Z1620 30),(R Z5510 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2665 u99 99),Z6134,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3840,Z6928,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4258 u90 90) u93 93),(R Z7353 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z5176 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,Z5627,Z1968,Z1968⟩,⟨(R u57 Z3022 57),Z6352,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4432,(R (R Z7753 u28 28) u99 99),(R u71 Z318 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5309 u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2245,Z5781,Z2245,Z2245⟩,⟨Z3386,(R (R Z6550 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z522 76),Z4928,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1392,(R (R Z5413 u90 90) u117 117),Z1392,Z1392⟩,⟨(R u111 Z2448 111),(R Z6012 u104 104),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3645,(R Z6811 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z679,(R (R Z5078 u84 84) u90 90),Z679,Z679⟩,⟨(R u65 Z1695 65),(R (R Z5526 u36 36) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z6180,Z2825,Z2825⟩,⟨Z3885,(R (R Z6996 u28 28) u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4300 u90 90) u117 117),(R Z7470 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z5198 u90 90),Z917,Z917⟩,⟨Z2044,(R Z5666 u36 36),Z2044,Z2044⟩,⟨(R u121 Z3060 121),Z6386,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4558,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R (R Z5337 u90 90) u93 93),Z1191,Z1191⟩,⟨(R u76 Z2281 76),Z5831,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3446,Z6614,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z581 76),(R Z4950 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5433,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2518 57),Z6052,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,Z6848,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5103 u36 36) u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z5553 u93 93),Z1754,Z1754⟩,⟨Z2856,(R Z6216 u104 104),Z2856,Z2856⟩,⟨Z4100,Z7069,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4156 u84 84),Z7193,(R u1 Z15 1)⟩,⟨(R u76 Z785 76),(R Z5126 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5578 u93 93),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u57 Z2940 57),Z6272,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4374 u36 36) u93 93),(R Z7612 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z983 52),(R Z5232 u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2136,(R Z5699 u36 36),Z2136,Z2136⟩,⟨(R Z3259 u128 128),Z6464,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5357 u36 36) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2336 111),Z5954,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3521,(R Z6724 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z605,(R Z4987 u117 117),Z605,Z605⟩,⟨Z1586,Z5483,Z1586,Z1586⟩,⟨(R u52 Z2619 52),Z6108,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3799,Z6895,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4200 u93 93),Z7261,(R u65 Z31 65)⟩,⟨Z811,(R Z5156 u84 84),Z811,Z811⟩,⟨(R Z1921 u117 117),Z5608,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),Z6314,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R Z4403 u93 93),(R Z7714 u99 99),Z294⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨Z2198,Z5756,Z2198,Z2198⟩,⟨Z3355,(R Z6514 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4907 u84 84) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1375,(R Z5396 u90 90),Z1375,Z1375⟩,⟨(R u111 Z2431 111),Z5986,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3609,Z6780,Z3609,Z3609⟩⟩,⟨⟨(R Z651 u93 93),Z5054,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1649,(R Z5514 u93 93),Z1649,Z1649⟩,⟨(R u52 Z2671 52),(R Z6144 u99 99),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3859,(R Z6939 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4266 u36 36) u90 90),(R Z7383 u104 104),(R u65 Z63 65)⟩,⟨Z879,(R Z5181 u84 84),Z879,Z879⟩,⟨(R Z1975 u118 118),Z5638,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3032 57),Z6360,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4444,(R Z7782 u104 104),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2269,Z5795,Z2269,Z2269⟩,⟨Z3413,(R Z6566 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z529 76),(R Z4937 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1430 76),(R Z5418 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u111 Z2452 111),Z6028,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3661,Z6817,Z3661,Z3661⟩⟩,⟨⟨Z689,(R (R Z5082 u84 84) u90 90),Z689,Z689⟩,⟨Z1729,(R (R Z5530 u36 36) u93 93),Z1729,Z1729⟩,⟨Z2829,Z6188,Z2829,Z2829⟩,⟨(R Z4050 u84 84),(R Z7022 u104 104),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4310 u90 90),(R Z7491 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z941,(R Z5202 u90 90),Z941,Z941⟩,⟨(R Z2055 u36 36),(R Z5678 u36 36),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6408,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4570,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1200,(R Z5341 u90 90),Z1200,Z1200⟩,⟨Z2285,Z5840,Z2285,Z2285⟩,⟨Z3470,(R (R Z6636 u99 99) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z585 76),Z4959,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5439 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),(R Z6062 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,Z6855,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5107 u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,(R Z5558 u93 93),Z1759,Z1759⟩,⟨(R (R Z2873 u87 87) u117 117),Z6234,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨(R Z4121 u84 84),Z7078,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4168 u84 84),Z7223,(R u65 Z19 65)⟩,⟨(R u76 Z791 76),(R (R Z5132 u36 36) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1879,(R (R Z5582 u93 93) u117 117),Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6280,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z267,(R Z4382 u93 93),Z7629,Z267⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5703 u36 36) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,(R Z6476 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),Z4702,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5361 u36 36) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2382 126),Z5962,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,Z6736,Z3545,Z3545⟩⟩,⟨⟨Z618,(R Z4997 u36 36),Z618,Z618⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5499 u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2632,Z6116,Z2632,Z2632⟩,⟨Z3818,Z6901,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z35,Z4230,Z7294,Z35⟩,⟨(R u65 Z840 65),(R Z5162 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,Z5615,Z1925,Z1925⟩,⟨(R u121 Z2964 121),(R Z6324 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4408 u93 93) u117 117),(R (R Z7734 u28 28) u99 99),(R u7 Z305 7)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨(R Z2212 u47 47),Z5767,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3373,(R Z6534 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z509,(R Z4915 u84 84),Z509,Z509⟩,⟨Z1381,(R Z5401 u90 90),Z1381,Z1381⟩,⟨(R u111 Z2435 111),Z5994,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3620,Z6795,Z3620,Z3620⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5069 u84 84) u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5518 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u52 Z2679 52),(R Z6152 u104 104),(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3864,Z6962,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4278 u90 90),Z7411,(R u65 Z67 65)⟩,⟨Z897,(R Z5186 u84 84),Z897,Z897⟩,⟨(R u7 Z1984 7),(R Z5647 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z6368,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4472 u36 36),(R (R Z7826 u99 99) u104 104),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2273,Z5804,Z2273,Z2273⟩,⟨Z3424,Z6580,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z573 76),(R Z4942 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u30 Z1450 30),(R Z5423 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6036,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3689,(R Z6822 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5086 u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1740,(R Z5541 u93 93),Z1740,Z1740⟩,⟨Z2834,(R Z6196 u28 28),Z2834,Z2834⟩,⟨(R Z4060 u90 90),(R Z7046 u99 99),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4332,(R Z7522 u28 28),(R Z164 u36 36)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5206 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),(R Z5685 u36 36),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6420,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4594,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1207,(R Z5345 u90 90),Z1207,Z1207⟩,⟨Z2289,Z5850,Z2289,Z2289⟩,⟨Z3475,(R Z6656 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z589 76),(R Z4968 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1557,(R Z5444 u36 36),Z1557,Z1557⟩,⟨(R Z2556 u117 117),Z6070,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3733,(R Z6868 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z5564 u93 93),Z1763,Z1763⟩,⟨(R (R Z2877 u87 87) u117 117),Z6242,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7106,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4136 u84 84) u93 93),Z7173,(R u1 Z5 1)⟩,⟨(R u111 (R u71 Z751 71) 111),(R Z5118 u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1790 u36 36),(R Z5571 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u52 Z2897 52),(R Z6254 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z190 u84 84),Z4352,(R Z7588 u28 28),(R Z190 u84 84)⟩,⟨Z971,(R (R Z5223 u36 36) u93 93),Z971,Z971⟩,⟨(R u121 Z2119 121),(R Z5692 u36 36),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,Z6434,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),Z4640,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5350 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z6713,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z594 76),(R Z4974 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1569,Z5459,Z1569,Z1569⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6082 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3756,Z6888,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4180 u84 84),Z7244,(R u65 Z24 65)⟩,⟨Z799,(R Z5146 u84 84),Z799,Z799⟩,⟨Z1897,(R Z5587 u36 36),Z1897,Z1897⟩,⟨(R u121 Z2953 121),Z6300,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,(R Z4392 u93 93),(R (R Z7668 u99 99) u104 104),Z287⟩,⟨Z1046,(R Z5253 u36 36),Z1046,Z1046⟩,⟨Z2177,Z5723,Z2177,Z2177⟩,⟨Z3328,(R Z6496 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z459,(R Z4716 u117 117),Z459,Z459⟩,⟨Z1358,(R Z5379 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z5972,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3551,Z6764,Z3551,Z3551⟩⟩,⟨⟨Z626,Z5036,Z626,Z626⟩,⟨(R u30 Z1608 30),Z5507,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6126,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3835,Z6923,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,Z7320,(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5171 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1955,Z5624,Z1955,Z1955⟩,⟨(R u57 Z3019 57),Z6334,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4421 u36 36),(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨Z1108,(R Z5303 u117 117),Z1108,Z1108⟩,⟨(R Z2239 u99 99),Z5776,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3382,(R (R Z6544 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R Z518 u12 12),(R Z4923 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,(R Z5409 u90 90),Z1389,Z1389⟩,⟨(R u111 Z2443 111),(R Z6004 u99 99),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3641,Z6807,Z3641,Z3641⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5075 u84 84) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1672 1),(R (R Z5523 u36 36) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6174,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3881,(R Z6992 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,(R Z4290 u90 90),(R Z7437 u99 99),Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5194 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5661 u36 36),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3057 121),Z6380,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4508 u36 36),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R Z5334 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2278 76),Z5814,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3441,(R Z6604 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z578 76),(R Z4947 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5428 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6046,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3696,(R Z6839 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z705,(R Z5097 u84 84),Z705,Z705⟩,⟨Z1749,(R Z5548 u93 93),Z1749,Z1749⟩,⟨Z2848,(R Z6208 u99 99),Z2848,Z2848⟩,⟨Z4082,Z7059,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4150 u84 84),(R Z7183 u104 104),(R u1 Z12 1)⟩,⟨(R Z780 u12 12),(R (R Z5123 u84 84) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5575 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6262,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z977 52),(R Z5229 u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u121 Z2126 121),(R Z5696 u36 36),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u111 Z3254 111),(R Z6454 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4680 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5354 u36 36) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2330,(R Z5869 u117 117),Z2330,Z2330⟩,⟨Z3510,Z6718,Z3510,Z3510⟩⟩,⟨⟨(R u76 Z598 76),(R Z4978 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1578,Z5472,Z1578,Z1578⟩,⟨Z2613,Z6100,Z2613,Z2613⟩,⟨Z3763,Z6892,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4190 u90 90),(R Z7258 u99 99),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),(R Z5152 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1918 u117 117),(R Z5593 u36 36),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2957 121),Z6308,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,(R Z4398 u93 93),(R (R Z7690 u28 28) u99 99),Z291⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5265,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2187,Z5750,Z2187,Z2187⟩,⟨Z3351,(R Z6508 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z467 76),Z4728,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1370,(R Z5388 u90 90),Z1370,Z1370⟩,⟨(R u111 Z2428 111),Z5980,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3572,(R Z6772 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z647,(R Z5047 u117 117),Z647,Z647⟩,⟨Z1637,(R Z5511 u93 93),Z1637,Z1637⟩,⟨(R u52 Z2667 52),Z6136,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3841,Z6933,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4260 u90 90) u93 93),(R Z7358 u28 28),(R u1 Z44 1)⟩,⟨Z864,(R Z5177 u84 84),Z864,Z864⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5628 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3029 57),Z6354,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4434,(R (R Z7754 u28 28) u104 104),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5310,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2248,Z5786,Z2248,Z2248⟩,⟨Z3388,(R (R Z6552 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z523 76),Z4931,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1393,(R (R Z5414 u90 90) u117 117),Z1393,Z1393⟩,⟨(R u111 Z2449 111),Z6014,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3647,Z6812,Z3647,Z3647⟩⟩,⟨⟨Z680,(R (R Z5079 u84 84) u90 90),Z680,Z680⟩,⟨(R u65 Z1703 65),(R (R Z5527 u36 36) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,Z6182,Z2826,Z2826⟩,⟨Z3886,(R Z7004 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4304 u90 90),(R Z7474 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z5199 u90 90),Z926,Z926⟩,⟨(R Z2052 u36 36),(R Z5667 u36 36),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3071,Z6398,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4562,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R (R Z5338 u90 90) u93 93),Z1193,Z1193⟩,⟨Z2282,(R Z5832 u117 117),Z2282,Z2282⟩,⟨Z3447,Z6628,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z582 76),(R Z4951 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5435,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2522 57),Z6056,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3712,(R Z6849 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5104 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5554 u93 93),Z1755,Z1755⟩,⟨Z2857,Z6218,Z2857,Z2857⟩,⟨Z4104,Z7070,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4160 u84 84),(R Z7197 u104 104),(R u1 Z16 1)⟩,⟨Z787,(R (R Z5128 u36 36) u84 84),Z787,Z787⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5579 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z6274 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4376 u36 36) u93 93),(R Z7614 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z986 52),(R Z5233 u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2140,(R Z5700 u36 36),Z2140,Z2140⟩,⟨Z3317,(R Z6466 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),Z4692,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R (R Z5358 u36 36) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2346,Z5956,Z2346,Z2346⟩,⟨Z3522,Z6731,Z3522,Z3522⟩⟩,⟨⟨Z606,Z4989,Z606,Z606⟩,⟨Z1589,Z5487,Z1589,Z1589⟩,⟨(R u52 Z2620 52),Z6110,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3803,(R Z6896 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4206 u36 36),(R (R Z7273 u99 99) u104 104),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z5158 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u117 117),Z5610,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6316,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R Z4404 u93 93),(R Z7718 u104 104),Z295⟩,⟨Z1077,Z5278,Z1077,Z1077⟩,⟨Z2204,Z5758,Z2204,Z2204⟩,⟨Z3357,(R Z6516 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4909 u36 36) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1376,(R Z5397 u90 90),Z1376,Z1376⟩,⟨(R u111 Z2432 111),Z5988,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3610,Z6781,Z3610,Z3610⟩⟩,⟨⟨Z652,(R (R Z5057 u84 84) u90 90),Z652,Z652⟩,⟨(R Z1653 u94 94),(R Z5515 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u52 Z2673 52),Z6146,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3860,Z6942,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4272 u90 90),Z7384,(R u65 Z64 65)⟩,⟨Z882,(R (R Z5183 u84 84) u117 117),Z882,Z882⟩,⟨(R (R Z1976 u104 104) u118 118),Z5642,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),(R Z6362 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4448,Z7783,(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5325 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2270,Z5796,Z2270,Z2270⟩,⟨Z3415,(R Z6568 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z531,(R (R Z4938 u90 90) u93 93),Z531,Z531⟩,⟨(R u76 Z1439 76),(R Z5420 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u111 Z2453 111),Z6030,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3663,(R Z6819 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z691,(R (R Z5083 u84 84) u90 90),Z691,Z691⟩,⟨(R Z1734 u36 36),(R Z5537 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2830,Z6190,Z2830,Z2830⟩,⟨(R Z4052 u84 84),(R Z7027 u104 104),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4314 u93 93),Z7501,Z141⟩,⟨Z942,(R Z5203 u90 90),Z942,Z942⟩,⟨(R Z2056 u36 36),(R Z5681 u36 36),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6410 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4582,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1203,(R Z5342 u90 90),Z1203,Z1203⟩,⟨(R u76 Z2286 76),Z5841,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3471,(R Z6638 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z586 76),Z4961,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1553,Z5440,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6064 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3725,(R Z6856 u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5108 u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,(R Z5561 u93 93),Z1760,Z1760⟩,⟨(R (R Z2874 u87 87) u117 117),Z6236,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4123 u84 84),Z7095,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4170 u84 84),(R Z7231 u99 99),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R (R Z5133 u36 36) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1885,(R (R Z5583 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z6292,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,(R Z4384 u93 93),(R Z7633 u28 28),Z268⟩,⟨Z1027,(R Z5248 u36 36),Z1027,Z1027⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5704 u36 36) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z6478,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1305 30),(R Z5371 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2384 126),Z5964,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,Z6751,Z3546,Z3546⟩⟩,⟨⟨Z620,(R Z5000 u36 36),Z620,Z620⟩,⟨(R (R Z1603 u87 87) u93 93),Z5500,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2652,Z6118,Z2652,Z2652⟩,⟨Z3823,Z6904,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4232,Z7295,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z5163 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z5616,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6326,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4412 u93 93),(R Z7735 u28 28),(R u7 Z306 7)⟩,⟨Z1088,Z5298,Z1088,Z1088⟩,⟨(R u111 Z2216 111),Z5768,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3375,(R Z6536 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z512,(R Z4916 u84 84),Z512,Z512⟩,⟨Z1384,(R Z5403 u90 90),Z1384,Z1384⟩,⟨(R u111 Z2437 111),Z5996,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3632,(R Z6796 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z657,(R Z5070 u84 84),Z657,Z657⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5519 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u52 Z2681 52),Z6154,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3866,Z6970,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4282 u90 90),(R Z7413 u28 28),(R u65 Z68 65)⟩,⟨Z909,(R (R Z5187 u84 84) u117 117),Z909,Z909⟩,⟨(R u7 Z1987 7),(R Z5649 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),Z6370,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4496 u36 36),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1143 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2274,Z5805,Z2274,Z2274⟩,⟨Z3425,(R Z6584 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z574 76),(R Z4943 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u30 Z1455 30),(R Z5424 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6038,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3690,Z6823,Z3690,Z3690⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5087 u84 84) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1741,(R Z5542 u93 93),Z1741,Z1741⟩,⟨Z2836,Z6198,Z2836,Z2836⟩,⟨(R Z4066 u93 93),Z7047,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4334,(R Z7568 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5207 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2099 57),(R Z5686 u36 36),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6422 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4598,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R Z5346 u90 90),Z1222,Z1222⟩,⟨Z2295,Z5854,Z2295,Z2295⟩,⟨Z3489,Z6660,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z590 76),(R Z4969 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1558,(R Z5447 u36 36),Z1558,Z1558⟩,⟨Z2560,(R Z6074 u99 99),Z2560,Z2560⟩,⟨Z3735,Z6884,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5112 u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R Z5565 u93 93),Z1764,Z1764⟩,⟨Z2878,Z6244,Z2878,Z2878⟩,⟨(R Z4131 u84 84),(R (R Z7153 u99 99) u104 104),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4140 u84 84),Z7179,(R u1 Z6 1)⟩,⟨Z758,(R Z5119 u84 84),Z758,Z758⟩,⟨Z1791,(R Z5572 u93 93),Z1791,Z1791⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6256 u28 28),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z194,(R Z4356 u117 117),(R Z7589 u28 28),Z194⟩,⟨Z973,(R Z5224 u93 93),Z973,Z973⟩,⟨(R u121 Z2121 121),(R Z5693 u36 36),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6436,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5351 u90 90),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u111 Z2322 111),Z5866,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3503,Z6714,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4975 u93 93) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1571,(R Z5460 u117 117),Z1571,Z1571⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6084 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3759,Z6889,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4182 u84 84),(R Z7248 u28 28),(R u65 Z25 65)⟩,⟨Z800,(R Z5148 u84 84),Z800,Z800⟩,⟨Z1898,(R Z5588 u36 36),Z1898,Z1898⟩,⟨(R u121 Z2954 121),Z6302,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z288,(R Z4394 u93 93),(R Z7673 u104 104),Z288⟩,⟨Z1047,(R Z5255 u36 36),Z1047,Z1047⟩,⟨Z2180,Z5736,Z2180,Z2180⟩,⟨Z3337,Z6500,Z3337,Z3337⟩⟩,⟨⟨Z460,(R Z4720 u117 117),Z460,Z460⟩,⟨(R Z1363 u28 28),(R Z5380 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),Z5974,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,Z6765,Z3568,Z3568⟩⟩,⟨⟨Z629,Z5037,Z629,Z629⟩,⟨(R u30 Z1609 30),Z5508,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6128,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3837,(R Z6925 u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4254 u90 90),(R Z7322 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z5625,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6348,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4422 u36 36),(R (R Z7743 u28 28) u104 104),(R u7 Z316 7)⟩,⟨Z1114,(R Z5307 u117 117),Z1114,Z1114⟩,⟨Z2242,Z5777,Z2242,Z2242⟩,⟨Z3384,(R Z6546 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z519,(R Z4925 u36 36),Z519,Z519⟩,⟨Z1390,(R Z5410 u90 90),Z1390,Z1390⟩,⟨(R u111 Z2444 111),Z6008,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3642,(R Z6808 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z5076 u36 36) u84 84) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1692 65),(R (R Z5524 u36 36) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6176,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3882,(R Z6993 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4294 u90 90),(R Z7444 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R Z5195 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2019 71),(R Z5663 u36 36),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),(R Z6382 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4548,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5335 u90 90) u93 93),Z1182,Z1182⟩,⟨Z2279,(R Z5828 u117 117),Z2279,Z2279⟩,⟨Z3443,(R Z6610 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4948 u90 90) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5429 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2507,Z6048,Z2507,Z2507⟩,⟨Z3707,(R Z6842 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z707 7),(R Z5101 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,(R Z5549 u93 93),Z1750,Z1750⟩,⟨Z2849,Z6212,Z2849,Z2849⟩,⟨Z4086,(R Z7061 u99 99),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4152 u84 84),Z7190,(R u1 Z13 1)⟩,⟨Z782,(R Z5124 u84 84),Z782,Z782⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5576 u93 93),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6264,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4370 u93 93),(R Z7593 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z980 52),(R Z5230 u93 93),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u121 Z2128 121),(R Z5697 u36 36),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u111 Z3256 111),(R Z6456 u28 28),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z415 65),Z4684,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5355 u36 36) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2332 111),(R Z5871 u117 117),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3517,Z6719,Z3517,Z3517⟩⟩,⟨⟨Z599,(R Z4979 u36 36),Z599,Z599⟩,⟨Z1579,Z5478,Z1579,Z1579⟩,⟨(R u52 Z2616 52),Z6102,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3780,Z6893,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4192 u90 90),Z7259,(R u65 Z29 65)⟩,⟨Z804,(R Z5154 u84 84),Z804,Z804⟩,⟨Z1919,(R (R Z5594 u36 36) u117 117),Z1919,Z1919⟩,⟨(R u121 Z2958 121),(R Z6310 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R Z4400 u93 93),(R Z7700 u104 104),Z292⟩,⟨(R (R Z1074 u93 93) u117 117),Z5266,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2188,Z5752,Z2188,Z2188⟩,⟨Z3352,Z6510,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z470 76),Z4732,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1372,(R Z5394 u90 90),Z1372,Z1372⟩,⟨(R u111 Z2429 111),Z5982,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3579,Z6773,Z3579,Z3579⟩⟩,⟨⟨(R Z649 u93 93),Z5049,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1638,(R Z5512 u93 93),Z1638,Z1638⟩,⟨(R u52 Z2668 52),Z6138,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3854,Z6934,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4262 u90 90),(R Z7365 u104 104),(R u1 Z45 1)⟩,⟨Z875,(R Z5178 u84 84),Z875,Z875⟩,⟨(R (R Z1973 u104 104) u118 118),Z5629,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3030 57),Z6356,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4440,(R (R Z7777 u99 99) u104 104),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5313 u90 90) u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2254,Z5793,Z2254,Z2254⟩,⟨Z3390,(R Z6554 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z525 76),Z4935,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1426 76),(R Z5415 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u111 Z2450 111),Z6016,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3649,(R Z6813 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z683,(R (R Z5080 u84 84) u90 90),Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R (R Z5528 u36 36) u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2827,Z6184,Z2827,Z2827⟩,⟨(R Z3911 u90 90),(R (R Z7017 u99 99) u104 104),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4306 u90 90),(R Z7479 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R Z5200 u90 90),Z938,Z938⟩,⟨(R Z2053 u36 36),(R Z5670 u36 36),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6400,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4566,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,(R (R Z5339 u90 90) u93 93),Z1195,Z1195⟩,⟨(R u76 Z2283 76),Z5836,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3449,(R Z6632 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z583 76),(R Z4952 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5437,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2525 57),Z6058,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3713,Z6850,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5105 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R (R Z5555 u93 93) u117 117),Z1757,Z1757⟩,⟨Z2859,Z6220,Z2859,Z2859⟩,⟨Z4112,Z7073,Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4162 u84 84),(R Z7217 u28 28),(R u1 Z17 1)⟩,⟨Z788,(R (R Z5130 u36 36) u84 84),Z788,Z788⟩,⟨Z1871,(R Z5580 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6276 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4378 u93 93),Z7622,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z989 52),(R Z5234 u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2151,(R Z5701 u36 36),Z2151,Z2151⟩,⟨Z3318,(R Z6468 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R Z4696 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5359 u36 36) u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),Z5958,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,Z6732,Z3524,Z3524⟩⟩,⟨⟨Z609,Z4990,Z609,Z609⟩,⟨Z1598,Z5497,Z1598,Z1598⟩,⟨(R u52 Z2623 52),Z6112,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3805,Z6897,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4222,(R Z7278 u104 104),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z5159 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u117 117),Z5612,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6318,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R Z4405 u93 93) u117 117),(R Z7723 u104 104),Z296⟩,⟨(R u30 Z1078 30),Z5287,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2209,Z5759,Z2209,Z2209⟩,⟨Z3359,Z6518,Z3359,Z3359⟩⟩,⟨⟨(R Z491 u90 90),(R Z4912 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1378,(R Z5398 u90 90),Z1378,Z1378⟩,⟨(R u111 Z2433 111),(R Z5990 u28 28),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3611,Z6793,Z3611,Z3611⟩⟩,⟨⟨Z653,(R (R Z5059 u84 84) u93 93),Z653,Z653⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5516 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u52 Z2675 52),Z6148,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3861,Z6959,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4274 u90 90),(R Z7388 u104 104),(R u65 Z65 65)⟩,⟨Z885,(R Z5184 u84 84),Z885,Z885⟩,⟨Z1977,Z5644,Z1977,Z1977⟩,⟨(R u57 Z3034 57),(R Z6364 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4452,(R Z7787 u104 104),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2271,Z5797,Z2271,Z2271⟩,⟨Z3417,Z6572,Z3417,Z3417⟩⟩,⟨⟨Z535,(R Z4939 u90 90),Z535,Z535⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5421 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3665,Z6820,Z3665,Z3665⟩⟩,⟨⟨Z693,(R (R (R Z5084 u84 84) u90 90) u117 117),Z693,Z693⟩,⟨(R Z1735 u36 36),(R (R Z5538 u93 93) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2832,Z6192,Z2832,Z2832⟩,⟨Z4056,Z7037,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4316 u93 93),(R Z7502 u28 28),(R Z162 u12 12)⟩,⟨Z943,(R (R Z5204 u90 90) u117 117),Z943,Z943⟩,⟨(R u57 Z2086 57),(R Z5682 u36 36),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u128 128),(R Z6412 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4584,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,(R Z5343 u90 90),Z1205,Z1205⟩,⟨(R u76 Z2287 76),Z5842,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3472,(R Z6652 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z587 76),(R Z4966 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1554,Z5441,Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6066,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3727,Z6857,Z3727,Z3727⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5109 u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R (R Z5562 u93 93) u117 117),Z1761,Z1761⟩,⟨(R (R Z2875 u87 87) u117 117),Z6238,(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,⟨(R Z4124 u84 84),(R Z7097 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4171 u84 84),Z7232,(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R (R (R Z5134 u36 36) u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1888,(R Z5584 u93 93),Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z6294,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z269,(R Z4386 u93 93),(R Z7643 u28 28),Z269⟩,⟨Z1032,(R Z5250 u36 36),Z1032,Z1032⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5705 u36 36),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z6480,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),Z4706,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5373 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2386 126),Z5966,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R Z6757 u99 99),Z3547,Z3547⟩⟩,⟨⟨Z621,Z5005,Z621,Z621⟩,⟨(R Z1604 u87 87),Z5502,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2657,Z6120,Z2657,Z2657⟩,⟨Z3824,(R Z6912 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4236,Z7298,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z5164 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z5617,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6328,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4414 u93 93),(R (R Z7736 u28 28) u104 104),(R u7 Z308 7)⟩,⟨(R u30 Z1090 30),Z5300,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u111 Z2222 111),Z5769,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3376,(R Z6538 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z514 u12 12),(R Z4918 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1385,(R Z5405 u90 90),Z1385,Z1385⟩,⟨(R u111 Z2438 111),Z5998,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3633,Z6797,Z3633,Z3633⟩⟩,⟨⟨(R u30 Z658 30),(R Z5071 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1659,(R Z5520 u93 93),Z1659,Z1659⟩,⟨(R u52 Z2684 52),Z6168,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3868,(R Z6972 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4284 u90 90),(R Z7416 u99 99),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5190 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5650,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z6374 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R Z4502 u36 36),Z334,Z334⟩,⟨(R u7 Z1145 7),(R (R Z5331 u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2275 76),Z5806,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3427,Z6586,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z575 76),(R Z4944 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,(R Z5425 u93 93),Z1461,Z1461⟩,⟨(R u111 Z2481 111),Z6040,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3691,(R Z6824 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5088 u84 84) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,(R Z5544 u93 93),Z1743,Z1743⟩,⟨Z2837,Z6200,Z2837,Z2837⟩,⟨(R Z4068 u93 93),(R Z7048 u104 104),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4338,Z7572,(R (R Z166 u12 12) u36 36)⟩,⟨(R Z967 u84 84),Z5209,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5687 u36 36),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3198 126),(R Z6424 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4600,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,(R Z5347 u90 90),Z1223,Z1223⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5855,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3495,Z6672,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z591 76),(R Z4970 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1560,(R Z5448 u36 36),Z1560,Z1560⟩,⟨(R u52 Z2576 52),(R Z6076 u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3737,Z6885,Z3737,Z3737⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5113 u84 84) u93 93),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1779,(R Z5567 u93 93),Z1779,Z1779⟩,⟨(R u52 Z2884 52),Z6246,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4132 u84 84),(R Z7158 u104 104),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36375 ok36375)
