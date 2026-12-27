import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 7453376400973216923670) (lf 57349)) (node (lf 1008911880453079184) (lf 128657893703776) (lf 972891882009526342) (lf 1008911880453079184)) (node (lf 47834058006599) (lf 9371981919621785370682) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 8191047997842755108872) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 126453166161974) (lf 828753601639006240) (lf 1138699)) (node (lf 129205167055019) (lf 8855446047466539712540) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 1080973869248593992) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262452797614) (lf 8191264170624869285896) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 7453367402570055188518) (lf 11879587985)) (node (lf 837768498751226002) (lf 9150503893848021368884) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132506252353681) (lf 8634058127770183745620) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195139) (lf 909828289194442764) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 123157785346106) (lf 882809992917844030) (lf 120409073868947)) (node (lf 35738356162593) (lf 1035940071326974006) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794253) (lf 9371981942711529554020) (lf 1794253) (lf 1794253)) (node (lf 3350935) (lf 118759605043220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 85771235541020) (lf 7010483408616565243930) (lf 1335429)) (node (lf 1876131) (lf 136355548954736) (lf 1876131) (lf 1876131)) (node (lf 1035937878814244998) (lf 8043735284817523802176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007335) (lf 7305658325498614562824) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000834017453136398098442) (lf 900825487919087680) (lf 891813892027105312) (lf 81000834017453136398098442)) (node (lf 96768634470540) (lf 864785690750533676) (lf 96768634470540) (lf 96768634470540)) (node (lf 936861435992506508) (lf 9150611991234194735176) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 125354795368476) (lf 7010555475006696325162) (lf 12013756563)) (node (lf 531458844581576726) (lf 8412697181293080428596) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14698569875) (lf 9150666041026793046100) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 8191246158425383026700) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 139650862661696) (lf 108864000032838) (lf 88521223397517)) (node (lf 5033730115) (lf 128649974693942) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 6272523563778688778248) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342667) (lf 8191264177221939052564) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 94567328563244) (lf 7305703371390492999706) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1116978477548355612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 9371927879724791709760) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 7453277314084833198088) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187975) (lf 1026930672914726923) (lf 7674737335355692335136) (lf 1187975)) (node (lf 1564847) (lf 9150566939844758159404) (lf 1564847) (lf 1564847)) (node (lf 1695943) (lf 9150539935839179931724) (lf 1695943) (lf 1695943)) (node (lf 8523800679) (lf 7010456379322219577356) (lf 8523800679) (lf 8523800679))) (node (node (lf 810733704834072708) (lf 139649520484396) (lf 8191246174918057443370) (lf 810733704834072708)) (node (lf 102816351084699) (lf 9150639001836842729524) (lf 102816351084699) (lf 102816351084699)) (node (lf 972894631594852500) (lf 1053968763756265558) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293463) (lf 828747003763834900) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 125358016593996) (lf 7453376422963449479230) (lf 4228112407)) (node (lf 46734412128323) (lf 1144039658134208566) (lf 46734412128323) (lf 46734412128323)) (node (lf 1144036915530023070) (lf 7010429355525432049672) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3285391) (lf 7305631311597431685142) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 1026919680415924276) (lf 7305793443383040573466) (lf 188423)) (node (lf 25841543503907) (lf 9150485866255372320796) (lf 25841543503907) (lf 25841543503907)) (node (lf 99739700883462732043010058) (lf 8412634141893413404744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175161575) (lf 972881982243979272) (lf 16175161575) (lf 16175161575))) (node (node (lf 2214731789) (lf 139647305891926) (lf 828759099599880230) (lf 2214731789)) (node (lf 132504104607917) (lf 1144013269854765108) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461164236816) (lf 9150611993433217990732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712122584) (lf 8191075021639542636556) (lf 16712122584) (lf 16712122584))) (node (node (lf 1269787) (lf 12885426230) (lf 972881984928333872) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1080969471201902646) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909840411) (lf 8855491117547673960538) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 7674566191972782178324) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 15033172054) (lf 7674737355146901635140) (lf 53328528777233)) (node (lf 125908377215173) (lf 8043681238323460374586) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101206689) (lf 7305586267904576503816) (lf 15101206689) (lf 15101206689)) (node (lf 12886007872) (lf 972874286601994262) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548869) (lf 15301959780) (lf 891795196571336726) (lf 548869)) (node (lf 6644129827) (lf 126459138850916) (lf 118760544206918) (lf 6644129827)) (node (lf 56630687883331) (lf 900825484362317888) (lf 56630687883331) (lf 56630687883331)) (node (lf 8634112179769926238370) (lf 7231844327605877866504) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 614411) (lf 864793392365174842) (lf 8191102054232423186464) (lf 614411)) (node (lf 8633913991695816810634) (lf 9150611967044938924060) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336164282380) (lf 8412697192288196706376) (lf 42336164282380) (lf 42336164282380)) (node (lf 1144042963649282222) (lf 936823496263729160) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 1204243) (lf 1117024658312331376) (lf 972886382303821862) (lf 1204243)) (node (lf 3557179412) (lf 8412670159695316156468) (lf 3557179412) (lf 3557179412)) (node (lf 8855446076609906966672) (lf 9150593983432754987092) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260675) (lf 7231979437793722482700) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 139650460008506) (lf 118760007991358) (lf 8043618171440365453450)) (node (lf 4362469408) (lf 116554004594742) (lf 4362469408) (lf 4362469408)) (node (lf 1843357) (lf 9150666049822886068324) (lf 1843357) (lf 1843357)) (node (lf 3342661) (lf 972881983049285652) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 954848892238331932) (lf 7674566195271317061658) (lf 1335431)) (node (lf 1417349) (lf 7379508363183486566428) (lf 1417349) (lf 1417349)) (node (lf 44535120453701) (lf 9150539929242110165056) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 8191102041038283653128) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 1035933476740448320) (lf 999900283084193824) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 9371783753541599313964) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 9150620998433449492552) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 972858892767887372) (lf 2023651) (lf 2023651))) (node (node (lf 46731190509587) (lf 136349911810076) (lf 909828291207708714) (lf 46731190509587)) (node (lf 16711688377) (lf 9371927873127721943092) (lf 16711688377) (lf 16711688377)) (node (lf 5704925252) (lf 1035947767908483158) (lf 5704925252) (lf 5704925252)) (node (lf 3211535) (lf 909804097522712588) (lf 3211535) (lf 3211535))) (node (node (lf 10805813397) (lf 119860189937736) (lf 111063023288394) (lf 10805813397)) (node (lf 13356277955) (lf 1008926169741606966) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664121374) (lf 7305541231908302716936) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260753) (lf 999917874464931860) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9463472261) (lf 1053936880133685292) (lf 855785094605422618) (lf 9463472261)) (node (lf 1035923583015338118) (lf 9371783744745506291740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 8486529200181396406336) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196226605860028488) (lf 855785093397463048) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1302667) (lf 1144024265575612488) (lf 8191264183819008819232) (lf 1302667)) (node (lf 62126769446957) (lf 9371981911925203976236) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 1035940071327055948) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798647) (lf 7674539165976971395084) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230220957683957892) (lf 112162266251316) (lf 909820590197129258) (lf 7822230220957683957892)) (node (lf 102816283967642) (lf 954865381221548086) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622493385) (lf 1144042956669141078) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244315) (lf 7453178241490100633620) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 136353133035596) (lf 891817186803892286) (lf 10805829783)) (node (lf 55531042086981) (lf 1144042956669141046) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510329888) (lf 7674512142180183867400) (lf 6510329888) (lf 6510329888)) (node (lf 1105931) (lf 6494001593950499291158) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1237127) (lf 1116991672963498036) (lf 7453376403172240179226) (lf 1237127)) (node (lf 58826892337187) (lf 8633995046589074866204) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314784459) (lf 9150503904843137646664) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114734823) (lf 7453367386077380771848) (lf 17114734823) (lf 17114734823))) (node (node (lf 3288473609) (lf 1144034161448697946) (lf 8191147093527231856678) (lf 3288473609)) (node (lf 132504104607889) (lf 8265006135112823734324) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573321) (lf 9150639015030982262860) (lf 123709085573321) (lf 123709085573321)) (node (lf 16711876792) (lf 7305658327697637818380) (lf 16711876792) (lf 16711876792))) (node (node (lf 50031738740763) (lf 704566) (lf 8191237171017337569328) (lf 50031738740763)) (node (lf 140200686117051) (lf 109956934729782) (lf 140200686117051) (lf 140200686117051)) (node (lf 51683154018330) (lf 9372063002007264231514) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195179) (lf 7453232284685629177876) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884652048) (lf 16107044950) (lf 7674755369545411149892) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 8855337977568157040698) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483)) (node (lf 13422911560) (lf 909828289865531414) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 548875) (lf 15704612970) (lf 909809595080851478) (lf 548875)) (node (lf 1859747) (lf 139653278580836) (lf 936859780147445834) (lf 1859747)) (node (lf 98531217821735768226848774) (lf 9150485886046581620800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6778798148) (lf 972865489569316872) (lf 6778798148) (lf 6778798148))) (node (node (lf 1663115) (lf 1008908580441292858) (lf 828759099197227040) (lf 1663115)) (node (lf 26941055131661) (lf 9371981903129110954012) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 9371927884122838220872) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584153648) (lf 5534689831825006821388) (lf 7584153648) (lf 7584153648))) (node (node (lf 1812127763) (lf 98966515908636) (lf 972888581327110182) (lf 1812127763)) (node (lf 12148170901) (lf 981883680853770292) (lf 12148170901) (lf 12148170901)) (node (lf 5839167571) (lf 9150611997831264501844) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 8191210129628363997196) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 12885606464) (lf 909834889216999492) (lf 18143888236557)) (node (lf 106115288670369) (lf 1035944469373550646) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008926177527169180) (lf 9150666050922397696102) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3260743) (lf 972885281584218132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 981870486713761803) (lf 6494001596149522546714) (lf 1597579)) (node (lf 1876101) (lf 8855247889082935050268) (lf 1876101) (lf 1876101)) (node (lf 44535120453641) (lf 1026926274868330560) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 7231889363602151653384) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 918844284206678088) (lf 7674701306558673305632) (lf 139275)) (node (lf 11879702699) (lf 9150485875051465343020) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 9150666034429723279432) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 5903633720499123699724) (lf 1859763) (lf 1859763))) (node (node (lf 10182836931262867980292) (lf 102266124582956) (lf 7231979454286396899370) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 9371954894725486215220) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368595) (lf 1144034160575987798) (lf 14564368595) (lf 14564368595)) (node (lf 3326223) (lf 5682272796012252938260) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 128656283091016) (lf 122060287705182) (lf 1302559)) (node (lf 13624729795) (lf 1144034160575987766) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 8190984947447971807240) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244383) (lf 6493947550754970746902) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10000375941) (lf 900818886352863239) (lf 936849887898239002) (lf 10000375941)) (node (lf 12416589991) (lf 8412580074508629049372) (lf 12416589991) (lf 12416589991)) (node (lf 972891882211819716) (lf 9150620994035402981440) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7181451306) (lf 936849886690279432) (lf 7181451306) (lf 7181451306))) (node (node (lf 1433735) (lf 1035944471588290644) (lf 118757994070048) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 918833285130797108) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750395977) (lf 8486484170782192386124) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 6493974566855176880140) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256632915856606773254) (lf 123157382692916) (lf 909828291610361904) (lf 10256632915856606773254)) (node (lf 35738356244527) (lf 1035930175722176566) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117015867454554312) (lf 8486511200076538052698) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178785) (lf 6125039689778361270292) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 123159530176596) (lf 909831585313407038) (lf 12819095707)) (node (lf 112713432342723) (lf 864793388808405050) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321433) (lf 5682272789415183171592) (lf 15101321433) (lf 15101321433)) (node (lf 10469212171) (lf 747680008495218710) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1188959098322862084) (lf 109960491499574) (lf 7674755346455666966554) (lf 1188959098322862084)) (node (lf 58827831861283) (lf 8634031075386093895708) (lf 58827831861283) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 8412670170690432434248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114685671) (lf 882780300735184904) (lf 17114685671) (lf 17114685671))) (node (node (lf 5436219409) (lf 1117015862219309152) (lf 909828290939273254) (lf 5436219409)) (node (lf 3959857203) (lf 7822320306140008218676) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 981901273039814740) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826907979838) (lf 7453250294686092181516) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 85232590957989897477251082) (lf 15435874358) (lf 8191246178216592326704) (lf 85232590957989897477251082)) (node (lf 140200551866527) (lf 1035937872303685686) (lf 140200551866527) (lf 140200551866527)) (node (lf 14698569931) (lf 9150621011627589025888) (lf 14698569931) (lf 14698569931)) (node (lf 3178801) (lf 828759098391920660) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454623) (lf 125358956118106) (lf 936856481612562500) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 9150539925943575281722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024067) (lf 6272586614173472079880) (lf 6913024067) (lf 6913024067)) (node (lf 14227767307) (lf 101165136936982) (lf 14227767307) (lf 14227767307))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644137080) (lf 6125039693076896153626) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 139653412798566) (lf 999913473465630800) (lf 12013887651)) (node (lf 127007486189767) (lf 8412634137495366893632) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 1080966174479351866) (lf 8191147090228696973344) (lf 42334217805837)) (node (lf 11879686315) (lf 9150666010240467468316) (lf 11879686315) (lf 11879686315)) (node (lf 14027432133) (lf 9371954905720602493000) (lf 14027432133) (lf 14027432133)) (node (lf 16174940336) (lf 6272559594774731063308) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161191059) (lf 112160655638556) (lf 999917875672891430) (lf 14161191059)) (node (lf 30239992635415) (lf 1080962874132316212) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586627) (lf 9371981933915436531796) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 882782499758440460) (lf 3326217) (lf 3326217))) (node (node (lf 17594132414476) (lf 126456722931776) (lf 909835988728627270) (lf 17594132414476)) (node (lf 869299194036617376) (lf 119852807929910) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825498701915) (lf 5534653800828964536328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 972886381095862292) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 1026906486276390940) (lf 6494019610548032061466) (lf 7158066364012550996100)) (node (lf 1026919682631024772) (lf 900805692213346332) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 57729259970569) (lf 8412697187890150195264) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 8191120055436793167880) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647199) (lf 109960223178824) (lf 7305793446681575456800) (lf 647199)) (node (lf 12819226795) (lf 8634031084182186917932) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 8265096220299510841420) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 972859992279531532) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283283) (lf 11543429164) (lf 7305793452179133595690) (lf 117110136283283)) (node (lf 32438948806682) (lf 9371972909123995729972) (lf 32438948806682) (lf 32438948806682)) (node (lf 14564368581) (lf 1117015860944044118) (lf 14564368581) (lf 14564368581)) (node (lf 3162391) (lf 5903651739295679725588) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 116561923440716) (lf 7453367415764194721854) (lf 6375612447)) (node (lf 15235375299) (lf 1117015860944044086) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708908190) (lf 5903624711100845686792) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178857) (lf 8191048005539336503318) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221666949) (lf 954862086377865268) (lf 7305766421785276301338) (lf 13221666949)) (node (lf 1515657) (lf 8265042150715703230492) (lf 1515657) (lf 1515657)) (node (lf 972891882211803272) (lf 9372062987713613070400) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15772442795) (lf 7231979435594699227144) (lf 15772442795) (lf 15772442795))) (node (node (lf 1695919) (lf 123154362794070) (lf 7010528451209908797478) (lf 1695919)) (node (lf 16174686383) (lf 1008905279020384308) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 9150593979034708475980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121139304) (lf 7305631306099873546252) (lf 8121139304) (lf 8121139304))) (node (node (lf 86871553228934) (lf 131953475846196) (lf 101166881767472) (lf 86871553228934)) (node (lf 34638576148527) (lf 105558888153142) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354476007624) (lf 8634103167064992415834) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326241) (lf 7010483405318030360596) (lf 3326241) (lf 3326241))) (node (node (lf 14966841503) (lf 131955623329876) (lf 999917877283504190) (lf 14966841503)) (node (lf 125907840311491) (lf 9150449853951027707962) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179297) (lf 6493929528659879837704) (lf 123710025179297) (lf 123710025179297)) (node (lf 12080734260) (lf 7010555464011580047382) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1188989885118226438) (lf 9328836662) (lf 999917874867585050) (lf 1188989885118226438)) (node (lf 90068884532267569981440010) (lf 8634058096983858167836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 9150539933640156676168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114685615) (lf 8191246156226359771144) (lf 17114685615) (lf 17114685615))) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 101166210678822) (lf 14026940557)) (node (lf 12148170915) (lf 9150485879449511854132) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 1144030862041071700) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114587327) (lf 972874285930905612) (lf 17114587327) (lf 17114587327))) (node (node (lf 120409073885339) (lf 17046683702) (lf 8191264192615101841456) (lf 120409073885339)) (node (lf 9371810785588751483038) (lf 954875276826345526) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610245001371) (lf 9372026976508780085344) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 882806691967041556) (lf 3326257) (lf 3326257))) (node (node (lf 864779649745649808) (lf 136354072559706) (lf 7674755370644922777670) (lf 864779649745649808)) (node (lf 1630279) (lf 9150593969139103825978) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 7231817306008113594376) (lf 15772459235) (lf 15772459235)) (node (lf 1138774) (lf 7305793441184017317910) (lf 1138774) (lf 1138774)))))) (node (node (node (node (node (lf 90117) (lf 15033171979) (lf 7674737329858134196246) (lf 90117)) (node (lf 1008911880453062800) (lf 131956428636256) (lf 8191291226307494019142) (lf 1008911880453062800)) (node (lf 56630151028807) (lf 9372062984415078187066) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 693629116385280008) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 128652189450294) (lf 7305658338692754096160) (lf 106507)) (node (lf 129205167022243) (lf 8486529180390187106332) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 1117002666804428872) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992568866095278) (lf 909801898499457032) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 14027071633) (lf 1144040758518464614) (lf 8191237165519779430438) (lf 14027071633)) (node (lf 1482805) (lf 954862082821095476) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 9150566961834990714964) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3219847) (lf 936849886958714892) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 125356808634426) (lf 891817192172601406) (lf 6862900449933387776138)) (node (lf 4362584112) (lf 1053954470104891446) (lf 4362584112) (lf 4362584112)) (node (lf 1794205) (lf 8855491123045232099428) (lf 1794205) (lf 1794205)) (node (lf 3178821) (lf 999900282278887444) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 837755301926486044) (lf 7231844337501482516506) (lf 1597573)) (node (lf 15369347235) (lf 139654083887216) (lf 15369347235) (lf 15369347235)) (node (lf 1035941177416278150) (lf 8265096213702441074752) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136196747268) (lf 918839882200645639) (lf 909828290536620064) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 1026915279751790636) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9371972920119112007752) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 126454307012636) (lf 7305703380186586021930) (lf 14161240211)) (node (lf 12953526453) (lf 8486484157588052852788) (lf 12953526453) (lf 12953526453)) (node (lf 981901281160872082) (lf 9372062998708729348180) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293453) (lf 891789699013197836) (lf 3293453) (lf 3293453))) (node (node (lf 10805813403) (lf 112163608428616) (lf 936859785516154954) (lf 10805813403)) (node (lf 6644342851) (lf 131948912230454) (lf 6644342851) (lf 6644342851)) (node (lf 52232909938767) (lf 6493884492663606050824) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178833) (lf 909808495569223700) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 864785695783780396) (lf 7453277323980437848090) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 1144000075715231772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311039013063) (lf 8412724209487914467392) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282196226605860044900) (lf 7674638242969750470664) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1302673) (lf 1035937874518523976) (lf 972886381901168672) (lf 1302673)) (node (lf 1450033) (lf 8634103141776224976940) (lf 1450033) (lf 1450033)) (node (lf 1827023) (lf 9371900864724097204300) (lf 1827023) (lf 1827023)) (node (lf 8523800663) (lf 7231817308207136849932) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 12080037940) (lf 7674755355251759988778) (lf 954848892909928580)) (node (lf 104466155454634) (lf 9371999930721760002100) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232641372183) (lf 1117019159478976598) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 7010456383720266088468) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 126457528238156) (lf 7674737351848366751806) (lf 6375596055)) (node (lf 46734412161093) (lf 1117019159478976566) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 7231790284410349322248) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 7453205264187376533526) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 1035926879670681652) (lf 7453367395972985421850) (lf 319495)) (node (lf 32438747504683) (lf 9371846795140289593372) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 8486421118188385828936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114734827) (lf 8191210127429340741640) (lf 17114734827) (lf 17114734827))) (node (node (lf 3288473613) (lf 1008926172627337306) (lf 7010555472807673069606) (lf 3288473613)) (node (lf 12953460881) (lf 7379535397975390371892) (lf 12953460881) (lf 12953460881)) (node (lf 114912858317001) (lf 8855473095452583051340) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712122552) (lf 720652913172807692) (lf 16712122552) (lf 16712122552))) (node (node (lf 32437673631771) (lf 13422362678) (lf 855780693203468336) (lf 32437673631771)) (node (lf 96114251522628260181950494) (lf 1116998268757737526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 50033349713947) (lf 9150639022727563657306) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 972865490374623252) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 15301640278) (lf 972886384317087812) (lf 53330676293661)) (node (lf 117111478853765) (lf 8412616119798322495546) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 7453160220494521352200) (lf 123709622460577) (lf 123709622460577)) (node (lf 12885426187) (lf 8191147084731138834454) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 548871) (lf 15436144742) (lf 7674755344256643710998) (lf 548871)) (node (lf 1368227) (lf 128658162139236) (lf 999907975907491910) (lf 1368227)) (node (lf 56630687948871) (lf 8043681241621995257920) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 7305631303900850290696) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 900822189384204346) (lf 7305676353091263610912) (lf 1155211)) (node (lf 8633913990596238000266) (lf 9371972895929856196636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43985633050636) (lf 8486484168583169130568) (lf 43985633050636) (lf 43985633050636)) (node (lf 1974385) (lf 999917873659625480) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1144046256076603504) (lf 8191246172719034187814) (lf 1543675923)) (node (lf 434196) (lf 8634031088580233429044) (lf 434196) (lf 434196)) (node (lf 8855446076609906933904) (lf 9371954912317672259668) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293443) (lf 7305766414088694906892) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539877081226) (lf 109964048269376) (lf 999903583229689918) (lf 8043618172539877081226)) (node (lf 106115691389105) (lf 981901273039798326) (lf 106115691389105) (lf 106115691389105)) (node (lf 1745101) (lf 9372063007504822370404) (lf 1745101) (lf 1745101)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 85767678558219) (lf 972865490777276442) (lf 1597575)) (node (lf 1876141) (lf 7527082315773431414812) (lf 1876141) (lf 1876141)) (node (lf 57729259987013) (lf 9371900858127027437632) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 747672311913824264) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 1053947875249963072) (lf 101165808025632) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 9371810775139363586092) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 9371981927318366765128) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 8191020978444014092300) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 139648446742556) (lf 936849888971980842) (lf 46732801122323)) (node (lf 136352328261812) (lf 8412724202890844700724) (lf 136352328261812) (lf 136352328261812)) (node (lf 5704925204) (lf 1053962166686400598) (lf 5704925204) (lf 5704925204)) (node (lf 3244303) (lf 936825695286984716) (lf 3244303) (lf 3244303))) (node (node (lf 10805813389) (lf 123158724870216) (lf 118761215950928) (lf 10805813389)) (node (lf 13624713411) (lf 1035947767908483126) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424395685918) (lf 7453115184498247565320) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3342673) (lf 118757188763668) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 882806692369694746) (lf 10000343173)) (node (lf 1450151) (lf 7379562406379015110684) (lf 1450151) (lf 1450151)) (node (lf 114912455598217) (lf 8634103152771341254720) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 882806691161735176) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 1026932874287022156) (lf 909815092638990368) (lf 1433739)) (node (lf 11215908654132681342992) (lf 9150666019036560490540) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412361) (lf 1053954470104973388) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 972862191302819852) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519248516) (lf 116560312827956) (lf 118758665158698) (lf 954862087519248516)) (node (lf 855786745484361882) (lf 102260353220662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930389) (lf 1144046255204073558) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277083) (lf 7674539170375017906196) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 139651667968076) (lf 7674755366246876266558) (lf 12819112095)) (node (lf 46734412128261) (lf 1144050653250650166) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332622835744) (lf 972858892499451912) (lf 53332622835744) (lf 53332622835744)) (node (lf 136348770959367) (lf 828753600967917590) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1368199) (lf 102263909990454) (lf 7674737332057157451802) (lf 1368199)) (node (lf 58827831877675) (lf 8855355975473992138780) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 954873077937373256) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175128751) (lf 7674728314962298044424) (lf 16175128751) (lf 16175128751))) (node (node (lf 5435957257) (lf 1026943869403299936) (lf 855785095410728998) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 8412580087702768582708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595529) (lf 9371999943915899535436) (lf 132505178595529) (lf 132505178595529)) (node (lf 2089087) (lf 7453232280287582666764) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 14630469686) (lf 7453376415266868084784) (lf 50031738707987)) (node (lf 140200686117039) (lf 981894675969933366) (lf 140200686117039) (lf 140200686117039)) (node (lf 50033282596890) (lf 8634103170363527299168) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244331) (lf 972868788909555732) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919820304) (lf 16643981398) (lf 909834883848290372) (lf 87046201075363972919820304)) (node (lf 125908377182341) (lf 9150485882748046737466) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 675614717875765256) (lf 7181475939) (lf 7181475939)) (node (lf 13691314252) (lf 936849887629803542) (lf 13691314252) (lf 13691314252))))) (node (node (node (node (lf 286739) (lf 16107266160) (lf 936831192845123606) (lf 286739)) (node (lf 11476983971) (lf 128658296356966) (lf 999910174930747466) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 9371846814931498893376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6980149316) (lf 8191075019440519381000) (lf 6980149316) (lf 6980149316))) (node (node (lf 1155085) (lf 1026922978950807610) (lf 7010555469509138186272) (lf 1155085)) (node (lf 3221594154) (lf 8855491083462813499420) (lf 3221594154) (lf 3221594154)) (node (lf 13758980293) (lf 8412724213885960978504) (lf 13758980293) (lf 13758980293)) (node (lf 7583957040) (lf 5682263784414951669772) (lf 7583957040) (lf 7583957040))) (node (node (lf 10134659219) (lf 10469425180) (lf 8191264187117543702566) (lf 10134659219)) (node (lf 12416622741) (lf 1008905279020646452) (lf 12416622741) (lf 12416622741)) (node (lf 6107603027) (lf 9371972926716181774420) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 855760901994168332) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 119859653066816) (lf 936856486981271620) (lf 15944730714125)) (node (lf 106115624272048) (lf 1053958868151468086) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826911) (lf 9150666053121420951658) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 882786897804951572) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 981870490002604060) (lf 828753601236353050) (lf 1335443)) (node (lf 15369412781) (lf 9150395794262824747036) (lf 15369412781) (lf 15369412781)) (node (lf 57729259986953) (lf 1053947873035206720) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 7305676339897124077576) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 918844284475113544) (lf 972881983854592032) (lf 253969)) (node (lf 12819243183) (lf 8633995055385167888428) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 9372026963314640552008) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 828744804203675660) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 105564659515436) (lf 7453340383171314171946) (lf 10182981046450943836164)) (node (lf 34088820293674) (lf 8486529193584326639668) (lf 34088820293674) (lf 34088820293674)) (node (lf 119311307530437) (lf 1026943867054456918) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178773) (lf 7453160227091591118868) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 131954818023496) (lf 14497022056) (lf 2214846491)) (node (lf 14161600707) (lf 1026943867054456886) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862815) (lf 630578721601978376) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277151) (lf 7010456384819777716246) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155205) (lf 900818890849321012) (lf 118759605092378) (lf 1155205)) (node (lf 12416508041) (lf 9371810766343270563868) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 9371981922920320254016) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181254698) (lf 118759604944904) (lf 7181254698) (lf 7181254698))) (node (node (lf 1695879) (lf 1117009263874179083) (lf 999887085186564128) (lf 1695879)) (node (lf 11216124835161333678096) (lf 954862082686631988) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 8634058123372137234508) (lf 62127843418185) (lf 62127843418185)) (node (lf 139654621749478) (lf 828750301761896460) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10256777031044682629126) (lf 125356405981236) (lf 936849889374634032) (lf 10256777031044682629126)) (node (lf 69823350956091) (lf 1116994970222805046) (lf 69823350956091) (lf 69823350956091)) (node (lf 123159866671304) (lf 8855446081551400173658) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211553) (lf 6272613642368306118676) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 125358553464916) (lf 972891881472655422) (lf 14966579355)) (node (lf 117111478853827) (lf 8265006138411358617658) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321425) (lf 5903633718300100444168) (lf 15101321425) (lf 15101321425)) (node (lf 10470121500) (lf 6494019608349008805910) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9740205138888510980100) (lf 112159514787894) (lf 972888580521803802) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 1026906483659030556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 8486457146985404858440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772475599) (lf 7453376393276635529224) (lf 15772475599) (lf 15772475599))) (node (node (lf 9731940489) (lf 1144037459983581280) (lf 936849888703545382) (lf 9731940489)) (node (lf 3557187619) (lf 8043681235024925491252) (lf 3557187619) (lf 3557187619)) (node (lf 114912724066449) (lf 1008922871206690900) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523595838) (lf 765688909446594572) (lf 8523595838) (lf 8523595838))) (node (node (lf 85232590957989897410068490) (lf 15704342582) (lf 891809490222497840) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 1080973869248479286) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14698504347) (lf 9371981940512506298464) (lf 14698504347) (lf 14698504347)) (node (lf 3211569) (lf 7453277320681902964756) (lf 3211569) (lf 3211569))) (node (node (lf 106113677893777) (lf 126458467762266) (lf 999917877686157380) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 9371900854828492554298) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913024035) (lf 6493947543058389352456) (lf 6913024035) (lf 6913024035)) (node (lf 14228217940) (lf 7453340372176197894166) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 1106053) (lf 17046757502) (lf 6272613645666841002010) (lf 1106053)) (node (lf 15235113123) (lf 131957099724906) (lf 122060287049822) (lf 15235113123)) (node (lf 127007486173379) (lf 8633995066380284166208) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 828753600028393480) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 1116994971498381370) (lf 792721502327144480) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8633886968994110799916) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 8486529204579442917448) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 116558702215196) (lf 118758396723238) (lf 10403111059)) (node (lf 34638307581975) (lf 1116991671688151092) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 8855491114249139077204) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765))) (node (node (lf 15944663597068) (lf 128655746220096) (lf 936857586492899398) (lf 15944663597068)) (node (lf 106115221553312) (lf 123151745466422) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690034719) (lf 5682227753418909384712) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244363) (lf 8191246162823429537812) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 1116978478823964700) (lf 828755800259641370) (lf 1089541)) (node (lf 30239724199971) (lf 918820090991263772) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729796874249) (lf 8486484164185122619456) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 7010555456314998652936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647215) (lf 981894678989979720) (lf 7453367399271520305184) (lf 647215)) (node (lf 1433771) (lf 9150539918246993887276) (lf 1433771) (lf 1433771)) (node (lf 14966972619) (lf 8412670172889455689804) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 6125012663782550487052) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 119858310889516) (lf 882798992432857130) (lf 99516339626117)) (node (lf 105015911276715) (lf 8634112153373526245428) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368533) (lf 1053967664244621398) (lf 14564368533) (lf 14564368533)) (node (lf 3211543) (lf 6125012668180596998164) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 13690912844) (lf 7674728344649111994430) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1144037459110920246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621479582) (lf 6124985639985762959368) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211625) (lf 6272613643467817746454) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1613957) (lf 98965375336500) (lf 7453340374375221149722) (lf 1613957)) (node (lf 12416589961) (lf 8412616103305648078876) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 7305766411889671651336) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581133446) (lf 123154631229526) (lf 7231889380094826070054) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1026919677798301748) (lf 12953460909) (lf 12953460909)) (node (lf 101553901283135817486237712) (lf 9371954907919625748556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991350) (lf 7453205258689818394636) (lf 991350) (lf 991350))) (node (node (lf 86871553228934) (lf 136351522422836) (lf 7231979457584931782704) (lf 86871553228934)) (node (lf 69823216705591) (lf 1008911876090232886) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117015867454554312) (lf 9150612001129799385178) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162407) (lf 7231844334202947633172) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 118760007335998) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 7527172404258653405242) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 828744803935240200) (lf 123710025113761) (lf 123710025113761)) (node (lf 1105974) (lf 7305703369191469744150) (lf 1105974) (lf 1105974)))) (node (node (node (lf 9731907717) (lf 119856096297014) (lf 118757591416858) (lf 9731907717)) (node (lf 102816082665643) (lf 9150566931048665137180) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 981894675970048072) (lf 1679437) (lf 1679437)) (node (lf 17114652879) (lf 891787499989942280) (lf 17114652879) (lf 17114652879))) (node (node (lf 10805715081) (lf 1144039659006836836) (lf 7453340380972290916390) (lf 10805715081)) (node (lf 12148170899) (lf 918833285802065972) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 8265123246295321624660) (lf 132506252353737) (lf 132506252353737)) (node (lf 140204243140798) (lf 792710507210866700) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 102815008776339) (lf 105565599039546) (lf 909823888732012592) (lf 102815008776339)) (node (lf 1144019871287591070) (lf 112155958018102) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 999919527894007962) (lf 9372063005305799114848) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211583) (lf 891813891221798932) (lf 3211583) (lf 3211583))) (node (node (lf 1008894837821505680) (lf 139652607492186) (lf 972888583474593862) (lf 1008894837821505680)) (node (lf 43435608825923) (lf 9371954898024021098554) (lf 43435608825923) (lf 43435608825923)) (node (lf 15369789635) (lf 7305604282303086018568) (lf 15369789635) (lf 15369789635)) (node (lf 14630838362) (lf 7453367393773962166294) (lf 14630838362) (lf 14630838362)))))) (node (node (node (node (node (lf 155653) (lf 15033524320) (lf 972886381230080022) (lf 155653)) (node (lf 1335331) (lf 136354475212896) (lf 936857581124190278) (lf 1335331)) (node (lf 56630687899719) (lf 7527172407557188288576) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442819) (lf 6125039683181291503624) (lf 15772442819) (lf 15772442819))) (node (node (lf 221195) (lf 136348770959414) (lf 7453232291282698944544) (lf 221195)) (node (lf 6862972516324592599178) (lf 8634103132980131954716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43985633099844) (lf 1144024264971305032) (lf 43985633099844) (lf 43985633099844)) (node (lf 1144046262452601006) (lf 972891877848776712) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 14027202705) (lf 1117021359777448042) (lf 882796793409601574) (lf 14027202705)) (node (lf 434226) (lf 8043735278220454035508) (lf 434226) (lf 434226)) (node (lf 8265082710607389065360) (lf 9371927890719907987540) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227907) (lf 118759604977676) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 131953878499386) (lf 909831590682116158) (lf 8043492070650799079562)) (node (lf 4362584096) (lf 1117004865827602486) (lf 4362584096) (lf 4362584096)) (node (lf 1843413) (lf 9150639028225121796196) (lf 1843413) (lf 1843413)) (node (lf 3195205) (lf 101165002719252) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 864776899690758172) (lf 7305631313796454940698) (lf 1138823)) (node (lf 15369412771) (lf 139654620758136) (lf 15369412771) (lf 15369412771)) (node (lf 1035941177349128326) (lf 8412670166292385923136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 7674593206973476683784) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 954868679756480523) (lf 936849888300892192) (lf 112710479126669)) (node (lf 3288719403) (lf 1144008871808253996) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 8634112164368642523208) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 128653330300956) (lf 7453277332776530870314) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 8634058110177997701172) (lf 136902151184565) (lf 136902151184565)) (node (lf 1744981) (lf 1008926169741606998) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 7674755338759085572108) (lf 3326221) (lf 3326221))) (node (node (lf 10537361557) (lf 116561655005256) (lf 118760813297738) (lf 10537361557)) (node (lf 5033746499) (lf 136347495612470) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 7010393326728413020168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211601) (lf 972891878654083092) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 981879286095626284) (lf 8191147086930162090010) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 7084387479601361141788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 8486511185782886891584) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 972874285662470152) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1433745) (lf 1080973871060746312) (lf 891800694129475616) (lf 1433745)) (node (lf 35737416622125) (lf 9150611975841031946284) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 981896874993303628) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 7305604284502109274124) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519248530) (lf 105565196386356) (lf 972888581595545642) (lf 954862087519248530)) (node (lf 104466155454618) (lf 9372062981116543303732) (lf 104466155454618) (lf 104466155454618)) (node (lf 65426780905495) (lf 1144040757645852758) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162395) (lf 7231817312605183361044) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 128656551526476) (lf 972886383914434622) (lf 6375858207)) (node (lf 55530505183301) (lf 1144040757645852726) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 7305577260705321746440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3187075) (lf 720658410730946582) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 1053941278180196404) (lf 7674728324857902694426) (lf 581639)) (node (lf 58827026571307) (lf 8265060165114212745244) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 8633995070778330677320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175161551) (lf 855758702970912776) (lf 16175161551) (lf 16175161551))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 7305703377987562766374) (lf 5435957261)) (node (lf 16174817457) (lf 9150422829054728552500) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573325) (lf 9150621000632472748108) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905708208312) (lf 828753600296828940) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 50031738724379) (lf 13690830902) (lf 7305793455477668479024) (lf 50031738724379)) (node (lf 106115691405487) (lf 918844280247222326) (lf 106115691405487) (lf 106115691405487)) (node (lf 51683154083914) (lf 9371999951612480929882) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326247) (lf 720657311219318804) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293649) (lf 15435874390) (lf 8191246189211708604484) (lf 53330676293649)) (node (lf 125907571875973) (lf 8486403096093294919738) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013431976446263456) (lf 7674521149379438624776) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 12886040640) (lf 792716004769005590) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 155659) (lf 15435874315) (lf 972888580253368342) (lf 155659)) (node (lf 1400995) (lf 131956697071716) (lf 972891882277961802) (lf 1400995)) (node (lf 98530627489893313900199942) (lf 8412616123096857378880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57181383442500) (lf 7453205256490795139080) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1269899) (lf 918836587893719098) (lf 7453250305681208459296) (lf 1269899)) (node (lf 8633913991695749628042) (lf 8634112140179386712092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 8855419050058031251528) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 118756383457288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 1144050654123114616) (lf 891803992664358950) (lf 1812111379)) (node (lf 12416622771) (lf 9150539922645040398388) (lf 12416622771) (lf 12416622771)) (node (lf 8855446076609772716176) (lf 8486529211176512684116) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 112163071557696) (lf 104465953521726) (lf 1286173)) (node (lf 106115691389089) (lf 1008922871206674486) (lf 106115691389089) (lf 106115691389089)) (node (lf 1745053) (lf 9150639029324633423974) (lf 1745053) (lf 1745053)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 85771235803164) (lf 720660609754202138) (lf 1204363)) (node (lf 1482885) (lf 8412526031313100505116) (lf 1482885) (lf 1482885)) (node (lf 40136939708425) (lf 981890277923536960) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 6494019600652427411464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980976582794) (lf 1116998270033264704) (lf 7305766425083811184672) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 8043681230626878980140) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8855491107652069310536) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 666609717644263436) (lf 2023603) (lf 2023603))) (node (node (lf 46731190509573) (lf 98967589650476) (lf 118759605223466) (lf 46731190509573)) (node (lf 1531963) (lf 8634085131775761973300) (lf 1531963) (lf 1531963)) (node (lf 46734747664404) (lf 1080983764853276758) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260687) (lf 118756651892748) (lf 3260687) (lf 3260687))) (node (node (lf 10537312397) (lf 125357748158536) (lf 999913478834339920) (lf 10537312397)) (node (lf 14161584323) (lf 1053962166686400566) (lf 14161584323) (lf 14161584323)) (node (lf 105785658223678075989245982) (lf 7674476113383164837896) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162463) (lf 999880488116797460) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122437) (lf 98965375074356) (lf 891813891624452122) (lf 1122437)) (node (lf 1515687) (lf 864776896133988380) (lf 1515687) (lf 1515687)) (node (lf 119310502109321) (lf 9150611986836148224064) (lf 119310502109321) (lf 119310502109321)) (node (lf 58830516477995) (lf 891813890416492552) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 1117004867103031372) (lf 936836690403262496) (lf 1695883)) (node (lf 11216124835161333678124) (lf 9372062976718496792620) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843434569) (lf 1117004865827684428) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114800375) (lf 693631315408535564) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 12080300084) (lf 882806693846089776) (lf 1237015)) (node (lf 1564735) (lf 1008908577555300406) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 1144050653250650198) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293467) (lf 972862191839690772) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 14227783764) (lf 972888582937722942) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 7379562422871689527354) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332622835744) (lf 8191020976244990836744) (lf 53332622835744) (lf 53332622835744)) (node (lf 10469212167) (lf 7305658333195195957270) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 1630343) (lf 105562444922934) (lf 972886381498515482) (lf 1630343)) (node (lf 32438747488291) (lf 9371864809538799108124) (lf 32438747488291) (lf 32438747488291)) (node (lf 129207314800843) (lf 8043735289215570313288) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114734799) (lf 972885280778911752) (lf 17114734799) (lf 17114734799))) (node (node (lf 3288604689) (lf 1035951068658057312) (lf 882806693175001126) (lf 3288604689)) (node (lf 1466419) (lf 8633941016587685855284) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 9150666036628746534988) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523792478) (lf 972868788372684812) (lf 8523792478) (lf 8523792478))) (node (node (lf 85231410240267290920763402) (lf 15033172022) (lf 7674737344151785357360) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 1008916274136809526) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070923) (lf 9150612004428334268512) (lf 14967070923) (lf 14967070923)) (node (lf 3260715) (lf 828755799856988180) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516225552) (lf 17046683734) (lf 972891881875308612) (lf 10625756967207516225552)) (node (lf 8412670172896167502018) (lf 9371846811632964010042) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806307) (lf 5903651732698609958920) (lf 6778806307) (lf 6778806307)) (node (lf 13691347020) (lf 118759605059606) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 548883) (lf 16644104312) (lf 999917874599149590) (lf 548883)) (node (lf 12013854883) (lf 131956831289446) (lf 999917878491463760) (lf 12013854883)) (node (lf 113812943986883) (lf 7822338327135587500096) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789637) (lf 720650714149552136) (lf 15369789637) (lf 15369789637))) (node (node (lf 24740957921293) (lf 1035930178205564986) (lf 7305703374689027883040) (lf 24740957921293)) (node (lf 3020242956) (lf 9150638988642703196188) (lf 3020242956) (lf 3020242956)) (node (lf 112713566560397) (lf 8486511190180933402696) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129386946608) (lf 5903624713299868942348) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10403094675) (lf 105563585773596) (lf 909818391173873702) (lf 10403094675)) (node (lf 101167217918100) (lf 1026919677798563892) (lf 101167217918100) (lf 101167217918100)) (node (lf 5704933443) (lf 8634112170965712289876) (lf 5704933443) (lf 5704933443)) (node (lf 3260681) (lf 7305793435686459179020) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 123158187999296) (lf 118760410644548) (lf 18143888187405)) (node (lf 106115624272032) (lf 1117009263874179126) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332690034775) (lf 9372063010803357253738) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342663) (lf 7453376399873705295892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 1008892087498440732) (lf 7010510430214329516058) (lf 1597587)) (node (lf 15369347205) (lf 837755296490635292) (lf 15369347205) (lf 15369347205)) (node (lf 57729796874309) (lf 1144019866924793920) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 7453250292487068925960) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385041) (lf 954873081225707592) (lf 8191210140623480274976) (lf 385041)) (node (lf 1450159) (lf 9150503889449974857772) (lf 1450159) (lf 1450159)) (node (lf 14966989007) (lf 9372062992111659581512) (lf 14966989007) (lf 14966989007)) (node (lf 135255098540210) (lf 7305586270103599759372) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10182981059645553156100) (lf 112161729380396) (lf 8191210146121038413866) (lf 10182981059645553156100)) (node (lf 34088820293658) (lf 8634103146174271488052) (lf 34088820293658) (lf 34088820293658)) (node (lf 119311307530389) (lf 1035951066443415638) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195157) (lf 972859992816402452) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 136352864600136) (lf 122058139566174) (lf 2214846487)) (node (lf 15235342531) (lf 1035951066443415606) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612319) (lf 5534689829625983565832) (lf 140202699612319) (lf 140202699612319)) (node (lf 3318163) (lf 7453178242589612261398) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 918833289090400308) (lf 999900282681540634) (lf 13221601413)) (node (lf 1515697) (lf 7822320292945868685340) (lf 1515697) (lf 1515697)) (node (lf 972888033719779464) (lf 9371999937318829768768) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 58830449360938) (lf 999900281473581064) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433759) (lf 1117009265149542484) (lf 6494019617145101828134) (lf 1433759)) (node (lf 11216124835161333661712) (lf 98961818304564) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192781) (lf 9371927886321861476428) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 126455917625396) (lf 118759605272624) (lf 10256777044239291965446)) (node (lf 35738356211759) (lf 900825483422728246) (lf 35738356211759) (lf 35738356211759)) (node (lf 136354476007636) (lf 9150593986731289870426) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244321) (lf 6493974571253223391252) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 126458065109076) (lf 8191291221909447508030) (lf 12819095703)) (node (lf 125907571876035) (lf 8412580091001303466042) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321377) (lf 6124994647185017716744) (lf 15101321377) (lf 15101321377)) (node (lf 11543863340) (lf 7231889371298733047830) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 9740205138888510980100) (lf 116557561364534) (lf 909811794104107034) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1053928081825906716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 8634031099575349706824) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772475567) (lf 7674737322161552801800) (lf 15772475567) (lf 15772475567))) (node (node (lf 10805715085) (lf 1035953267681312868) (lf 118759605190694) (lf 10805715085)) (node (lf 3959873587) (lf 8265042163909842763828) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353741) (lf 1053958868151484500) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783967) (lf 7010555458514021908492) (lf 17114783967) (lf 17114783967))) (node (node (lf 102815008792731) (lf 16107044918) (lf 7674755358550294872112) (lf 102815008792731)) (node (lf 1144019871287689390) (lf 1117002666804314166) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 122610245066955) (lf 9150639026026098540640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 972874286467776532) (lf 3244337) (lf 3244337))) (node (node (lf 123708011454621) (lf 128657491050586) (lf 118760409989188) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 1144016568389910586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459523) (lf 828747002958528520) (lf 7181459523) (lf 7181459523)) (node (lf 1106006) (lf 972881983183503382) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 1138821) (lf 17046790270) (lf 6493974574551758274586) (lf 1138821)) (node (lf 1417379) (lf 136355146301546) (lf 1417379) (lf 1417379)) (node (lf 927851487757353094) (lf 9150503900445091135552) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 531481937547378726) (lf 7010510420318724866056) (lf 531481937547378726) (lf 531481937547378726))) (node (node (lf 81000833945388945089052676) (lf 1144016569262653498) (lf 855785095008075808) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 9150395803058917769260) (lf 11611234445) (lf 11611234445)) (node (lf 14027432077) (lf 8634103157169387765832) (lf 14027432077) (lf 14027432077)) (node (lf 974931) (lf 828743704692031500) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 10469687324) (lf 999890383721447462) (lf 12013723795)) (node (lf 65425170161687) (lf 1144013269855027252) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295916691) (lf 9150639019429028773972) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 7674737324360576057356) (lf 3195149) (lf 3195149))) (node (node (lf 17594132365324) (lf 131954281152576) (lf 118760544862278) (lf 17594132365324)) (node (lf 1597507) (lf 125351037157430) (lf 1597507) (lf 1597507)) (node (lf 53332690001999) (lf 5903588682303826657288) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260747) (lf 891794097059708948) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 1144000076588236828) (lf 7453250302382673575962) (lf 872488965)) (node (lf 56628540203047) (lf 1026906483658768412) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614661) (lf 8634058116775067467840) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227529) (lf 7231916385199915925512) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723245044590002182) (lf 1026930672914726919) (lf 882793494874718240) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 9371900847131911159852) (lf 12819226791) (lf 12819226791)) (node (lf 1695947) (lf 8486457149184428113996) (lf 1695947) (lf 1695947)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 123156845821996) (lf 7453376411968333201450) (lf 117110136348821)) (node (lf 105015911276699) (lf 9371981916323250487348) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311307415701) (lf 1117018059967332438) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 119860458373196) (lf 8191237178713918963774) (lf 4228112411)) (node (lf 1613893) (lf 1035953265466703926) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 6272559592575707807752) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3228009) (lf 6493974572352735019030) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1105927) (lf 981883684142137396) (lf 8191210137324945391642) (lf 1105927)) (node (lf 101166882275464) (lf 8486403079600620503068) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979623499) (lf 918844280918343752) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 7453340364479616499720) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 128652189450326) (lf 7453250308979743342630) (lf 1187857)) (node (lf 16174686381) (lf 1053941275965177908) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298487312) (lf 8486529206778466173004) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 991336) (lf 7674566187574735667212) (lf 991336) (lf 991336))) (node (node (lf 10134634630) (lf 139650057355316) (lf 7305766433879904206896) (lf 10134634630)) (node (lf 96111964126363120197550110) (lf 1026926274868150326) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 9150621008329054142554) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 7305631310497920057364) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 139652204838996) (lf 999903577860980798) (lf 1318945)) (node (lf 117111747322053) (lf 7822320309438543102010) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 7010438362724686807048) (lf 15101272273) (lf 15101272273)) (node (lf 1138742) (lf 7453277321781414592534) (lf 1138742) (lf 1138742)))) (node (node (node (lf 13490069641) (lf 123154631229494) (lf 999883786651680794) (lf 13490069641)) (node (lf 102815948431523) (lf 8412724189696705167388) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 1008916274136924232) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114652847) (lf 7674755336560062316552) (lf 17114652847) (lf 17114652847))) (node (node (lf 11879456905) (lf 1053968765970890854) (lf 972881984257245222) (lf 11879456905)) (node (lf 12550824099) (lf 8265060178308352278580) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 8412697198885266473044) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 109963645616186) (lf 999917876343980080) (lf 120407194820755)) (node (lf 1144019321196232862) (lf 1008918473160097846) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843419) (lf 8855473108646722584676) (lf 1843419) (lf 1843419)) (node (lf 3244351) (lf 909828289731313684) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453079196) (lf 125359358771296) (lf 8191264204709729747014) (lf 1008911880453079196)) (node (lf 47833655337027) (lf 9150611983537613340730) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789603) (lf 7453178234893030866952) (lf 15369789603) (lf 15369789603)) (node (lf 14630469643) (lf 7674728322658879438870) (lf 14630469643) (lf 14630469643)))))) (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 8191246163922941165590) (lf 286725)) (node (lf 2886000675) (lf 139653010145376) (lf 999917877820375110) (lf 2886000675)) (node (lf 56630151012419) (lf 7822320312737077985344) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442787) (lf 6493974564656153624584) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 139647305891894) (lf 7674593220167616217120) (lf 352267)) (node (lf 8633859947400709554314) (lf 8855464061865049227292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 43985633099788) (lf 8265123239698251857992) (lf 43985633099788) (lf 43985633099788)) (node (lf 1144046262184165550) (lf 8191291192222633558024) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 7674638256168252833928) (lf 1144042957541720170) (lf 7674737338654227218470) (lf 7674638256168252833928)) (node (lf 3557179412) (lf 8265096207105371308084) (lf 3557179412) (lf 3557179412)) (node (lf 8855378520966094717072) (lf 8634085149367948017748) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3252619) (lf 101164465848332) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539944263818) (lf 136351925076026) (lf 936853188446388286) (lf 8043618172539944263818)) (node (lf 35738289045536) (lf 1144026463994478646) (lf 35738289045536) (lf 35738289045536)) (node (lf 1843405) (lf 9371999957110039068772) (lf 1843405) (lf 1843405)) (node (lf 3227973) (lf 7453340371076686266388) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 900805696709787676) (lf 7453205266386399789082) (lf 1204359)) (node (lf 1482925) (lf 7379472334386467536924) (lf 1482925) (lf 1482925)) (node (lf 1646665) (lf 8634031095177303195712) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 972868788104249352) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 1026926277485690944) (lf 118759605141536) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 7084387488397454164012) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 8855473093253559795784) (lf 5436465223) (lf 5436465223)) (node (lf 64877763379250) (lf 7674512144379207122956) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1220629) (lf 131951865233436) (lf 8191147095726255112234) (lf 1220629)) (node (lf 16711622837) (lf 9150566944242804670516) (lf 16711622837) (lf 16711622837)) (node (lf 46734814781461) (lf 1026940568519524438) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162383) (lf 972888579582279692) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 13422477384) (lf 999910180299456586) (lf 88521223348365)) (node (lf 3615931174303144902723) (lf 139646433148982) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 105784551419033653416149022) (lf 7231754255613330292744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244369) (lf 936830093333495828) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 1035922481624170540) (lf 792718203792261146) (lf 4630683653)) (node (lf 15503581351) (lf 7379535384781250838556) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125705) (lf 9371954901322555981888) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196226605860044872) (lf 8191147077034557440008) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1695889) (lf 1117002668079775816) (lf 7674755349754201849888) (lf 1695889)) (node (lf 35737416605713) (lf 9150620983040286703660) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 1008918473160179788) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 7453178237092054122508) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 109963242962996) (lf 8191264189316566958122) (lf 954862087049461892)) (node (lf 104466155389082) (lf 900822184887795766) (lf 104466155389082) (lf 104466155389082)) (node (lf 531476438915366982) (lf 1117021358502264918) (lf 531476438915366982) (lf 531476438915366982)) (node (lf 3195163) (lf 7305604288900155785236) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 131955086458956) (lf 8191246185913173721150) (lf 10805829787)) (node (lf 55531042054213) (lf 1117021358502264886) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510329936) (lf 7453151213295266594824) (lf 6510329936) (lf 6510329936)) (node (lf 3219847) (lf 6272640665065582018582) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 1080962875944468532) (lf 882790196339834906) (lf 1122439)) (node (lf 32438613270563) (lf 8412634117704157593628) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206375243971) (lf 8855355999663247949896) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175161519) (lf 7305793433487435923464) (lf 16175161519) (lf 16175161519))) (node (node (lf 2214731785) (lf 1117012563684425818) (lf 7453277330577507614758) (lf 2214731785)) (node (lf 16174686353) (lf 7379562419573154644020) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595533) (lf 9371981929517390020684) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905708208312) (lf 7010510422517748121612) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 32437673615379) (lf 14227767350) (lf 7453367408067613327408) (lf 32437673615379)) (node (lf 106115691405471) (lf 954873077803057206) (lf 106115691405471) (lf 106115691405471)) (node (lf 51683154083866) (lf 9372026973210245202010) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162411) (lf 828753600833699860) (lf 3162411) (lf 3162411))) (node (node (lf 10625612834976808796176) (lf 15704342614) (lf 891820485338775620) (lf 10625612834976808796176)) (node (lf 125908377247941) (lf 8633977048683239768122) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 972859992011096072) (lf 1859683) (lf 1859683)) (node (lf 13422878792) (lf 891813891356016662) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 286731) (lf 15436177510) (lf 8191264178321450680342) (lf 286731)) (node (lf 1466531) (lf 136354743648356) (lf 8191291228506517274698) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 8855337980866691924032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6980149346) (lf 7674566185375712411656) (lf 6980149346) (lf 6980149346))) (node (node (lf 1400971) (lf 981886982677020730) (lf 8191120068630932701216) (lf 1400971)) (node (lf 1417261) (lf 8855473069064303984668) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 9150566955237920948296) (lf 14027432139) (lf 14027432139)) (node (lf 7584153680) (lf 999873891047030792) (lf 7584153680) (lf 7584153680))) (node (node (lf 3422724115) (lf 94568469331996) (lf 7674755353052736733222) (lf 3422724115)) (node (lf 101716973740181) (lf 9371900851529957670964) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 8634103163766457532500) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 972881982512414732) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 116561118134336) (lf 891820490707484740) (lf 18143888236565)) (node (lf 106115691323553) (lf 1026937269984591926) (lf 106115691323553) (lf 106115691323553)) (node (lf 1679517) (lf 9371999958209550696550) (lf 1679517) (lf 1679517)) (node (lf 3227975) (lf 7674728321559367811092) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 981870489734168604) (lf 6272640667264605274138) (lf 1335435)) (node (lf 1876149) (lf 8633886960198017777692) (lf 1876149) (lf 1876149)) (node (lf 57729796874311) (lf 1008911876090413120) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243941) (lf 7010528434717234380808) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046286980775231620) (lf 1144019867797536832) (lf 7453340377673756033056) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 8412616112101741101100) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 9150639012831959007304) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 5682272791614206427148) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 11543167020) (lf 101166479114282) (lf 46732801187861)) (node (lf 34638576050203) (lf 9150593965840568942644) (lf 34638576050203) (lf 34638576050203)) (node (lf 5704810516) (lf 1117012562409111638) (lf 5704810516) (lf 5704810516)) (node (lf 3293455) (lf 999876090070286348) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 126457259802696) (lf 114361558171728) (lf 720662262378037388)) (node (lf 15235326147) (lf 1117012562409111606) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862875) (lf 972854494452875272) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211615) (lf 5903651740395191353366) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221568645) (lf 864790093830291508) (lf 909828290133966874) (lf 13221568645)) (node (lf 1368201) (lf 8265006121918684200988) (lf 1368201) (lf 1368201)) (node (lf 119311039013001) (lf 9371972915721065496640) (lf 119311039013001) (lf 119311039013001)) (node (lf 7181451338) (lf 909828288926007304) (lf 7181451338) (lf 7181451338))) (node (node (lf 1302663) (lf 981901276328181844) (lf 999917875270238240) (lf 1302663)) (node (lf 11216124826914795126800) (lf 900818886352879668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 1144026463994560588) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130791) (lf 6272613637970259607564) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832446984211) (lf 119858847760436) (lf 891813893100847152) (lf 47832446984211)) (node (lf 35738356244535) (lf 1026922976333217846) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930377) (lf 8412724223781565628506) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326235) (lf 693635713455046676) (lf 3326235) (lf 3326235))) (node (node (lf 10671579287) (lf 119860995244116) (lf 8191264200311683235902) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 7822284280641524072506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510215200) (lf 666607518621007880) (lf 6510215200) (lf 6510215200)) (node (lf 10470088732) (lf 7453232285785140805654) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1122313) (lf 109960223064118) (lf 891797395594592282) (lf 1122313)) (node (lf 58827831894059) (lf 8412670146501176623132) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768067) (lf 8265096218100487585864) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114734767) (lf 8191237149027105013768) (lf 17114734767) (lf 17114734767))) (node (node (lf 5436088337) (lf 1117015861950873696) (lf 891813892429758502) (lf 5436088337)) (node (lf 3691421747) (lf 7527172400960118521908) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 9372062994310682837068) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523792446) (lf 7010528436916257636364) (lf 8523792446) (lf 8523792446))) (node (node (lf 85232590831888008332066826) (lf 15301640246) (lf 972886382974910512) (lf 85232590831888008332066826)) (node (lf 140200551866543) (lf 1026930672914726966) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967070875) (lf 9371972933313251541088) (lf 14967070875) (lf 14967070875)) (node (lf 3309867) (lf 7453250299084138692628) (lf 3309867) (lf 3309867))) (node (node (lf 106113677910173) (lf 123159932829786) (lf 8191291225207982391364) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 9150503897146556252218) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 6125012661583527231496) (lf 7181492323) (lf 7181492323)) (node (lf 14228185172) (lf 999900282413105174) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 548899) (lf 16643981323) (lf 118757322981398) (lf 548899)) (node (lf 15235080355) (lf 136354877866086) (lf 118761215295568) (lf 15235080355)) (node (lf 127007083520195) (lf 918839882871832640) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369781444) (lf 6272640657369000624136) (lf 15369781444) (lf 15369781444))) (node (node (lf 42333143932933) (lf 1053944576715079738) (lf 7453277327278972731424) (lf 42333143932933)) (node (lf 3221594124) (lf 9371999917527620468764) (lf 3221594124) (lf 3221594124)) (node (lf 13758980237) (lf 9150593976835685220424) (lf 13758980237) (lf 13758980237)) (node (lf 16174948529) (lf 6124985642184786214924) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013707411) (lf 109961632350236) (lf 936839988938145830) (lf 12013707411)) (node (lf 34638307680279) (lf 1053941275965440052) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107619411) (lf 9150621005030519259220) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 7453367388276404027404) (lf 3293449) (lf 3293449))) (node (node (lf 17594132414484) (lf 125357211287616) (lf 107764488405060) (lf 17594132414484)) (node (lf 106115624206496) (lf 1144030862041055286) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690034767) (lf 5460866824533992112136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162443) (lf 7674737328758622568468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 1008892084880637963) (lf 7453232287984164061210) (lf 1597603)) (node (lf 15369412741) (lf 864776894657511452) (lf 15369412741) (lf 15369412741)) (node (lf 44535120437257) (lf 8265123235300205346880) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 7674611221371986198536) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 647185) (lf 954873081494143048) (lf 855771897110446112) (lf 647185)) (node (lf 11745452199) (lf 8412670155297269645356) (lf 11745452199) (lf 11745452199)) (node (lf 1712335) (lf 8043735291414593568844) (lf 1712335) (lf 1712335)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 116559775957036) (lf 855777394668585002) (lf 99516339626131)) (node (lf 34088820228122) (lf 9150611980239078457396) (lf 34088820228122) (lf 34088820228122)) (node (lf 14295916693) (lf 1080987063388209238) (lf 14295916693) (lf 14295916693)) (node (lf 3227925) (lf 675621314945531924) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 139651399532616) (lf 7305793463174249873470) (lf 4228128799)) (node (lf 14161633475) (lf 1053965465221333046) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621479630) (lf 5682263782215928414216) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3342687) (lf 972862191973908502) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1220741) (lf 918833289358835764) (lf 101165405372442) (lf 1220741)) (node (lf 1450121) (lf 8043681221830785957916) (lf 1450121) (lf 1450121)) (node (lf 972891882211819656) (lf 9150666030031676768320) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15772442827) (lf 101164197412872) (lf 15772442827) (lf 15772442827))) (node (node (lf 1695903) (lf 119856096297046) (lf 828755801064947750) (lf 1695903)) (node (lf 12953460911) (lf 981883680853508148) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 8634085144969901506636) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121139304) (lf 7231844329804901122060) (lf 8121139304) (lf 8121139304))) (node (node (lf 84023517546408279781031942) (lf 128654940913716) (lf 999900284157935664) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 954868679756480566) (lf 69823350956087) (lf 69823350956087)) (node (lf 136354006204616) (lf 9371954915616207143002) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277089) (lf 828750302298767380) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 128657088397396) (lf 936853183077679166) (lf 14966579351)) (node (lf 117111747289283) (lf 8486367067296275890234) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 6272568599774962565128) (lf 123710025179345) (lf 123710025179345)) (node (lf 12080701492) (lf 7453250300183650320406) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1188989884648439812) (lf 5771804683) (lf 936833391868379162) (lf 1188989884648439812)) (node (lf 90068884532267570048622602) (lf 1116978477548617756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058123378647646346) (lf 8855392028460266979400) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17114685647) (lf 972886380290555912) (lf 17114685647) (lf 17114685647))) (node (node (lf 11879456909) (lf 1117018060974129252) (lf 999900283486847014) (lf 11879456909)) (node (lf 12550840499) (lf 8412616116499787612212) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 1117009263874195540) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783935) (lf 7453277316283856453644) (lf 17114783935) (lf 17114783935))) (node (node (lf 102814874558611) (lf 16643981366) (lf 972888581998198832) (lf 102814874558611)) (node (lf 1144019871287689374) (lf 1144024264971190326) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 122610245066907) (lf 9150666047623862812768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 855785094202769428) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454609) (lf 131956025983066) (lf 999906876395864132) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 9150566947541339553850) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 7010456377123196321800) (lf 15504023779) (lf 15504023779)) (node (lf 704523) (lf 8191210135125922136086) (lf 704523) (lf 704523))))) (node (node (node (node (lf 1204357) (lf 810733704162213916) (lf 828750302701420570) (lf 1204357)) (node (lf 1482915) (lf 139653681234026) (lf 1482915) (lf 1482915)) (node (lf 8486430125394151096454) (lf 9371864829330008408128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007367) (lf 7231871349203642138632) (lf 15504007367) (lf 15504007367))) (node (node (lf 81000834017446539126980612) (lf 900825483422728203) (lf 882806692772347936) (lf 81000834017446539126980612)) (node (lf 11879686285) (lf 837764092583657516) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 8855464086054305038408) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 123155772080156) (lf 828759099868315690) (lf 14161207443)) (node (lf 531458844581576742) (lf 8265123228703135580212) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14698569923) (lf 9371999948313946046548) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 972886380558991372) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 136352327729216) (lf 999907981276201030) (lf 88521223397525)) (node (lf 4765294659) (lf 126450683002934) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 6124949611188743929864) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293515) (lf 7674755343157132083220) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 810742500255236140) (lf 7010555466210603302938) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1035913683047727132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 9150566950839874437184) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 7305703361494888349704) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 1026930675263766600) (lf 7453376406470775062560) (lf 1187979)) (node (lf 1433767) (lf 1053936877918928940) (lf 1433767) (lf 1433767)) (node (lf 14966972615) (lf 8634031101774372962380) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 136350985551916) (lf 7674737340853250474026) (lf 117110136283269)) (node (lf 105015911211163) (lf 8855491096656953032756) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295802005) (lf 1144039658134208598) (lf 14295802005) (lf 14295802005)) (node (lf 3277079) (lf 6493947549655459119124) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 123158993305676) (lf 882809987549134910) (lf 6375596059)) (node (lf 42336097181763) (lf 1117018059967332406) (lf 42336097181763) (lf 42336097181763)) (node (lf 1144037465621381278) (lf 828743704423596040) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342697) (lf 828750302432985110) (lf 3342697) (lf 3342697)))) (node (node (node (lf 73735) (lf 1008905281906409524) (lf 855768598575562778) (lf 73735)) (node (lf 1400875) (lf 8855337961075482624028) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 8043699260418551283784) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207784521898) (lf 7674701293364533772296) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1140957193) (lf 136348770959446) (lf 8191120071929467584550) (lf 1140957193)) (node (lf 106114751766673) (lf 1116991671687888948) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 8855464088253328293964) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905775325369) (lf 972865489837752332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10604437638) (lf 12482723894) (lf 7453340386469849055280) (lf 10604437638)) (node (lf 96114251527134608856825886) (lf 1035933474257109046) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 52232909905947) (lf 9371981937213971415130) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 7453205263087864905748) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732817) (lf 14630469718) (lf 7453376426261984362564) (lf 35736342732817)) (node (lf 125907840344261) (lf 900822185827434554) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272225) (lf 7231799291609604079624) (lf 15101272225) (lf 15101272225)) (node (lf 12483387450) (lf 7674638250666331865110) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 900799099506311300) (lf 125353654517814) (lf 6494001599448057430048) (lf 900799099506311300)) (node (lf 129205167038635) (lf 8634085118581622439964) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 1026930672914841672) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262452797646) (lf 972888579313844232) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 14026940553) (lf 1117019160485757030) (lf 7305793449980110340134) (lf 14026940553)) (node (lf 12550824083) (lf 8633995059783214399540) (lf 12550824083) (lf 12550824083)) (node (lf 132505178546321) (lf 8486484175180238897236) (lf 132505178546321) (lf 132505178546321)) (node (lf 3187075) (lf 891813890684928012) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 12482953274) (lf 118759067811888) (lf 120409073901723)) (node (lf 1581121) (lf 1026932871938015286) (lf 1581121) (lf 1581121)) (node (lf 1794261) (lf 9150621013826612281444) (lf 1794261) (lf 1794261)) (node (lf 3309887) (lf 936849887495585812) (lf 3309887) (lf 3309887))) (node (node (lf 8265006124671624773776) (lf 126458870415456) (lf 909835983359918150) (lf 8265006124671624773776)) (node (lf 56629748359235) (lf 9371972912422530613306) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772475619) (lf 7674539163777948139528) (lf 15772475619) (lf 15772475619)) (node (lf 14630871130) (lf 882787997316579350) (lf 14630871130) (lf 14630871130)))))))
set_option maxRecDepth 524288 in
private def p37848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158c35353bd80c609029ddc0f1095202f2396c72d01794ee608284b301b54ede28b9236a76b041496cc4b501b5291696c809e946b28d41ab8a44a7670b6406d53b185660df29d7c38103cd4eb63c5870ea7574b2c3c653a9831a07e29d3c28f05954e960038070a5bb4b7405e53a385564ac29d0c105273d1e663e38798a73f023c15880da88eb024423a539d80be02f439387c50e1e01d400392b2a7370e440fc52df817a4b7c0a94479812211e29ccc43709b14e4e0de808527254e5e25a85c0a72b0c6c95f539382220c6c98a539184f2004c0b6538f8d961a9a9c1d38308f14e3601e809ea7174c6c3b5470781d212ac3835389894a017c1d28431081d4e1e07484af0c361c1a9c2c7a309b54e0e01580da8e631cc405e5381817a1c9c3e2870f00e94dfe02f8152a6e7030c0649372a6fb0d3c0f3537b8b8a4912555d31b0f4d1c1e219805f0e0d2a9e39380bc95432a9c555835b15414de61728396a5674acc120537780ae49729bad31b0ee94dce24d80a8883b0ea420e537181ce4dbe02f8078a6db039c15392bea6d7017c969536980be010421c8072a6cf0e0416953658b8a137a95fc05f25d21ed43b1823f0026001c95f52e980be1c5c3a092e8a5bb4b741215363a5c21d22963c019017a4b1c38053618f6a1dba9afc2b50d114d7603481d702b51e1e3e18786a6b70834150535982264ca23cac7810f294d5e3da874ca5b34b6405e53558e5202f2964c32f017a4b240b65245817a137c92287268e6b00fc02f80e7031e01cc39a8130a6a74c740f3535180be037c04d8073269f4c6c38f534d82220542139c32f04e54d2e28b85950acd4d260438272a68f1f043b653458f561e04392534381364d063b787b50e454cfe04580f7053e4c2299ec9572677275c09789248e5f1cbc05e533985e20c1a937c76724de0b2a982c207260a4ac299bc6c3266b167c378533383a20df2998c2f506b60cd296bc0f525ad1cd639a87c70e214cbe1788334a65b12dc06d532b81e61c32954c0c301924aa2994c06903aa0562993c38d01f607e2992c2f106094c8e3e28766a6430dfc169531f8f861d7a98ec75526371f0c3895319831e079a987c063261d4c5e2e181eaa62b018405e92df02ad4c4e08185e304014c4606b837ca5cf1da497382cea61f00fc038471d8f8e1c72956d2ad059d4c363938767017a05a413c530b81f24c2602980a6a60f021c031820725ea4c1613a93038eba4c063e38768a5bb4b743af52ff80c64bd297ec1b3032202f404e92d98e4e1f1438d470d8116012405346ff8eb61d8c37f870d0e1e1e4c96c478f8e5602f2383c0bd0e4e1cac37f87070e1e1e3c96cd2d900e94bee05e840f0e564be63e1878ea5ef1d6c97ac20704814bce0ea92f180d2057a977c1a703f14bb61d2854308254bae06d802d02b54ba6038800502a14b9e3e38772a5cb0244971c4b101b54b6e96d80bca5c31f0c39e52df8e7a4b763e1872aa5b71cb493281508eef1c343bb52d98012103a96bc08b034e4aa296ac7c50e711c0e0308702a5a701c4955c0bd25561c3a968c7c10e954aee95d875aa59f06ec0a852cd8f8a1d6a965c7c70e8d1e2e3e2878aa5931d1c963c7c70e514b163a587c10f394b0e3a881e8830f02340c34703822202f439387290e561bfc38187070ea21d1c39e81e902de16540a952c18226056239fc73f0f821d8295fc15100e24af639c92bb8f8a1c3a95cc7c70e694ade3868762a56b17ac32752b38ec602f4386872e831702340c552b1840e08fa0c5c11b03154abe16592ad817a1dc4955c7c50e4d4aa602880a6a54f03141be52a58d821bba951c08d03150dde0ec84bf0b810dd635c86d8842f0ddc06a8374842b085410b86b4a5431b3494fc3290dc54a762a686e0a5371aec31c86d6a53305940cb5297820607fa94ac5110a554a4e0ec837901b216fa948c21100714a3e36286f0a51b145c2b3528b83c60e12944c10307354a1e1a2834705fa0a1a942c033006a1822941c21b05760a1a940c2b9050949fe15b8286a4fb1aa4286c54b0dc1140e28180c70a1949ee2888528a4f3007c01a83eea4ef0d141a4808f041a0ae41435275897e494a920c3690689339618881170281338e1d8924099bf024425c83b108f1337666e8cdf0c5e18ec6724cdf99da18c46714cdd99c2337c31a8cdca4e73a142178e76a4e3001c00082a704820b3c3ad926f8f8a1dc2936c0c3018e16e2935c0c701ae07ea934c06d0839499e03380fb00fd49963e0873ea4c7033406980388423083c10886b4a4c301b425c841ca4bf1b342db525d8626050292dc06d0dc21b3c21252598d320ad492bc4c301b5495625a9253839a16e2373c6cf0dcd494607d8067089a01fa927c31302951eb63e287ac8407044c0a141fd8406030c0fe524d8a9e1ba2925c6cd0dc949262ed9247896a142a922c7c50f45490e15a8686a483024425c8470a47702441d5923a8b7712cc036843d0752107a2dbc5bb01ae16da91fc1cd0bb612d42de523d80ce03fc225807ea47712342588470a47312cc222841c844b08dc1128038a46f11742b2428985760a2291ac213050948ce22e856aa46313a427e80daa45f048c0c2522d8d7e1b6a915c51b0a3a00e2914c6db0d3e0c12913c2c90d29489617a834f0665488e10982b7049148862ca921f8a2e159290ec2c90525) (ReplayFast.packedGroup 6 0xb2c16783812196186c34690bf088a431a3a5c2750ed21dbc3e387b50ee61c8c165809b06fe4ea20afc0690392057a3a3c087037a0cbc9ed816c8e7b021c3ab87530f821f1c3b6874727210fee9a1827680f301e41fd873984b246121fdc3fb2086439c8928fdd0e57021419782af040e09e43b587c30e7a0efa1fdc31707f6157e12c912887f70fec265c259209d107604380f30eaa1dac0f38275031a0a3c38643fb840e021c154832f04f21dac3e1875f00c60aa4958825927a10efe0de806306364d3218ec5db24a90c5e12c90f080f30efc18b90fb22be416c8998e5d1fe6461418e81bb01d2081c04282a700c60fec7c3855f07f63e1c02881bb01d2081c04282a700c606340d390af084a01e420e80f9239610ec8e84425822206ec074870f0e261f143e187390eaa4dfc91081e8883b03a403c8427083a09d43b487c70e521d4c3b980bd03d20b3c25185c309961a2c28591ca883b03a40388041237201e4045828f015611ec24d91cb09ba10c48e791c100da12fc20e43fb822203a41038085054e018c01f930f0e1e1f1437e875b261a006412084a3073a101c8e0806d08490c760dd80e9040e02141538063063a42bc1fd818d031e3e1c2afc55f260e09d430c876b0ed21f0c3e387130e521dcc0388079017a0b3c020840327a5157e0748207054e018c045828f00a6029c05780c1018e03e418991cb0abe1f0c39580bd094e47043a5842580c61074212870f0c321f1497b474b806a162c0a4441d80e201e40208427083a46e22afc0630e261d7c03c8241084e10c430c8423238113769dd84a90b8a1c9c3e287510f4607b416484dc87f704440dd808500c605bc3a487470f861f1c389873d0ebe1ca43a9807100f24dfc12080bd03d20104200861909964d5a18ec111037603a41038085054e018c18e930704ea18643b587690ede1f0c3e387b50e261cf4394874d261e01c403c8153017a05bc7c3803b084e1004251818d24ba47040138035083d0c7607a80e9010a022c14792d71f0e014c98780a70e1e06343e2874502dd0c5e1df83fb21ce437471190371f9e0aa4043832f00be03a40de811120020c7418b874b02e605b42ae818d261242141c0855f22263fec3b487c70ea61dec0f6835f0b861bac2db4ffb81d2017c04382a904f24c1400380f9221e01c488a87130d1a1f0c3ba93668abf0444043855f1ff609e4104c2090d4d4c260c6855d01d2017c04382a901ea4c143b487c70e524c2405e911309464fac92953098ed21f1c394876b0f861cf49f35305810e022c13b828f26113fee3b587690f861f1c39e872927a91d2e074805f065e021c15487490e961f0c3e087130eda3fea807c05f00e140060de80e900be0cbc154934d0e721f14387805f010e4ba43da876f1ff74e9413c43fb877e022c03182af07f64f4418d8fb51fba378c7eb8085037a03a4197820704f21dac3b4876f0f861f1c3da87130ebe1ca43a987730ef61d3412080bd0c32128c982855d1ff6403c8008fc307024d9c1af82cb0d161bac147868700a6031406a80a70b7a063498b5001837a03d40e6900106fe07e4042818d034e05b40868f32a00303a415782cb051e4b5c9878f329ff703a405e93bb095e402c80085bb1ff6010403a843920214c16042817302e20424086818d1e66014492e43fb855e0fec6fe90431f6a03a40e092be87f70abc031808527ba06f415783fb22491dfe0e685d903f51d8e354865e877f0efc3b1855d260a1dfc87390dd1c4640dc7e78eeb0552021c197805f01d206f4088803d052209dc3b587690ede1f0c3e387b50e7a1ca43b9877b0e4602f49c6809b031a064484293e722264fa41bf81fd27d7176488853e985520d7c16886eb099248fc88753e781d2017c15493d5817a168c0a9477f86361dfc7da5305877e4c141df8085037a4f5487390dd1c463f3c77582a9065e017c14882770ed61f0c39e934ca7cb17640fe53d5837a021403182af27aa39048928fdd1dee0cbc103811101be00f413c876b0ed21f0c3e387050ebe1ca400c8245017a4f8e1ce84070c32128c9f0d16b27bf01b421253d5855e018c04293d527bb0cbc10382790ed61f0c3af92b0a7ab0abc0de83fba7aa3f5a1dfd0fb22be416c8998e5d1fe63c3403182a7010a081c07481bb022200f41488275260e1dac3b4876f0c321f0c3e387b50e0a1c4c39487730e46006403a80bd059e027c1df83fb27a713349abd1b9238216ec8e54763a7a61d8c982d03720863b1c81e8063055e020c14893048ec74f4c04281bd26ae06f404282af0ec644947ee832f040e04440b993dba68e09e29ecc5d927af07342df5303a4d616fa3b1c2af037a4c0c088876327ab38d407492be8ec70abc03181bd010a0cbc3b15303855e018c0428fd71d6e0cbc9588291260609da9e9d3d3206e0c6c7da53d3810a06f43bf9357a1ce43747e78eeb05520cbc088829102e609dc9a3d3470e951dfe0428063055e0c6c7ee8de31fae3adc074832f040e00f413c876b0f861c4c038477d8f6a1dfa3b1d2b102e64d5c3b14363855e06f419792b106c61d7c3e1877ca7a343c418d8fe88f431e043d053cf8f8a1d129e6c10b02a14f2e01a83f4a7930bc435353c7839205629e2c1c901b54bee21792fa8513023c144523d809e48f29e1c6c50d4d4f0615d8688a77f169c36186ee8ac7)) (q (ReplayFast.packedGroup 6 0x4b549918aa704ee1b2c198831ea6e709d49c5900ea6db017c07681b3054a021c0c7810d007e403c38787110e2a4f3c3db92b90eae05bc09981e90a264d9e2cb8564a6a7026c9a08274a61701d4985935321e14d5e08181faa6a73bac071829103960a941c682591c4600f49a980c502064d5c8875365a57a403a9abd11506e60cb421d8277271601ca9a9c03d01c60a440fc818d26a3026c9a6c71f26874c6c8075327870a090298bc58703fd0ebe1d783ad0d694c3e0df87b6a5d34ba491c936124ca09d438a8007201d4c3680792bd24714c2e87883171c4603a403a81cb2616157c7b4530b871a03d40e581f9031a4c2c9788fcea61700fc08681bb201e1c3c38892d525720544098930985de0c12976c19325d94c1e0818504a60b4aac92a52fd8a260f0c29452f7884e156297ac5d90bc6451c25491428abf01442af52ed821a1d1a26ec0f109b91c0e0df870284830a941204a4581062912959c06325654b7603192dca59f038497e470781121c1a960c2a7270d1bfe03286fe8e8f0ab43a3436380c60d8a139c08704e54ac60759398a50712a49b2528185524d9a93fc2af272549d625692ec8e6b043439a526f81064d42930c1b52799493e03693b8954f06d49bf47c7836a4db23e2c08327191f0e15593068f83015c927407780be01da039c05f00e505b6042816c847f018c11f409f8106027a051c083014509d6043827482df02140b74173810a05ca207c065081d026e041809a88c70224231440d80ca1032209c06508251046032841082e302140b8424580c60912121c0630485055e030815682a701840a9415580c205520a8c06102a111860448460813b020c04e40a1810602823dfc4d5090909e6043827888cb02242324277810e09da382c7c30e091ef63e187bc8e6f1f0c39b47b78f8a2a9a37ec7c50df91e5e3e287968f031e043df47b38f021eda3d5c7810f551e263c087888f0b1f043d947578f821d5a380c7c70e011c2e3e3878480331c2c00c47098e120062382c70500311c0638080188dfb1bf400c407181ce017c038525d865e06f4156835ca4a3017c0d980e9007e063c038524980c64e8a91cc11100c24b3a3afc1b30ebd48d602a9372a45f072c99352238d9e4a728e7c08f250546e6047927ea227023c94050fb8bb249d2672c05719c9400603692388f6b040c9244471812211c2057c08b015d02ae04580aa88e702442394477812211da124c06b04910a36047828c850b023c1424287811e0a1a3bdc08f24690a2e047828a883f01b420f407f80ce01fa054c08b0151029e04580a6815b022c056415b80d2056a3b7c08d245d06160468184830702340c14189811a0622210c06d0841108e03684228ecf1b3c370475b876249823a2c04f24a11ce603592228abf069c8e044cb85824cb21fdc4a300f30b0406d407580f201d487d915f02be42bc82d91330e7239740ae87291f0d0906937827482bb03b40d98207010a0a9c031810d031e00fc987870f0f8a1bf43a2875b00321d7c0b792f5256217c428c8331017b1b24353407580f2090403a80bd2086439c8928ef7010a06f4157832f040e09e43b787b50e9a157c3868766817b0aa40af80bd206e3b1c81e902701060a4410384ca817b06f41fd815d017a38d2038d35300e105761548069040e40040ae43fb810a0aa486e8e23210a3bac19780e9032200f414883fa8ed3371c0c98daa82b3072403492c080eb01e403a904321ce449404281bd065e0abc10382790ede1ed43a681590ecf425c3af87291ee51d7e042810d031e05b20acc0690392056400f8109237101d6120807900ea40f486e8e35037a057c05ed08d070202f43948f6e8e7b181401c472982261c9e034815c8e27126c28340bd81d2063c9a9930e80eb090403c91cf00d21cf403a8dfd204e02f492e8f48817b0e040db80e9040e018c04382a901164c3c38787130f8a1f0c39387670eaa1dd405e827503da079c9b3828f099e0634985907080eb01a403a925d0ef501d61548087040e0cbc13c87690f8e1ca43b587c30ebe1c4c38281bd00c604343a3818f1c1a03a401f80bd25ea006403a84a30c320e741ff8427083e42fa3bdc2a9010e081c19782790ed21f1c3bd87730e521dac3e1875f037a018c0348dc71ebe03a41c080bd25ea4d9c1af84a30c321a2c3758687018a035488981588e7b0aa40348e23206e421407481bd065e0e0439e8f6924bb044c0ae473d831e1cf40f3525581d24c3a8dcc0f501161d1c0c691b8a39f057c03c51c181ea022c8dcc0a90b0e07ea889c109003e0cbc04382a9011609e43a38769031a1f1c0538773274d0906120825922a11c3603493c68abf0214084811302da064c7b9424180f20c5c2af82a9010e081c0af82410e1a3b1c8138291099709d43b487c70ee6132a386c2070552096478090a301c60a440c8870ca003042408987471ff73fec0c8818f1d493fee76d81931ebd1c36043832f04f21dbc3da87230e8e001404d44cb85523fea120c4cb040e021c03182a9037a0cbc13c87690ede1f1c3da87290ea61d34120874702e2042412c82a900d2428c076838103d6056405e81d70b2e469a120c0f3040e0634386828f04813fee0768381059509063b487c70ee61dac3e1875f009203cc03182a900d201fc1208ffb01e203b486390cb088a186c85f4ffb8552) (q (ReplayFast.packedGroup 6 0x4fbe1d4926884ef09dc9f7540787520fba13bc4cd051e0c4c0d68276a7df4fbc9fa932181ba030c06282a508761a349b7870f26421c5aa02c019204d13360d980ed040e018c152808704ea1f0c266876b2602186498d935526de128c2018427084647e29f7c15d1f3d4fae9d1825900ea0d349f58dfd28064fbc7a45403840e0a9492a870f259a4c8c11f827928030bd419a53eba74e4e8c3b4805327d51336152808704ea4b9c3b5930126364d54266936ea7d74fbc9f593f582ba3e8a9f5d3f527714e9e9d18207054a096403a80191bfa409c0e5838d03f2157c0c68f4925e200fc7da810b278e49529d1c209206d0fee25483fb03b245e29c2c61b274e45aa9b9c7b725853e8625483fb03b2451a20ec7b727090906024807f00ce022c0768207054a3e8422293a3051e029c05584f104824fac9b9865f0c0a4c2a120c1b3040e0dfc20e931f04824bfa9ffc2c10d0d3e8602493fd1f414c2e09b821f00713e8607692e72616468a7b4c209009201fc7b4844527ea4e8a7b4c049003203b40d98209040e018c15280871ed21cbc9b093f504e93da600c80750116019c7d0818f0092082410381b31ed24fd614793f4a7d7266c1648a1a9ed303b4152827525ce1db43ab91a3099e07a23b4c019041201d43b493eb018a030c07980f91cfa4d646f1811100a203b40d9820700c60a9404394010e5e1edc9b0875104ea09e4147832d27fe0dcc189837f04ee06340f585c51ed150069ac8de3022206cc10382a509523a0437c93ff86fa0cb41a4934705ee0bfc0c68140a7d701d410480190ed206b403a820900324fac3b453fd851e06b405353fb83661db498092d10eae4d540b781e9094615742cb85c31d024fe60ec85b89f43128c7cf84a91f42076403c47698366081c152876901e603e46e38e7d031e04349a3832d0186031407681b300c60a94043837306fa0dfc0f387510f6e12a47b453218eee4c849f94769840e0a943b48275051e014c9fad36d014d4dce32f85f90c0e08e23b4c0ed0366018c15280870eda4c04968875726aa09646e3818f021a1d7c0f4816f03ce0cb42cb87689ed31be474047699d020dfc37c8216862f0ea49ef40198412081c0438075069a006407483170ed20c5c00c820900ea3da4062810301d2081c15293f526e54fde807803d1e014fd60e580e9054a0e349f9870f201e4dbc01e8f2508763ca29f9c207264609e49f8c32d06e54dce7808291007a4dca9eac43b1e4e178c79253b981d2081c15287c304ea4b9c3b586371f9d470630c93df1e353da61048207003201d40e5874b062e4f54780474b81d20a940438291007a1d2a18bd1c10032082403a93b92146018c18b4ce5a17e18649ef4317a6b23f0c08881bb062603a4152808727de031406180c701f2431c18b818d19ca1c3c96a93cf0f6e054c0b785a30aba432437c85c099cb4dbc21d90ca862f03a413b8ce5051e0d2418b8f68a7df06b49f5534782da4d1c13c53ed865a05b29f5c31300a602a42c5814aa773470400c805301d208241038063054a021c03a8f5f021a495401f870f0e224c8c95c827504f20a3c9dc832d031a058c05387b7018a030c07c837d218e12a437c90c8a38301d40e58053035647029f4c21104714f9e98d8072a7bb13049edc3a9083d4f560e5838d27a708049e6c58903f14f1e387871126464ae413c93b9a64a04c29d1c2410f854e4e37c8378a6171a348d44241a352186c8cc401980ea006407182411db64c2c6d5538d8c364c9e1cf840ea617038c78080dd071a4e8c917424180324e3403a824101e239f406e8e4f03960e34887c5e104011dce25993de859b03641b94241a61601d41048259040e0a9413a93010ee6012403381cb011603c406e807f04820b341bf820123460b04918424184b2019c0e5808b01ba443a00cc209040e021c03a834d048200643b4cedb05224c9a00cc20700c60a9404393b91b560a443e182750c321dac9b092e10e461da40ac8de3037604440a9872f0816128c73993df073a0ea400c80451cd11da66d587692726371a9dcc34d04b24ee29ddc4fb0d314ee67808291040e021c99353a785824e9626080daa747072c9ccc58904014e4e021809a848309049c6d38d1c194e462788698a5cf0a949738274a71b0964851536d8b1e02aa120c07504824db4727538b8f4613629b6c38d26d94e1e37c937f85820dea9b6c0f5039606ac0fc424184824c2e14781ab26554ba6019811d062a08e288ac2c106e5090603a82410411443e8d4868d0996468a120c207010e0904880c34d07093bae08881b30e361c849e7875702da079c196831786fe0dca104d30b210a03b403a83171c4608247758291032200f49a84209841243c27e7d31b26dd3da61528087059609043ba8007268510960d9818f007e01c2104c34d26da3da49ac8fcf00a203b4104828f062609dc0c6831f201e4dbc0209101084a443c389c0f9093602aa212c43b22290c7e08881b30e1e4f3c212816e84ef01440a5858b015d0826028805f01da06cc152808704ee0824003804104ea44043b5930126361dcc9aa936f059e128c21384cd0d16443c07c871284130a940d980ed25d20444807870f25aa4f3c9918aa702de05b413a86cb0a2e0cc4104427781da0c4c0c6814b04ee403c02091010a7a444213bc2a5036603b497481110e1e) (ReplayFast.packedGroup 6 0x4afc18d93b984aa46129d3d33f1d6d4e8e00c825704aa393a990d3a926414b0e96a92c2a70b17e430b536783aa0acc1c58372a6a706cc0dd8fc2a643072c1c782b30556081c0dd8111260b4fc49a352f580d24f1292bc1bd03763fca928c1bd036642ba917c47b0139477e2f48610a383036428251a78aba05ca8bdc5db03fd45de02f93670f6d45d68ba870f201e00140038746a2eb0cbc15693cf2646410c0098278a2cf063499f5147a11a43c284bc1ab267d423612a8018a0870cbc0de816ca07b072c0fc4fe986ce036a7b9c2b303b24ed27b7c1d9063d3da634386851e4b17fc32f4ef7873e103213bc66501b5006613b801922a1132e0ea8069099537f615587c325fe0a3c95b80a70e2e00ec03b474b82b600d4934455f83d2027438e8752803309dc00c912889bb0ebc1f944c9807a064403843fb89860fea205c4bf27bd0c7e1609256848312fc21142098bf2197a0aec7370e3d01d62ff862c803309dc8278209040e0a9c03a829104ea4d8439180e3010e018c13b8019036606442af872f1bfa02840228e4f232248f48d184c925cd01d613b904f04ee3c0400c820904ee01d41208e4f02ba0c7c20544cda63a07a218fc31f01f2468c99091a8863f057402881b301da13348ef828f014e02ac0c6849b063e4fd48c844cd836603b404382a700c6468c266828f014e02ac0c6847b063e1374807936f234e01042138431232246641d48425897e49a20aec15d1ef9102e9ac8fe887f71be49ff424187f609dc104824100310fee07982771ed10906079824084ef01d413b83fb21ce410c8928ef7010a102c84b81b301c20964720803d0e963dcc9ac84251fb9102e89290431dee102c72080df007a1d2c7b993591fba06ec8b34dfd807a037c9a9474b8326043401e80df040e0aac9e3900e88170e340e580fb273248ba1fdc27700ea082415383fb01da102c81e8ec7040e0a4413a876b263609646fe803d201d102e3a5840b1de200f40c881b301da0d34038900f0e1e1c449e792b91e4a3dbc9ac8fd702221f1c912816c9e4b0434928440b854e081c205803d0abd102e0ae8ea526b20c4c15380ed010a06cc75b81110816010478b815d1d4a3ca4846818d063e4dbc213843b08663c9478d914389664fba846c057029614f4793440b840e018c807870f25aa4b343db86fd154e4bfc251839d081647023a5c74b04b238d281bc48301393e8606280c306e51d2e7d0874b04b236ac6f1804326b2371a7d0c207054e018c12c8111010a03b46d5829103224fec13a474b840e0a9c2af82591b55157e076819105224d4a1fdc209054e09dc03a83fb207a3b1c81382070522038c0e582750ed64d8498d872304b237f401e80730f8a4b9c269874b020641c21fdc20904ee01d400c8ef1211a096471a81cb01c60a9c1fd92f11fad0fee01e900f0e1e0e340e5808500c606ec3db83fb2286040c10092f522890fee2549387228d082681b820921b909de03a825904ee439c82191251c82157c84b83fb1f4245d28b5c4b324d13e8607381b3010a0aac103834d1f42403c38792cd2646492497f827905ea1b241909167810a109608884249f4303e4155820700c600ec0209167093602ac14782750f861dac980861926364d542dd936f080645aa212c2ab040e018c807870f259a1edc37e93e325fd0fee07381b301163e847ee81d526b23dcc01f80e7036602141558425201e0dfc38783fb018a4fca7d0c111010a3e84020916722ee1c3c9b7843b22f545de1558063259a1edc97f84a3094e186418b916a9f430aac1038063201e1c3c96687b70dfa4bfc25184a7073a4c122afd043224a418c2af8fdd1ee600fc04281bb1f420e348bb917aa60b18649f0517781ea072c155808b22ee01dc38792cd27e64bfc0689384a2ef03d421384390866459c8bb916b0936178c89ec4b30a093e861c680f50396022c8ba83fb81d60aac031900f0e1e4fcc3db80d107f509de12c807504ee437471a8063054e03a489e8f6f1f42450c8a4c0510ed13e869ac8fd7207a06ec0288085011645247d084a9018a030c8a386f906fa0d2417b82ff035a05028a4c7b70e1e4dbc21d91488abf072c2af513da07a0d34086803f227a42340c792550e1e1c449e792b924a31d7c09882f1066544f6928914301f240f40748085054e018c04581cb071a418c7eb81bb24aa1c3c3db84a30582036c1bd806d0df244f42579146a4a303a481e8085054e018c0459305211a06cc928925506fe1c3c9e787b70ebe3e84254832d018a030c9c99146a60b03a481e8085054e018c04580f51f42418c7eb81bb2609418e0e592f09f433e84253806d22791da607c81ad093a02a213bc27701f24e8c10382a504b201d41a693a701da1da46fe94031e9201449ac8fb50f8e06d418c91df051e02ac24d90630082403c3879323066a09e23b4c27701f24e9c9d180750ed24ee49f551df81da03e41038063054a021c13a87c325ce1dac98086190d164c6c9aa900f26de128c02084270806141c24d842323bd4ee69ac805101f24ff49dc53f58082403a9dcc1b301da081c03182a5010e09d49dc87c30ed64c04808861926364b849aa8111154e4dbc251840b084e108c8ff53eb80a603e49fa93b9051e12740554277a7d64e8c12c807504ee37f4838932120e909de9f580f5280a4e8c03a82770ed1)))) (q (q (ReplayFast.packedGroup 6 0x4ea60e8833f05720dca9d3c33f22254e8e04c848aa73719441a6825f06854db607b80aaa6cf06a41ca53538c6e1014902510f869a443a9a3c5e90c1d4cce19486e8829704540c141458296007c0a2532187be185a982c2b906f50fde1d8841e87db0fb401183f6a5df03e405552ed87560fba964c2f706914afe3508528a5531abc30b805b075a0fba92bc3e10c2d494617683068ad316642b45235810a022485f520f8d721b6a8fec2e5073547e6295869d0db547462fe85fb0071472e33780daa2f704bc0cd517784fe0d0a8bac20d050d459e35b86da85b70b6c1c9514789aa121a0ccc0850106078c0cc510f83ba0e52864c4b50a02036a863c5eb0ca942fe289856aa1770ae419f9332a147018c3c992f9256e1e3c00793bca0eb022c07a80daa0e30ea421f9268a0c701540544fb98b0e11d27d9cfb30376418a7d9cfb91f66070c82e4fb9838206f40e28fb8a0d3040c8bd5063837e06f47fb505b874a10cc78d500b839a040c96c4fc3832a026a7dac04101d210e40394f5f85520e04397877d06b93cce020842d1e37103c786d3ad00e53b6e02480a89d6f0ad434b84b70d0537f608d870c8b5f02342d885af01b6009c0c24ce58aee1dba3b5c0c7018a4ffc2ff86848ed3048417b81828e8f070418d81508e7b03940228483013d01d634380750d09181e303873c8e6715742dc4515896a16fa204c409095212bc8fc4409a41e129c8fe43ff806a045c08c83bfa7be0c8630f86250d69059e1da83b30d6902c604382ad2591006600c80b10a29058e95d93bc82b30c6c1df873f047d053624e81ab015102c60a680b3016a03748a380192746039c07580df0162409c8388ec702b245247a44159811600fc0ac82b3071e072c92793f320d21c3c03b843320e9056682d81591f6a413c0e48391221d056618d810b24921cfc0a840b1829a4e8c06f80e7016a03748a3801901623b6c0b181591e1a072c1c7935926423ada0acc207065e09e43b592e1077e056475b41639d4a04340b18f0d03960e3c159803f27e61c3c03b81cb071e3ca49ea820082c7081c197874704f206343b592e1077e058c0b38320816305349d180eb01ce037400c80b107fe3c6c8a490c687ff02c4028814d274603ac0739147016a00641ff8769218d0ffe10392d7034e0a3c13a876b25c24c7c924815907fe10249e8918488130e442f081fc87ff472c1df900a816305349d1914700320ffc07580e7016202cc05a80dd1e663d7c86390a3007e043415982070716432c6fe818d268e0cb49b38fc306e6035c204870f0e6601dc0998427087210cc29290bb217e015424d94068813081c03192d5259a1bf40a992ff073a10246724dfd85660e2c865906300ee37f43878fc303aa4fca831c08b087210cc85d90bf246a493a6fec20700c601dc6fe870f0c324b5437e93f302a60e7406b840927be42fa799c0b3016a03741c781cb20c63ccc9d482b3039604341c78207260942be1d783ee9e67072c1c793211e650ffe0a693a301d6039c8a38207016202d403190c9215e3d7c863832f021a00fc13c876b26364c7c382839d00ee4bfc21383ff0c3244a485f50c9829a4e8c07580b1016a03748a38019219209547be810d007e46141038063065e09e43b5931b263e1c1403b92ff073a109c1ff8619233244a6259841ea193081c8e58f9f065e043413c87470ed6063497083bf2016059c8d14f1b871e3c6a84bc58d028d423622184229e37072c97745f18d2e0baa28cc5870151145612a9128829b05348469128874f1aa4371431f888e01fa0a6d14700324e8c0a683a70a2a06fc0d981b105660aac103831f0a323b6c864803d201e1c3c9918279065a1be41be4519863e095428a81b105660aac1c78518863f145484b80f7011606fc0d981b126a64324034831e8a2b14542f88f1a9fe71c3c7c3c4a90f6d3c6e12a834d05863c048518383099117c628a825505660aac1c781cb0a334fcc38793f68a2b425c15585150e1e081c9918275051e09e419687150eae095485185f10a323df22f8c2b301ee0144053818d03ce0dfc2f883729e2f01a40ea80da8be306b49544515a01e00ec07b933f053e4db2263c5db040105360a68019074f0954827414da746451c00c814d01ee04041d393b8880f00f421b848300e6100e9a7809c874f49441558207065e100c13c4321a4ae3c020b3c1c92735058e75b92ed1e6505369d191470556081c043806300323fcc0a68407037a49441908f0d007a403c3878711259a4c8c38e92b925fe09e40b1816702b2027437e8f870be204cc28a83c1074e186c8e84321837a49441558207053e4b5c7c3803f0642403a203c019228e4e8c7f982ab040e021c0319167080609e41978f0d007a403c38787110e2a4b343db871d25721d5c97f84a3080e3e1c0ac90af032202740f4847b0b86131c8e586970a11101e9e7840688070aac04380630ed64c0498d931f26aa403c9b792ff0946010401e84270806186478b93db1e35459e00c93a322ce4ee2190c70f259a4c8c92492ff04f21b2419883208a330aac103808700c6043401f818f201e1c3c38a93cf0dfa1d5c0b781e90a3245da8b3d16722e9101e08681930dfa05bc04e81330be2101c28c83c1074d495e9768f7c9fe70aac10392571fe60cbc8ba8279031a1dac98d900f007a4e9a92bc2ab24ae) (ReplayFast.packedGroup 6 0x7eaa44c80b0fce10143fa548780da01aca42c5f70c59520e38a8791086210340048072a9030a9c95946ff8dfe4ef2a3fc58d028151f626c93e7a7ce1e9aa3dc04901e601faa3cc023005600c401b922b0a8151de3c3879aa8eb035c0638200a8e7031c06286f90d1151c624a9341875611c23a6c32f05221d340b6800500264d023a6c74d25a24d843908273000e026aa37c56102e54d061529340a8db06ec0888156a8d701840e1872ea8d303d40d080a6a8cf0ee435a54658af2338aa31c05907e20fd429e8456a8c3047c0ad545f8d6a517625e8657077211caa2dc6bd0d7e2e8aa2bc9531242514609789d2a5d701a4975544f925e0264489544b92e218c44b753cb82ca159a976c0990339456e36686e0a2631aec36b477388aa1dcc22c43098d460c2282ac5eb0c1940ee0e593ea8a4f1a842938610a04317dc30b4f538c2e016c9764f258b321592483c5ef0c9d23ce1ea83e5007123a600f93ca91c30d5c1c248dd80aa02ba46dc091011e3c9241ece1b21da10b48774821844e0ce20b1c16300e50ce63ef833910421f542c487d3212e162406680c9011a20f42ae816511b61b9436687630b824154470826b11ba169448348e1811e023481d48db805a00742a581430bbe512a41ec57d0ffd1d8e048808f0ec5208619c858928a2425c425883b0b0e022c04688cd013215f441088e68673514441e90970672162c2bf88e71096236c2c6883a91b72334045808d013220860b28ebe8673514441e884b10420bd484b88d511c223a419c88f3120a09ac32885e70bd623e448488f1019a02fc46d93210a15236e048808b011e128446d83df09ae231a784c6c90bde1a9a479c091011e197c2f385ff0d4e1b244804339a8a220f4470884b104216042c788e71076059419c944f120923a6289858111cd238e17a835b28752386a28883d1096208447080cd017e1424471890505ea09ac84b869707260d3419948e3919a235406580c90122022c018801d011e082433188f907ea0df448683c906b61a5c8988f090522456a470d09728a220f442588f111c2514c48448e1919a23540488031003a023c26a88db120a082447c83f50792464a46dc26b225520f641e87f891af134c34748838d9221ee2f486a69083235c46d859911c120f684b883d1082160c43e887a9083425c410884110fb1b3437144c983661322420d097019a032c064837d0b7e2102439c6cf0dc521068c5835b103920f64109097019a032c064808d108216e443986cd06fa21ec82a918b06b640840b2883c90f721ec471859f11d121ee2ca85a511e521e61d292c690eb1ffc2ca880490e7425c3714841a12e2104371484d89aa171a420c0cd0192024404686ab0d9a16fc2bd4821a8a2425c048808d110a210443e887310f615fc43a887911064a542c981270af6160c3598821062a04bc42648838116023428885c903ba14ac09381af1042063ca2548739ea620842c68f53104221f443c859510ea144c2c788730dc6024404786a90cbe48dc4414f5382ca21f49a5887890833d4c2c28589104205944208091011600c400e808f011a21d42c3887301323af41358883041221fc1fa9456a8b30f24306545787923b0a19cc2f50671515622e9220a8a70b9434c5451a45a1b6c35e8878a89f425c06580c905ca0e4c331837ca89b3d5c7a081911d393abe4578ed5065e3abaa21c08b011e0b84150513385de0c1a84bd0970fbd43767e9831b21a9425e19193250fb1416e2c2901a9ea715f443d4eaf811602347578ed4867309ac19c4ecf8bd6183a457c08f115e3b3c0c881931ea53b3e457808b011e3a640c78ecea0931174327501b8fa61f6409787f29faf09ac22e91331fae0c6c86e4faf8bd609ac22e86549e63022c016801d011a425c0d74ebb8116023c1504eaf9d760c6c7988faf032a3aba79ec16520913aee045808d20323cec0ca8eba915f022c047808d1d7a406c0ca8f3c910f22bc443835310d922be1a7835b115d4086474835b10f53d6601e84ab20b53b56045808d1d833b04a218f5903263b52760cec12041512e045808d203e3afc0ca8f40a89316642b3534f807a01cc9a787c4a88f0d3c1c25445805a03240ad4ec9832a063c7644f438a2614aa760cf43032a3b02a21c18f03223a7aa20c1931dbd50fe9b492bd02a150f602a80aaa87709ac199421b8432086c35a54398d6a086c1a45437810e0a9439754358b7e030c2845433820a1422a18c11125bd50be04484ad0f6d50b615781c50f1d50ae07180ed1b3950a607b829b0155509e0e8833f0305509608094238396036aa10c101283f073406d541da32a10dc8d5541b8982108aa0cc2b10532505e1068284a82b3c1c0218f84a827013403f54118c7e18ec653540f8c6a18e43188c9e9197144c2b348bf8bd61842458c8bf11620f1c46548bf87920f0c45f540d88fe11f4750540b85920e0aa04cf0d0819501608180f51d4d500e01e847f01394ff62b08460a6830a449a053fb80ae051a9a0c09b26824d229fbc62904914fd6968872101394fce0dd811102d94fc655584daa45f4d3c04d506981be00f483485db0a0a063491753eb811e0ae406d53e38216044474953e18e021c4296fc06125bd4f6e085819326c706ec0b6936302a54f5614893d1840e4d229e3c05b00714f160e793b98236056a1fbc4b907ed)) (q (ReplayFast.packedGroup 6 0xc6c3e344cd899a403a405cf9b11da01b44058e4b9c964782405c06d11da3e6c7c88f8b084e034c060880b292f14148f3c53b2931202e03688ed1f36463c7c88f8b004e006c8f3880b102a152ca4b480b8c7218fc4059021100d479e4768f9b00da479a7cdc8d111da10b42198f9b1f4b150c3fa4f9b80d23ffa476cf9111da109c015801b1cd714e41f748ed9f2239ac7cd88ed1f4a10cc24c8fa69f4b019c24c8dc89f3723b40338431085e373a476c06d00ce3e944768f971f363712476cf91084e23b2a66c26b244952ee1ab92a49f4b3e442ee8fa491db14f44764fa5884e034c06088fe9f23109c015802700363e942c385890b0a0fbc0a18f90a1871af436d4fa59f4a109c06980c10a0a12648618f9180da019c6e58f99085a3e42861c427299a3e96468806d1f4a52eca5e90252402430ca68c5c5100152f606780c1035207eaa5dc027003616242c28142a96f03a415387b725be1c3c002900e9f4b01b4a5b8f9908623e92a5bc0671b9547ce21891aaa04b01b403394d9297523de216843323e923aea5e94d929a1234621388f711a223ac81294d5086210b4a5b91f30ba647b2a6dc207256553662198431242d5356475902500da529c46888eb0ba6535297fc2ab25fd535ea65910ca9ab01b490354d180da529aa64c1c1272940964759025297b01b403394bba4e63a32a5bc02b003614fca52c58707dd409646888eb0ba6529247ace771cda10ac74648ef86e6396a475c8d111ee109c03680670056006c47788f50bae39e4747842b11d639ba735c53d293123d647788f700ce23d47358e8f0ba22342735c42700ce00ac00d842f085623ac73548f591de23dc213806d00ce00ac00d8e7511ea10d44758e6691eb23bc033806d1cf523be46888f711de10e447a854b102a1fd435e86d691eb10b421c8437077a01b447a85d7241523d60368027003623d481248ef91ee23442e888ee9c9710ec8f348eb8a7a23aa477c06d004e006c47791e5233e14f447ac313028d23be213843311de14f48fb48efa3ee23b6015801b11d752641f748d1a97a234246cce570856392a468c8eb11a223bc218843311b223d447648ef91a252544778067296e23b431c8e8ca96f109c06980cf018201b403394a50b7e3a34334850b24e5236620288d891d701b403388eb296e52ec73b94b9a3c610e490454b7a97a01b40338e7711d6109c06980c100da478c21b948f240123ae468949511de23dc03694d1299223ac262949500da019ca5b94b8a9932344a4a842729aa1544213949511de01b490494c90c7223b2a6ac8d111ee525447794d100da23ae29e83e711d618fc90454d38d3e0c1aa68c42701a60304282802b00360fbc29e806d00ce52e673b94a7a40210ec90448f780da019ca538dc511ee3e5c7cdc43b1f3923dea5388d100da3e6c21380d3019e03047ce8f990bae5254477850b0c7223dc47654a7884e034c06094a7086210b42198fab1f4e3e4c7d685d711fd529e0338dcd084e529ca4a85591b95529e0338dcb0bae529c6e448d1884e034c06080670b864bdc4689495297237246e585050b161542a5cc5c3292a2344213806d00ce52e42ac8e76a99f10ac73554b991a2109ca5c94cd81a60304282858b2933009c00d9498a9734bdc0338e8500ce4bdc2139495297239ac2158e88a59f021496754cb855e4e5247ac42701a6030490b921b11ea142aa64c0d3019e03040369207240223dc28548d191a24bdc21380d3018201b4a6494cd0872532c8f188ff2401532ea4a94caa99b109c03694952412532e29d855aa993109ca4a842d086653242ac91f4a99310cc46892f7084e525406980c1297223fc90b48d1a5ee109c06980c111a210b42198fa71f2623fe24c850491eb034c06788f691a34bdc213949501a6033c060806d1f2e3e6c7ce850b0a0a10e47cc8f8b11ea234447bc6690b7d23d621386330c7223dc1f3855a91a323fc31f88f507ce47e446854c7819e030410054c5807a4b4aa61d19d086646caa5fd4bf087210b48d054bfa31e10cc8cb5025a33610b48c9415d832a0572762cec5204a064c76c4ec5832a063c76252f7a97e10ec97b8427292a01b42ac9208a9831ae437654bf80da4bdc0338e77297b109ca4a8558a977109ca4a8550a5ef525497b54b98a7a156a97bc067085e10c497b8e8ca96f109c2a854b5874a1182a18c1bb286136766ce8db91b2e06446db4d9da96a36740c98deca96b06540c78d9a82bb02740ae8132a96701b40338e4d085e395aa53c06d00ce373c2178dc49e37005c0038f1aa93f01b403480671bd610bc6f05495a94e527c213949510021f842a985c903c616343e754a185de3c22a4fd4a72922131403680670fce153422987f50fde0ef493d549586521b8c367949f1016525403594a121ed52c60208073079e1c2c38854af8bd21832a56c2e1073552ae03694ab086210dc7c554ab80da019c6e284291b8552a6218842f1d1d529ea4894a7295201b40338e8b0862481aa54d49f0dc1529ea4884c50fce01b403384569e670e7c7995375a6ea0b3aa4fc0d3019e527aa52c0671d15528e36086eca943186c8da549f8d9a16fa0abc2450e7e055aa4ec0d301821604282549b86520802a4cc58f0285525e1938146a92b01b48cf549386ae4a3aa48c5c71001523e2c58504a91b521c1f9548b8b1e) (q (ReplayFast.packedGroup 6 0xff4a598e5087fb019c165815d11b212641fe423b8086020c08581b5291e038438f871b25c21c143db823b02a10ff621380d30182141403380690596376c0ae87f51ca6150c2eb8e548723034c060849b11a21412165c15d084e034c060806d086210cc16580df01ce52fca6191af1e0e42ac24d85e30a090b2e405803f201e05742198431101600fc21380d301a20304036806b00d20174014870f0e221e5c38e94bf298643e47f891af0596178c085850508f6123424d91a91e0e12ac1d28463013e5264325828f050e44ba165c70f25aa1c44405803f02ba109c035806900ba1f241fe8391214e3fb487a900524c206d408591a509560e9416543fd901601a43e4870f25aa1c440ae8431007e01ac02e90a51fd643cc93081b50216054c1fe840105970b2c3804391901601a421387110e3a0574218803f01a603042ee850508f6126c3fd83910b2652423fdcfbf291e3aca1c8c80b0f921c3c96a815d02160e4485487eb838613362a181528723202c085870f25aa1c4401f815d00d601745539261036a0ff42a184010e0243dc165c23b0f6d057603687eb059652fc1c887eb00da0b2c0ae842701a603048d0843b2336178c47f43918fd601b4a6182cb82ba1fac03682cb099a45bc2668ff902ba202c3f587fb00da109c06980c11d6a0e423fdc7fb084e01b4a538f1f200a03a406980cf018201b4035805d22123bac8fd82a724aa0e3438787110e3a41a47f99206a00b00ac00d848d247615fc1f74ff3838650ba3fdc06d00d24012266c42710161fac0ae8fcd0999168e0e18150899b0b2c06880cf018201b4035805d099a042c3e49007071a531c0fc85d9031a3fcc21d910722da480c15380e924aa070c38792d5279e1edc0a985a306e605bc3fd817920d53fce036806b00ba4434902917324160a9c075925503863fca803c4cd00da01ac803910d240a45cc8e482a701d65322803c06d00d610ec883916d23860a9c07494c8899b01b403484cc9ff305743f5806d084e52e47258fcd81a6033c06085e31f83479c0fd4eeb81d201b40358069200a44248e282a72991392e725843708724812165c06d084e034c0608eeb05960e46a5385e10a090b2e1c882ca9dd70e4406780c10b1e4c5a75ad4a7093652e2165c5df298d0576036815d21420b2c12a9094906b177428242cb901601b4034815d1f82042c03590830fd6033c0139255054e1c3c99192d50e8e42b441a818d05963b6476294270306422c19693d48597202c3f5815d00da20d40c680691f82042c035908324aa1c3c96a87470e2e1ddc15380e90182006c053828f070a0b2a41ac06d00d23f04085806b2106495438892b90e3a03a401f84270266149441a90c11d6a42e421c90c49d6b01b4015801b07de11ec24d809d1db120d6036843b21891336801843b201105760ae88eb0fd610ec75a880b01ce00fc41a84cc91d7170c97b44cd80da01a4804415d9d6a05743f5880b00d201b480181b50216039c01f842711d6403c26687110b864ae40998ee98a4a154a75ac15d0fd6202c07380c100da01a400d818d032a063c75a90031e3a41ac0da80a7051e4cfc01380cf03060cb4034806d200601ac883916d1dd249549ca870f23864c8ca1393d1227d3ad6405818d0fd610ec75a819500da3c8c060801b0152033c013858103093ba60368027054e0abc155915d284e448a75ac18f00da41ba41ac1b5099920be97b88348a3306d407384cc82bb05740da806900da06e480387eb1016174c034806d01ce00fc21380d30182141423d900908723fe4807849b0e223ad438e948e82bb1fac40580e7007e109c06980cf018201b401385190a0a11ec0ae882f0b1e160424c81851d8a3ba421c8eeb0e3e523c7914eeb81ce00fc9a14ee981a2033c03680691e2a3fe4830948f02163bac38f91b725c21d1a417c0d30182109c24e850482bb034c06084270a0a1fac036880b00d60574774849b21fe10e4886415d80d201b40358fcd0216034c060850508f6039c01f8195291e057438f87210a4a4b843ab8aa7221207a42a894950b2a52742c7882e8a331fac40580e7007e14649a187548a33170c3f580e703d2033c0c6802700da202c28c8ec50afa061228cc18d0182006c28c52f78b8a4bdaa47c195291d526604382070e01523e070809ca3cf163c2824f918086064c0994e3d8e6e1d22468c02b00361614a5247eb91a216142c387ea8fdf06542af47eb8fde109c03680670056006c3f583ef0786399a476c04301c20572468c06700da3934033806d084e033c0608e770ab252544688e7529a2526c70548d180da019c73b855301a60304a47480b884e034c060806d00ce23447c888ed10165264a6e85051c7a479c6e24e3d884e034c060850b00d601a403384af29c2370c70f8ddf1ce252f40e185431c12538c34b8e3ca9c7186c15380ed2146104c00880172901538621380d301821414033842b23ce373aa6ec8ed101601b403394df29ba399aa6fd4ab1ce210a474454dd9cea10d473d54d591b23932a4cc80b11da52647c85497854e525aa4cc027003617742c2858902865262a67c06900ce377c2148de4a95710bca67549980ce52ac6e45497855638b27cdcddf085637aa405cf9129321774a4c8427101610e47cd8f9100da3e7406980c1292d52664058439086e3e6c0369204a3c3) (ReplayFast.packedGroup 6 0x11caa83cb37218e2d02549ca93092e541a856d0ad0df5542e17785170d4d54265c583571a09541e16e82a0aa0b078c4fe55038b4a15926acc1e31ab1540636185a50de153fe06b837a9a4f167c69354fd8c7618f46574a938b1e2a4aa7dc6c70d4d53e601992a289e713cc06d54df8056537aa7bc6bd1a7d53d6a498b92a9e71b141ab86eea9e31afc36b54ed806a008c0a354df81a611e2549c5811526537aa75c12f2671537e25e82bb29bd2cfe1dc8b3ea9bf0a3401b8478a9a30bb4a7554bd8c6a44c268dc34d0ddd2a4ea6885811a362a4aa59c3df204152960e7811b0309520e081850a9f37097c22d86529ab316542e44d1b897a3c6c23c85f7167f0eac30b4a939f3653442c0825f08b6520c3298a93167e52f4a768d5929be346a6acc63b06ea52ca68dcf431ab12cfe5a18b41294a2cd2549cb3f1a3635845498f42a9df12f434254ed9b2a358c28985650b4a351aa5ecd1f297a3472a6cc63b0db9520ea4184bd0dee11e41db83b929b153ae0b08344a9d304bc54654e78bd218bc3064f9b897a3e6aa72c513017b17a417780bca2af078c2e54f9b8b023e6ca689426a2a7154c3744a93952604bc68d5091a2a642442e29156a9bb04bc4954f9b897a11e41db83b929b93bae7cd8eeaa9c7144c7924d358b4a34d2a59cd650a2652caa70c12f1229537e0978a84a9bb1b34a6cc6b506761beaa68c2dd2991533ea678c26a83b507472954cfa18e3092a64c48f0d3130c66188a51298f04bc94a54b3a9662a5aa61c12f23f152fe27a8698a97b529468754b9825e44caa59c12f0a5552ae09783090ca9529e0e380daa94b18ec1ba549f825e0c1aa4ec12f123d526e097830aa93326442028998a92304bc297548f83c6135c2e7548d83c6065aa44c51100b9520e37d86d11e3551f636686faa8df04540a4544183c6315aa1bc1c703fd50d616e8698a85b2c248638b0aa85714ac3528306a84f0aec34254258a223c22a08c1e30b9d503e075947c8e9b0aa43a6530b845a4c2a058c1bd01614ba608992e8a7f318c489847ef81c21fba9fbc0eb29054f56031942ca7a312d4a1a45af83a616ba0acc2af02b10ffe26083fea70f1ac41a24fa5898a3e927c8c10d1f214d9621994aa91ef23dca5c5363837e51ba9a8c631282140de0729036a6470acca12531782224d8a7e1c0431f85101e072840684e70ab4139528381de4a0a940c0ed250149d60329274a4df00f493748ff894a23fa340c1d30d014bde0e988d8a4e7010ca47526181d250aa92ac62f268d491615f93f6a39f07649c3414d81ea05328dcc06124c11f1606f87c4a36f0bdc1a14ce583a633923bdc659239d0ade15b877aa2df0aec143516d898644fe15d80daa21317bc32a50ff897e41c2856c6ad068541a61e48488a0c31b0c376502b8d9e4a7a812c6b10c59401e07486fea00b4af40394fff85ee0d127fec0f901593c6e25e82bb0cb61a0a37fcf1b0dfd3fe626193f89fe70f2445f4fcd87924e8a3e4c7c9288240aa7e0ca0d138e0f244ec4fbf820a04042f24d7f8c7a18dc3208d7e9f4b10c47254f9b9d9649ca78fc349053249da775cecb1d193b6e57b8c71025e296a765d4d9294d3ad6317863d0c7632a2759cca1281e326a3e7c03d0f9d39ae227947a9bcf03cc76d4dd38c0600e247fc3a108fa1182417c34906f9202e10991b88f9f037c9a84681897615e42de467f83aa0dea2a2c20b04910ff633f80d90d010e467b882571b7d0b2e15480f10d1a49120aec085022206ec963405d85de1a9a00dc06902ba017400d82cb0866405a165c06900ce379a00dc06900ce01740ae842700360b2c6e98fcd0f9d0b2e213843300d20ff47e68fc48037151402e815d003610b42188433059601a41c884991ffd0e4603490128597109c219843100d2034c06085052025006e2a2805d02ba109c06980c10056006c1c885051cd60b2a1c8c80b00ba01a403383911b3206542a2815d0b1e20bc6f284991f350e46033805d00d205743e7806700d2109c1c88f9a8a8b1774034806700ba15143e7d49f1bc915160ae805d07fb01a4218843320250b2e03494cf085a10c47fe405d82ba23fc216843108660b2c8f8805d084e3f340ae805d084e151440588ff02ba10cc216803f0596017408584270b86175c85e80e70f9e0ff26edc1a1015123fe02e815d084e23fc2a2c5450ab123fe165805d02ba019ca6f87f50bae150c737842b1d1d23ae2898528900f0e2c34c42cb80ba109c16585c30ab20b2c2e1815d0a8b3e94a4a42cb80ba0b2c0ae84270056006c40085450dbe152ca4694888a8b109c02e88150aae23ac0ae87f507ce1514403863f0dad23ae0ae84270056006c1f887f52912150c2a294870da21bb440d47ef80861fba46cc57903091fee9a49361286d0ff60da810b07fa4b843aa81e9032a3c623e7c0e707224d941fec7eb23ed08ee29186b480bb0574812815d047601747d285d307f91f260ca818f1d950ff60ae8433243508ee0ae8fa50476525440a423b82ba017421986dc80bb057402e84010fe90176033880b07fa38440358e2702ba109c06980c100ba1f24746842b1cda40141c88e7f1b5e0e9411d819508f61f3c2c485048f93019c708815d084e3a1421488eb1cda234440043fd82ba40940ae842707fa019c2ed8fa51d150ff606980cf01823f02165c0670596))))) (q (q (q (ReplayFast.packedGroup 6 0x49461a1877b0d6949061b486faa3bf2ea49198b7ca2130eac239506988ba19527dcc2fd0bfa1ad27cdd22108ba272a792c24d0dc5361e2f7939b25492cce2cf90608acf1a741a686510ace097c5994d838b3e53026b1c1f3072d349e17683049a2716948304d0d82c248ca517ca2f0c2d33de3168cd7898249a253cc0d503b24a1a32ac5990ad23c940b086a10d3a1954378825f14f1332e28b95029977167c2e34cad875611da551c6c1154530c69848bc6984b309431d8641193930966c1863f19592e3e0cf8184970f16643784a73896229ca561c3e70c2d06760ce8ac30b162ae25c1c5991a4d2dfe5d78c3f06ae35a25a2c59929252ce630186b4966b16942cc8d3896170d241a282b9050d2c26356834495ff1aec35e8d44958715fc0ce4ab789a212121b7d4d30db506761b7819d19ae2c2a545c357070506760ce8ab715862bfc2c7836f08b64ad45458a6e95870dbc5618b0896071ab43164aeb86f60d0a54dd22119ed2a5e17f8342950b058453cc34d068d12269108b0286df067455b8a79033a537c048848928fa19b41b7837108ea2a5c06d4489833a29e4334848915fe2a6c5428aeb1b1a2f1ca728d6295d729e424486690db61aec35e8d40950b3614a61858f15092a6e59a8aeb1681149e28985111a5d1226244819d156d122653c866908b62bfc2c784890a4d2a5e17394c889134ad4244812f0c9e44cc2f78bbc95272e1ca508ce694ff1a9c1778b7c94f3067459c819d15362a4c22d8a97168a29fca718a78952f2a5c5a2c58f15712cb61e483c718c92a6e54d819d1572123c66f869914d212f434484790d9e0ee437182510c592a6e54d858715fd2a6e0ce8ab715352c960b0825f06912c862d28d329537067422d8a9b241e4ad45904ab3a6122eba54dc45b15362acc9848bca95674ad4a7b86da95372a545a24a93833a2adc5498ab3033a526c22d8b2516862a6c2c394e316592ce625e8fb8952706745498ab8966705841a34ab3956604bc22d83090c9d2c866b694e31ab52c5607a80a695ff067455c4ab395662b0e22d92b4957312f423a4ab3833a116c5598ab7967e12f423c4ab396422ce428985650b4a2c52551c59f0dd906762c0819c951b095434c4a8ba8a244cc5c74a7d85ca0e4a538c7bd0f1d29a615a869894a34d7c34c4a3d8d8a0d5c99a4a2f8d6249da403c2e701b515c617393b2890f078c4a8419d890e34ec0ce857119ae116c95a866908b6241c68645719a76067422d8a2f1615067624385830cd206742b88a69151a2a141e491de8ae3116c2c18669256a12264838a82833b121c2b88807156615c424388071862116ca6192b5025e28f45288099033a12241e18a7122662d72538c1e322662efc5b78bb314db1b34533c54f0dc129468998aa2947b44cc5bf480788b62a6c293c45b0cd24ad44838b32890f160c2938487100e34ec537480788b64ad453844878ae2149c4038ab9197e026422d829714fa121a403cd3b0a4e2bfc2b888069477014c057480788b628f451d890714a2299c95a845b1a2232ec68680990d9e15cc24386e3068e13144034a6788b64ad461294f3171d294622d92b5156d28f69078a3ba56a344a517d2b51611149e2c18ac30a4e29a45178d3b150928be1e48a2ba57e1842293cd3b0b062b0c51592291456116c51785271fe62a24483902b1505149e5338a6d285628ec2f5852705de4f0a517ca2f1fe62a2c52894f3147928be22d92b514cd28ae69d8a2b145d2b6e356929e945728ac7f98a2c958734ec2b88adb1b0e2ace097845b15662e0c04c906919952afe1db946695672acc56183c90a5a144455f4d8788b634ec54d4adb95b62bfc097857324a20d2256dcadb1a772cfc58b4adb95fe116c2b98347069a4ad459c8adb0d8a1bba68ac6b90ddd29f61618a7c95ff15c425e8473006e45ba14ac09905292a6e54d8b3515fe0f2404c848895c3014c05445718b02160c2b88ae09a1f008c0544ae185ba0a8434c822901f202a254ad22d15c115c62c0857104fa12f4239802b006a0ee454a8f52962f12f42394a95812223cc30b83b9046a00e2539cb3f08e515c62b88b1714e62a5466bd30917252a5612f845b218d15c658b857114e60b8412f85810b06116c8638a9514d204bc5c1d13317052c5e53985831f362c5a665d2951a7530c61b486fb0ae62cee356924094e715c412f858108b629ca595c4b108e529ce170942d14e6431c57f8a958792121453ec4c50d3129ce3298b348ae3097c2c0858308b629cc2b8866914fa2cac8638a951a3a4fe468a4a95a18e2cec54a94b9178d2cee33490c723f24fe4a744b2b8cd229f45958b17962e343a595cb2b22123432595d109150652e45de4a7daa0e29f48638aeba7f22cea2b8c6cd28fa0cec2b8945e94fb2cd48848b3294e7097c22d8a73299e29f48638d1f19ea15f4683859f29e929f63298d0e94e72bac2c0858308b615f412f8a73218e2cac0978a7d252a30ca595ca752a2a29a253ed0c7025e29f41e4852e94fb332c66b951119d529ce5398c4b1a76361c6b59511150929ce618825f295629f45398a8b0b3e524c51e4b179a76531c5424aeb84be160c22d857d15d62cb45178aed1686544458b4aeba18e2cac57555178c7e0dd2a8ac5112a270f242944b2ba18e28b45958b15167254460f1950f8b3e1722a86c3b10972) (ReplayFast.packedGroup 6 0x1bca4f8d337251e2e824c9cad717311bce2b484890b06163c379899313e2284462a89c09327312c6278c1920d230e2379c58f0912160c4c98c1f0de633d462a8b1d16864c245e44b1d88ba48846108b1c95db1b0c99b934b1762158a379c6f3182e41a45768c33266e4d2c1a681611a4e0d1260bc5991836305c2f586c30a2e1bc4a5086a717630d34a684a93a6122ec24c9c58f0912264c60f8c41152631562cc9069292625ca549c59913761b0c28b946715261bc2620c9cb143e51544f64c1f932612242c189fb1a0a524c4b549939326163c4c68cbf0b1a263a4c9c58313252a169a58a85266d1bce60f8c351882515462a45678b3217ac37985670dd91b9619386e49ac318f43094b99a0c22e62698c5990b3e34b2695c6c30d8a2e72686c5eb0d4d34162cc859f13bd3406a1c8b0a99f333e42e44cff8bd6194267ec4c328f912262c7848889e712ec2dc44e389c613ca4dec06d2749148e01b8522891315a42448a0b091226f466a856919ea33fc2c6858319f933fe22e922113c5122666a848912ae4c244b9448999aa122467a83c5117d2bbe2c1894e8913122466a89bd15de16342c18c6c95df2bbc67a84d1078a2c1267cc593220251f2577caef08ba48844d34b0588ba12124deccd5091226f2577cb6526122bba4dec5690b0626f44f889c125fa26b24decb0513ea3fcc4de4b058a26544c67a448999f2122466a915b0a9a160c5829309171533e624485690b0627d44de8ff313e1122666a856919f2456c2a689d713721174244922126122e2267cccf519f223ac1e48a0a99f333d428988eb246e0f242ca89e299eb2524675d30912c93356193887c99872c2c1a480331985334e34c825708a533460b393de998700dc291821a997f0f244754cbb8dc630ec3704cb780a2051a61dc61708922a322b4c5830ad128be35586e28bfb0bdc93b45698b1e08bc2b48957045e15a42c685fd1295215606b85048bfb253c517885710aa23ac1de8617046217f2517c45d145d309e08f8726976f0c9443e4bab81ae14225c9c59513d12de617b8325062a069493b4b45897611d254dc4b108e92a4e0b0834d1ffd27de16486928ad3160c1818a9b13ee4a84549858d06062a6c4fb8bb70ad234340b08b4519ea34025a2c161168a4d2ca248d48968b35945bc8d611a56135465d4569952616341818a9b13ee2edc686858f02c22d145d5845d0ad22e4a5d5cd0519e2167c94f94a30d9e33fa5a2c1612a222eac5a28d3097572ccc4fd4b7983460ca48fe4b45a53e1ab43678d871a512a4e2c68303153627dc5db92a10b1e2a4c6758cbf19a6547ca244a938b1e3434046816102ee2a4c8108adb0d9e016c1ea94871f7200e256dc6cf20422de43714a93968a2a4c66a8adb19a12a4e2898bab15252d166618bab196d27de2c18a9b168a163c5db8c271876264c4de89f71276135416485c70706333e2c9834d28f930ee2c78c3b138a279c50d8cbd8b2a2132613cc27168a16345db951d02c230ec334945105de273c4ef942513e530f62a9915a987754740b0858f269626ec616c45d24661a843274c2793ea2edca8e81612696279a5a2c583168930869848ba6975719542cc944908ba528c65e4b45953616342c78b450d9e521c81086e300b62de41ea94c91f72530a5bcc05b0bee0fbc1d4824d0c592d162c78b45176e1634a8e816116f22e4c6af8d05176234c42f786c929112e4e9a58ccf2a2233e25bccb7917262eac17794f3187650946164bab97562a8c5cc4c158d5a1b8a5c9ccff184254249524b798caa51242cc845d182a524c5bc4b45976e1634a8e8161168a35949a58d48968b2d14a248c3d175a28f46954b459a02309c5a28b92aa531174483530586924c141a253b385921a425dbc58f0b1a160ca8e8161176e4c246abcb8d23be144c5d44bb7a6122eda686cadb24ed0b1e16382c50e5934262d28cc699b7336ca888d569637031c2df4ad78d8a1bb256ac36927652a6e2c18a9a95a312ec2394a9b95362b4456b8b2695a3163454d8ad1161a163c5808b2f0a262d0458d923695a3163c54d8c3115a248b456a4a2fa17e058451783bd11d5122622e84889863430c5894a9b8b1e48a45598a9b1862144c18282ed05de49dc6868b84953716346848d1d1982117454d55278db61af45cc55258c5a093c22a4cd19b0e3342a91c20d2785548637e8783079d547e0b0951d9a4e49da67ad34b19e9546e9848b8c95f32c0457c8b0d25fa2c9a56bd22d15ad2b469168ad095a748b45695519a6122e52a88c5132465512628994488bfb17f42fd94c28fcf006c3f34fb98066148c7dc550785fa0d0a57fc6b915fd2b762fd861694f31b3492084c30b72032453c4ad595ba2b5ca2a8ad4a9ef53dc36d55038bde1942a7bc6bf0d7a2b5258dc59516352ca631682470d092c465888b290b2a2c72588c59f0b322c42a7ac45d199553a60b09276a9cb0e5412a8396a9c7142422954df868a0d1c04782fca9a702340478346a99f130c92954c9817e03241008f30a9870bf401c817716150bf617e82ff00714ece1a3808f27652cee59d9240a9570da41ca54a1a69615ac60b845d1865519e9a5856b28bf279c22e89baa8a325a49a5896aa85b2ebc5d28b85178e165491b53c385620a1a53cc1d314f14ece1b4928705760d1a9cdc6bd0d7e2e6a9afc4c30b71)) (q (ReplayFast.packedGroup 6 0x16649474a95818a031c34248f7845e163c54a48f591ee23d26e9d21b240e10cc7454d91a362150c8ce4d8d869e0e0a6b2c25b1dd5358635586ad02492a561158a949aaf03cc0554d2d8bf60f6c30b4cc581c61d325c5c0df1eb12be605f8cc2952b16345c58d0b15f2408454a85891a592a561728af920422e2c6858589152931669658710952b160c54a4ab5819216fa54aca9518b22bfc55a46278c4e1ad2560c35312bd2a5656092291529316662c86db15692be65c5858324f208c41f78037060242bc35b8c59241e341457c4c598db62b025c5c58d0b1212242fc82310c2e3d4c32f8b8b0e2650a434c4b8b8b1212242fc8f530cca185c118866104421624244865f18b20fbc1d4802b24f2160c2ad8c030b6e355c6618699020606bc9d38b8b17e227b450389fb0b2a33125c5c55b177e3314a608b8a9aaf0954196818d05ce4e7c0ba81af039a07247f6919d2362414c2a1931698b349e41728cc303e6539485d81af180701640a34bf7980631625ecc1cb035d2e8e01c817729bd08de11b8bd8965f02340478348956b2e2c5d18bf7165e0d4c55a4d55a9f20a1269ed12d22aa0a447824d078122341a69cc1d906892a7e1ab8353153d34be158828490ab030c42a4d2d985a330a695c05b0c2d349e02290369a4b0bdc18a4d0b8bf23d4c6634d0983a24a8a591cd2f1646351a683c3ab007133ee1d584bd08e12b065608d2297f3042c0a94409895a1022560ccb519de4bf46b44ab5956a16645d186f10d3e1b04a1d8d8c95770ae41464ab5956a2b0467d8aba965f2cbc9928bf8876f0edc2384d05860a4c941778b52966b2cd4697859f1aa92fde593932517ed33ee97e8ab096831acc3588b4095a7030c5694cf385821a22678d0d11d1a45fc80b87c7223531066208acc99b7150ca184c0398060d3c5e54cd986a60e12663c5f90cbe083461b436386360d8a662d0cf23b20e048be4cc398421a625ecc225185e330a5d4cba917b1330e09b831499730d4c5a34c55807e01ca625c2f12875047e08f86b4988336541358c02987f482ca549218987310bc21d8e4c986f197c619c667050930c609b8038985f0be417d80388e2701543894c2d818a031c3444c21896e141260fc4b50a09306e6f585431cf530667f2854322e5305e03194b698230afc1244bd997b20d6c5b14b4b86a60d5c5a54bf198b2314c94d8c1297df253c2d2894c979f46248aa8381214d2f261a78988977f34144f785a513c12ee64fd8bb18b2a27b25d6c6d30d692d5e5e7835b16ad2ea61ab835316a52e8e5f88bf717de4bf45f54ba186a60cca5cdc11702321ad2576c6b915d92e6617882ef16992e2e60e8c3f18524bf46084b7d86ca3fa25bdc4bf08ad2de62c4848896870314061837a96830eec17e4567897a159a59bd41304b92c963198d90964711746664b1d864647f2588c2b306f52c3636d86b90d7a352a583c6db0dba1af435f863b17452a4e1e48a9295fb0f1c6b04aed8d861b145d24ae9864a0e5256cc6cf14cd2b5e1e3863d20a92b4e06385c095670dc40ba834495270f1c63444f78c5e3b3a272c4f709ca036a53fd20f142115ae3008dd2891316342444569843e08b401c4489891215ac2b48a79a45a430c5ce44898ad615a42448a79166e4c245df4a798ad212246b68a791ab634f417b94e9269529e617b817924ed1fee9a284d88de71e5c38d45fd854a1fea2b5c56b0bfa1bcc53c8a7f21864c245cd4a7f8ad617f43798c3114f312246ba8d39165e2ee428885eb15f517f62fe92290ad653dc2fec5fd0ad6160c2448a791566144c984858f285929e65a08ff30b1e2c022fec56b091217f49148ad28bfb5464586456b8bfa12242b5858f0caa35d47f98cd88cab4e6c36d456b8b0617f417b8d0719e633ec28b858f0ad632e22fec5830912163c32a86a50bfa05849169527269625a2352c9f9197e272232ac5830912276c3528161245a1952352c2f722ce330a32acb8b26962e22244c655091215a44fe46558caa122450046558b06122432a8a790b1e2a4c57686a514fe331c7f9858d19e529fe2f586c30a2e169491b8a7f15f91a962f58b1f1a4a2ea436182ef0b1a1a943534a9396f21952352c51119f515ae22e856a8cab12242c18a930b1e17ac32a8ae915da1a9456b930916fa53d45cd46a5963e2b643528b128ad715ac59290c695db2eec9848b3095d3311c61b8c2f15d22d6c361950a95af2c7c9848ba8952719542c184890b1e16344ca89ef05ee53a46ab8a9319b654446849492952733cc68586a58b4a524a32ac583091219540b0858f19aa2a4c98483050d4a477a549cb1f185a2bf2542c54d22b527c6a3e8cfd0b711bcea8d8b068cab163436685830bd6122466182ed05ee0c1458f8ad916262c1c289938e8acf02449c144898ad2159c2c18489142234ac5c186ec8acf1bcc56b8a930b0616342b3865513ce16644f8834d26962a140b0808f250e0ac41cb899383ba172232ad3091759159e2f585670b1e264c834865515da4c245bd4993932633c47f98cc493271b0c2cf8b1c8acf159c4c98d2d2056495469449938b3e264a549cad70912160c2c78a93143e3e6c6104afb85de4e3a56bc6f309122d0c56b85831622163c4ab8afb294640ac5914afb8bd641a432a8aed15f52d0e2448ad712b92c7619482e507260d343784ad796f2) (q (ReplayFast.packedGroup 6 0x381a381c6d1049a18b435880cb0192023c046834906e50f7606680bf006200742be857f0b0214241fa845283cb02440468e731bf607941ee88f911b623c448287030df254e4473857f0b0223bc46a5593819a03242e0555f865e396a478c08d1bf6023c71980250062007472d94df065e226a477c8cd2b2a565a3aec57d11ce11742c388cc8e07023c0488e7311f2033406588f11ed2161caaf88cd2b2a231c1e28e6687bb1b3c37186cf20560c9c1268619011a37ec0478e330196032400e802f1c4218b410392ff0d621d749808239051e0d2413988ee83cb032c017880f07ba564cacc88090c660ca41248e21011e38cc10382ab019200b40ad8de1011a37ec0458da9012239cc05f87e902b21f94aaf8e5b040220148e78e0b1cf207940c884ad0e055666404862f10250f760458da9012239cc47c86330c5e231c484955f11e2198c48283dd1cce114c24084f111990f761de959507ba23542c088eb11cd5656018801d119a0fd422e857f11cd557e018801d09f6161c22b955f08a523c648680cd019223c42df9594ab2f0f2473355959cf2167c46f559390fa1b8c06680cb2b231d8c344558f819a032c8ad87670d11563601b803506012bee28b8afa96731b4459c558b811e0244104558985364caaac3ca0509aa2722ac2c0fb2825560e4a18967025e244aac0d443067155fe3188a14aafb15e4929557b8d460c1232ac65513fd4eb69d69408aaf30b749c855778e3a49caabad3ad00ed55ce24d9062aae307045fc556f81d62a9aab6c03127bd55ae23f940eaad326cc31d89acaacf18bc507556389fe1a625dfc94d123a04bc4e64bb9977e2ee450355618d8a0d6c3775251a1f23fc418d918c9f370c8c53e4b3b839a071c59d49ef86d233f44f7947c99cb0d04672925093df3e6ca5546558caa27f43348a0313de558c5024a018bd601724f7d561064e25444b6865513fa19c450085eb13c22bec28b851113de15fc4e85561aac219544fe86691406558e31d9562aacb0da41c9556190fa281232ad5610bee185c1f394b30caa30f45025561aaca559cab08669140626fc91189e113a21444349822b127a14a42418296aacf19a450189bf1356134c115893d2ace1904502902b13ee2652ab3c22b127a26fc3348a031356134cab38a052056489c4ca5567937e19a450189ab09a6140c36a8559242d55863348a032ac22654368929f2acb19545025563a9e225b2ab0c2c9045624f27acc4c31eb134e60e98d38aabf0fd42a483f0aabb017c03080651bc10b4e074868d05a5556e2e281eaaab3017c07482a50e590c3e1a4830f05fe051a014c037005e00a40109506aaab15f42c48184a8ef0e842319477079d355e0248d569ecb014c9774ebfaaaa3d9475f5557811e0aec81b5555832a3afaaa9d1830c3643aaaa8d2a51449553e1578242aa9b0a9caa5c61b29d12f5e6298bd706b62d7aaa4c0df00e5551e26186faa0470aec146501f8966108a7a8ce8b0df53b5e1e2860c9d873b0c0c9818f1dad3b0e761819520453cee79d8ea29da73b4c74b4f3f83223cfa7a6cea91e9a06447b14f479e8a06447ad4f3b9eba06447a34ed39e7606447a84ebf9da6063c75f4f658326407a7a7cf651d5a06447a7502d832a064c816554586260e6aaa1c03d0135054e0888152aa8304440b7553f84360a12a9ec4bb0af24d02a9dc5611ca954e673c85611ce554de2ae953589764d027d6c1b523bd3cde79b8fad0a863e72a99c55d030954c619286e8aa5f186c37f5143887a450aa96c3a50956103aa95c03d00e52da635f86bd16d144262589108aa4f026449f4789803e1e22a8fc1d725e1547604380851d79546e96587528f1300d41f842d3854a0b4a392c7890e492a3e52e863d151d54664a8894d0b3e2572a88c04b028d542e07d8200aa134bc439380c3003e01faa7cc4b907624f7aa74d0a3081e00460088017802e4acaa68c59f299326440f1891ca987268450381e3125553061d58ad0a96f2df48db939f0725528e074937500e5528625284daa913016c11c5487897611c2a33c1cb01f607eaa28c2e1072d50e602d8d06a86301a4a6f811b007150b62b09032a00f0a9c8035429850209ec24452e3838e023408192e2a84f0e942558065011206ec39893550f424c0438e846126920594050538180be4e023bcc0f1059e136c3d58778a84b00fc086818f01ce05bc62c8072a5b303fc03381d925b1502625583a508194fde08681b302dd4f8622780ff0bae307a84cc65b284d410607c84b1092202a401184709f6341047d8854320893ef684c90950a863ef29d2c4d50b954e6e87a831b23111f5e3ed93090fad4e3e0748072a707039c8dc803f20091fd63fa9494a5fb1e449328152a5b70d3c997529b8cb611ca903c1652695477e07381e7263a01ca8e5c42d23e1206e00d91ca8feb206c2cf87f4a39722e42cf88c8a2fb43bc2a190f6a2e74f84039512d8a860012880c3e12041431e25393f68813164c2044fc381c23f0a85dc06125b53d7e0db8f5e8e07021438150af836a2fe2553c437008201ca3b0c7610e2a403c00393bc800b4fdc2189265154e0054002940889eb13d43308472a0d3016493c8142a0c3012c03f50558c2e0884479503782064cb27f4c1f71d150e1e16483869f7319b48e54f9b87263d6615a94209d170db41b580da9bd7) (ReplayFast.packedGroup 6 0x25c06580c906fe0dcc478886b05b722149848868812f0064ac5809101160204047808d0c8e0b6c1ee87cb110a241445694d3288a226c43f834f1bee38bc6d28e5d1c763774137826b04e2038c25583a503760444a13872d258e1174968809702dd0f7600c83dd0f3e21aca3e859322b6562c06680cb0d061a6426285d70b8e023c046834711211e7e00c958b019a032c4358688898f032c00c958b019a1a221eec01905b6131c43f886b0032562c1ee879f11f921fe047808d1c66557c6fd479f8c361e7a435c5f70d9e3c9431644c7a8fa21f48ad86cd065a191cac580cd0196032405f8091011600b400e802f011a08bc180824d290a1a0c34c84c70bae21ac30a887f0a0a15340a381af20361fb46e38d970902370a43fc02d003a023c046858b0b1e051c80d8dbd1b6e0cbc6e0486b8d6a30ec30b85330aa50b6e16d958b04b20334065887d0dc61b3c34446478116023ca6982a106710b6e127822b109601d4456958b120a221443589010bee191c316889b0da20bd41358ba1121901d643882da803301d400c486b915a21ac1a794d3113521ae12c955280eb01d440c48398196032419c83728f5f1ab48124647811e02341a5938716050fc6045808d035e21fc41c8eaf112501d606680cb00ea0c9c66a86e30d9e564203ac075003a02fc03f80cd07e221f437186e90d9e1d8c2278a5087e301d4016825b06520fc4323858d2a21191e00e80bf00fe0324045808d035e4eeca8543f18652094c03a801d017e01fc213868b019207e41f8901b0a9a4a743b1958e87e3007401681410fa6022c04688af1da63cec30d92ff0c8e07963c0876480eb01d404ac25910f901d603a86cf0ec60ff203ac6e3019a032c1298074803302540f283f10f3e186c00c474d86b61bc200cc9031102032c0178249019a0324048808b0102023c04686870d12192c3ce80190d6212ac417874d069622a444a835719b236946fb8e2f0366038415594da8f3f032c0178249019a0324047808d1c2e37bc34386890f3a1ac44178e1d0e9a0d2c197888910d60d5c44e43f187e2186c40743f1805a0324065802f04920fc40ad8dd487e3032c01782490122388c1d284ab0116367c0468def011e385c3758065019a0324040811103760fc471486f91c3a0ab41978e270f3e16e42ae81730e9e4b443d0872d08ca038c072864b1c323adc712479f8bae17647128e0501ca064405843f1811a37bc0dd80911c460e942558031003a150c2b085ad0f621ebc97c8799081a1184213842b08f60fc470f479d8122023c32f43dd819603343258688812b0f7404a80cd019602440478f68812b02541ee80cb01920074017937f06fa510c47882388f0b06440f442738a7a0fca04ac3dd0c320794032809101160204018801d011e023440c94451166222c7d987851ba236646eb8de91bc6158415684af074a23146f2809508ca1184325847b0902563c6ef844907e102561568561065e1e7c3ce87a126c24b44398936302e202540098272918b019407292fa9117564c06680c9108315f42df47858d9e21cca2288b30c32022c016808f011a1e146d88e011c720cbc15688410f1a4b2c9f9818d03264ddc6e6484181223a041d284ab011a38040458db100ca033406480bf006200742078427085610bc6e98e6f1d0e0fc41f9847b0a1a14f42858dcd0e9a010c10092cf1c251e160e086cf0c320244018801d011e12bc2a187851c6a0ab4445841308220e7c2138e6907e615fc2868840911702440458dab095e019404092f90f1e038c12a8e408f0b1864045808d24ea1e3496587851116366c197811126c51e1693a87910f0a49942a184af0382023c0468df102221584a3688ef06b616b2445c61924ea4be425781c100ca03340658081011a0ab4445878f01c603946f98dff04a21a5c03a48b38c3202440468e5d1bee22cc6ee888b1cc522ce0488e5d011636943678031003a228456c850d0dc20fcc2eb93651cb2128424088b29143033455a488b837604442a192fd24e91d36a6995808e070d5c72442dba9a60b6c19c43dd8c320794047808d0ce20f7433487030e9a23e448289090c7a228444582db068e0ce2445c88b11f12286338890511f21864438888b915a534c44d80650122022c040808f011a2214a22834f1b4a39746fb8ddd1c5e12ac1d2811104e2103c3c68701008a22fa438c08f011a21c23a6c08f011a21f43a68871868e425a3a6d47d10fa456c33486d1011e02341a3830304aa186404688d5118e1d3471d8df3065e1f7a3a6c61911aa231c064802d02b602fc045801d011a37d44388ad9244608040a381af203636d46db8db91b2e37040dd874c90e32314445887111421a341a78dad0bae397a6fac031003a109c2178dad0a1a175c1f993649b5b033406480bf01160234100850b1cbe36b46ff8e0f037a1d360c8874c918f019405f80910102023c0468df11c6a38bc71684ab074a06f4154878f25f2103c213842f1c6e175c92347038e0621f419387d88e07023448288691ffe2084456808d1ffe226c0478885069e38bc135822710950f7638180911c9e02346fa887d11f21be433489090c7a231c1ee953b11cd23c6047808d25911c0e3818369212d23be047808d1be2375c71c927527564d8a46ac0c9011623546d1926101e24c4c6d648d581c603940708e432626)))) (q (q (ReplayFast.packedGroup 6 0x162c0a183bd0b0e009400c86d5011a1fa43fcc5550c8d1fa647588288f9313c43f480190c7e08bc40446478f923d3219cc33906060094016801d0c8e15fc407818d02820dbc2c580190ffe1fb422e88112b161fe21b7c091011602347fd836f204e0654763480f8606009479887d28ff320243308631101d1d7600c89030c6223ea323c025060600740168147011602340d7901b06150dbe048808b011a3fec7a44339804a006419c8303003a00b40a3808b011a06bc80d836e8673006440986410c6a1f942bf958b0ffe20443f4880f296616143fc87ed10ea4eda012c84f10260ce400c863b0c8220243f480c9017e0094277948a868f0064433863b0c8218d443088532966218a19cc339019202fc9e6833903ea216c1a3882120b50d1e00e802d10420ce40fa81410eba562c048808f011a191c7a08f6d1efa21141c783471eee0cbc447888d08ba225a422c08b1d3a02447be808f1eda562c7b8822b05222124422845d1269216e42787e59026216c00c433980320ce43f2885b8c7620223f2c84f10250ce6115884f0032032405f81fb04020ce4a69848906d20d34ac58d150fc90ce606480bf06720802427c0c9017e213c10081fb28860ce43ced443165e1224358879c909f213ca21833929a60e3c2f08698909f032405f93cc9043032405f826327a52066a2d86da8fcb0064485863b11f51d7606480bf0b0615f40fd4647871a21c230fc57f005a00742c181428ac723c419c401980322062198c5950b8d0096048808b07be128200cc019019a00c49ef8019019a00c40129268863310ec21c8f8e80eb0ab485d4025a05605749118075004a1f9406480bf040200740168147011602340d7901b06321f7c178885f103e078c45783311e710c6606480bf0402022c046801d005a051c0d7901b060e216c94a885880eb01d42ae88f10032009406680c9017e0244045802d003a02343b384430a9a41c41008147094206bc2c8407580ea0c6406680cb0122023c04688db29a60d2434286f90d6615ec3ff43198e061f5203ac8f10032033400e802f051e187c3b390710c2e08e2012c019019a00c4012926915b24f7a012c025109e19a42c388cd0cc2241448688df0afa53d44734025909e22140128671121a208444286c51a3601d2012c84f00320324016890511be056c0128589107615f44738319069a534c3ae85628633162441d88850632191c44d864d82ca5002323c3692a0224322b1c091011a226c84b8165209d0c6604694d31136425c79e4025920a22b444286cb12120094018801d011a15f447385170c8e18a418c834f29be226a18cc909115a032c05f8091011e0234436884b05d60b247ec9121207e457c87183190c9a158a436d4d311360bd499288690466343447c4647915a221406580c9069a0dcc47888690c8e280411588f8909f0064066956c904353cc456470385ba3aea131c8f11041006600c87031032032c066832710fa564437140198e0600640aec32710e5006600c870311e2089ca2288851136017c06580bf0122022c047808d0672212c41c88ad069e213c48482eb059240fc890915d1dea457c7ec826704c612ac1d280df007a0572427c6610cd22414471890c8f0300f432495490f021c62381c0190e0620623e5d0590c3640d2381c7031e621f2c06480bf2731211e2198e4a8e071f2c06480bf03f21c0a3e5c0cb0192023c046929f00ea1ab4366882e8e07007401681410f96406c045808d108e15343e987030fd11f2e00e802d02821f2c423d15b01960324045808d0fa6207499987dd06f61f941ab8ec08f9700740168141011602343e985fd08661fa42a687f9252a1fca3cfcf551da2064c80e476d8bba1a62381c4330bf9131e06680c90afe152c2dc4389895621e204bc1e30711020691e869880330064040809704ae08ac381876d098e092c3cf476d8bee562c06680cb0192023c04694d306d220bc35682e516511c0e381822b06711c0e06580c906e608ac263c0cb017e0bac334825510d6221445687031219025e0408097098d0f76ac580cd05b7032c344409784aa020412b80cb005e092443e89011c36186c72640818032032c064808f011a025c1a683dd10da020416d8369105e1ab494f890d254a240216dc86d11e2032c064837b012a0b6a2fecec51e75020600c809710da23c416d80190456025c1ee886d0f960da4427832d019600bc124958b01920244040802d011e02348ad815b11aa1db4423887f0bfa38fc7208e2d1be638646ec84ab0556081c0dd92b28bfb557400c958b0c160244040808f011a0b1414882c90bfa37c471a8dd70c8606ec2558a7090ff02440458081011e02346d08dab1b52366c6d18d9f1b32081c25581bb29011db6045887f0eda36a430d8d9e90ff38fc30d8e188edb557406680cb01220204047808d0bfa186c70b8e231bde375414882a5095606ec341868b255917f6aae8091011e02347398e331bf638846f082ab040e0a440dd811110924d242fe876d08be4b440b9486d845620e2427c09711e21f2c1b4886d2612213a3e5c4c707bb025c00c958b019a032c064808f011a17dc1ee879f045620e43e5882f10d61ab44258b2920422de41de86991076131424c93a311991f2e41c8369115a093443e479f81960324047808d290a1ebc368882e8c8f502c42543dd8032) (q (ReplayFast.packedGroup 6 0x4e0247ec62911f713049ef48f99ede3aaa477c10125e9237e25283a108c5094e1298e9c848b1a3441041578382018418d81570f1e4c5498f80130489055e006800f02ad236e3148ea2823f056c08e811e91ab18a474b48d18716473a438c54310e1233e254937a9083076437c88410b81231e325828c918b019c07e80da917706dc15487b69173021c156878e89c302dc05c84a7094a12a47518ea51d560244a7c8f5909c23a6a45ac2a705563a6c9d08e98916712dc37c85d70b7d22c611f88afa5764dba456c3b1200122ae1d793c6915310bc75648a7881e227630d8eac90cb070c0df88651d211ed625787b51d55225e12d8e9c912b03c434684de9127186c9de4891886210a46cb8ea90e8a3a82447c33b0cee3c7a446c08729b5222e74c93a91d252206246910890ff3dbc43cc0191d591ed625584a71d4a3a9c04892d88ecb15e466f467d84b23a720b1c003001e058a270c619039a12fc03686291d2e3ab4153801909c2402c06d8ea701f6365c21d87651d4a19f43ad4765811212949ce467d9d5a03ec6cb86291d2e18640e6867d1d3e21e4748834706363a84aa792bb1f6919f607d84bf0df24f641a3845889c33ab43148e97054e186415d867d0cea19ac74c8087040e4bfc95987650f5613843da8ea7094a1d6c75244e1839a12fc21385bf0b86176c753868d094a1384752847b2a1921e60ad9461023a0c8243ad3951d2121c60ad8e9090db093474e476b894e3a9c7b786f928ba13e43b5486783624bc2432d3c51d25218e4318e6d086247b2431c429085a3a12430cebf2899217e5eb8c01069e2f1242ecbc1189e0d3c5ff485b90b62d741ad8bd490b70d5c1a98b4e90b32f5c1ab835316a1215e5508a9f154a0d3c55448538fb22f244d047d98fb225e2427cba917ed21265ad835b17a5211607381e69087512c4bb480f901e277241fd40d1f1d20ce4198f9f09023a9a419c48308fa3a92416c0eb27ce208203ac08700e920a602d83f4904b037c9a7405180a20522411c0590291208623e94a0903f4d1426d481b82fe3ffa409c015081920461a481d106851f6656089608f97198c06985d30f961f64370480fa9ba2572404c35306ae2d32403c12103051fe607f90608fe70d5c65c47e9972e2fcc1a78c2a8fcb2fd45d3834f18691f2e25a925f0b7e160442a40d38fca4ccc34c86610fca1ba437082510d6e1ab406982410cca164c33191cf0fd215f42c485c103a634e43f986ed19562ddc5f68a6319220d3c0b287cb20bd1fce6098c091a26302a3f4c7e50dc21adc35680d30cca1a6416185930cc616fc69c86ed16ee304c6c68bec8fcb17443ecc6630b6e1f562bf855286df013c03f40d38d321984120836f01a614e433082410d320dbc2e88552898f044438f871b0e424b849e7875724724df40b640d38cc2090406984c726ca16f48f8842d1d1116f621884291ce1131e34c86610482034c12d84c7235e10a48cb44c7885610bc8c9436f9aca1ba2069c36f01a6199453486990b7a3bac73d8e4b098e1f5440344c7803a00c4ac584c707e51f561b792050b7a39ec07586990362075c0ec90092392468412894d68b7b0dbc34c825b23410dbe34c85bd06dd1f2621a92008b7b03f403f825b009e463c21a919a86df034c3328a690d320064a1086631dd60dbc73a8e0b086a16f4733475d9ea60fb22dec64b0a7217441a38e73094a16dc2ae85830b0215bc1f68dfb041206cc02d933f28320fbc6d4832d073a064423292c502e10dbe069866514d21a6400c94210cc6392c21d90c101ce14e42e8824b220e0dbc2de8ff90362075c8e194cb20050dbe1a380e70aba160c2c0856f07da41ac10481b3267e506478e832d007a06440b893430e910d1e249856d2a69034e00d80d286733a1c219920281a719841a3833901a6033c036806b0cc6230c468857d0b0a161c9c285c1116a22c48fb91030c3647921a3c663068e006c46488b90b4a22ea1a3c57d0673198ca4a881b1001009628484588033022c046802506721d74ac58019068e1f5442e88650c3e06bc40f88af045609ac41f434780321f24478888f0b06098c41187f911110066012802d003a15743ea80191e62050200cc025011602340d7875d2b16006419c834706dd1f56117875d8fca00663ae80250faa0064045808d035e049c30f813d0fb2022c04681af027a1fcc0938f428fb347e446747d5804a3cc43aec75d0f930ce43ec475d804a1d7430f88f104c61f243f487d48ff3009447882630fd31f7c30f80cb01920dcc76a834f0fb91f5600c90c310591f261318825115e23c444487c92b1608cc455826b10851f264788889044e203c3e4866104d622aa3e4cb1d10851d7601287c90fd21fe43ae88f1044e1f543f688090ffe20447d787de901f0064453863111511d7647880190cc619843ae86b9163a1bbc00c880f0c62224c1a988a6901f22541a988a88ff31fa43e48339004a0064016801d028221841b786310cc2218a3f4c7c906720094016801d2b161fa40a0836e8fd3562c3e482330ffe1f4c3ea88f10fd21f7c13588108fd323c43f680910116023c04680991de23af422e8165112d0dbe42e881f10ae219422e836e8f931f2419c80190b16216480d91f88f93022c3e485870b1600740168143004a006436a808d0fd21fe441947e98122022c250801d005a) (ReplayFast.packedGroup 6 0x4e4538d970946009c016800d00f201f407f80131d4e12a475548a7914e02dc251803516a1229e03784a3047e23f474880270e1e4b345a68ea70952138475588a71d2e0c6c4858e9f1d3a23440834b4d806a128c5a6926892170efc30c823f11fa3a44013800d06364bfc74f93eb1d310efe01a83bf27bd231638a936e877f12cc753890311fa3a4403084a3097e3aac0e182df09723a9404487b70e1e00d42108ea9087e111c7508aa71b2d08fe260803524d208fc4538e96847f242c6cb83bf24ca1c543a092b7084e0b7c5ea823f1d3602dc462423f884e0b7c11f807297ab4e3c11fc007047d0efe47e8e91006a2f540dd8e930242048c1df4bd591fa3a440848150918b0ad447e8e9105be0424013802d001a036c92788c501ba04047538d971d2a06d40a890bb24ca000c38a807317a710ec7564bc9884e4dba5d0c749263e081c5adc31b047d2d469b7842724d12cbe752861929f1231e25181090066130426184bd1d463aac752856126c60e944634ac188f216042394aa1804e00b400680dd1206036c25b8ea6802f005c20948fd801a4bc2311c6230c561ad2463c465065a231a453c03511f9189e9b18ea485bf21b416f462184921096310862685bf00d400f8027005a3a5c15782a705563a7c74d8e9905be0bf419f8f1f1d2e0abc74f88a7084a210475544259d2e0aac74c865b1d4a192c1578e9f05be0cfc749832d054e3a6c006802d0546229c4628d97004e4c8c74a80bb021200d42b093630e921d3c98d87a108ca00241d28ea319ae109c21242df9d2e0a9c74d800d005a0a8c45382af1d3e009c06d82ab1d3200cc88982df06e5229e74b82af1d3e0a8c0068aa106fa12f475284c11d460e942618eab004e22d475382ab1d320abc74f80bb02120cb419f8e9326c61d2497c88a9114d2a861558e99054e3a6c15180330cee0a6414348b5801a12dc45a49098dee196435a48cf8372233a3a3c2b526591096073807282af3ab403384b501fe003400c8ea90bae142c7dc85be80273ab421283b107523a840098ea7094220cc21a89a28027109401180ff00fd00360098d97001a109c0ab87471d45004e00680131d4e055c75180d7086e2422006c0131d4e240c00684a91d562a845978d969543004c753800d094a3a940ab8ea31d5229c6223875a801b3aa40068d9702ae3a8c223874781ae030c3a34a69888e1d1e9348411804601fa006c0131d4e240c4368e9708220214001800d1d26073c0e88e911d3e40143a3441194d23a540098ea7120610444368e9703622cbc9ce8eab055e0a9c2e2936f0e2a1d5c1c181ec94d3004c7538903082221b474b81b10cfa071c0e58d971d263a7c04282af2739240e0758aa0882318640ab8ea30822365c481890b888e3aa2481c1571d46035c21144118c32055c75181b101ae240c485841f07ee0ea47528ea101121042481c86d1d2e0abc11e8e9f120629a2485c6191d52055c75181b1087e3a84020938101122b02208c0412701055e4368e9702ae3a440ea8e9f055e004c75381c91d2a03bc2088d97112f10c4253890b0dfd10460ab8e9108225422266c4291ded10460098ea7094e055c74881cf1d2602140d8886d1d2e018c0e48e9501de075474f82af0f1e4be42088ea882af004c75384a710da3a5c0d888971d2a03bc0ab85431d5607640e98e9f1d264f8c157831b010a42ea208c427089a3ab49c68ea082af004c75388971d2a03bc253886d1d2e018c0d881571d3e07447498085121613343c792f911521042266c86d1d2e0a9c74d80131d4e225c74a84a701de0014266490b90da227474b415780263a9c44b8e95094e03bc4368e97055e22740ab489780263a9c253886d1d2e19f40e381cd0396365c7498eab1d3e03ac2a1927e899b225c6cb401380262a820acc4231d45004e756886d1d2e004c0738e950392071c0e58e911d263a7c18d890b02b21d049328007256e1c5453886192a9d090e34b850a8027004c4368e970362090c751861b086653a41578e9f099a240e95e936e84872d341218ea5165e3aac00980d71d522d449b4890296a302244368e9700c606c406b80c30e1e1c5498d92d5279e50bc3ab93d505560a9c74f8e9b039607540e88a690d2e3a547488e930a164f8c2b085c302e648940f6424390da3a5c009875b087a3a84020824305563a6432d8b50848721b474b806303624b4c0428e93039e07441214b51891e543227ac21b0519004e06b80c3016e2cbc75584af095a3a8c75283b10026109c21c83f71d42123442a84f50a0d004e05b8b2f1d5612bc7518013169f1c3c9b74b2f90da3a5c0d881d703b23a44581d4cb1d3d090e43a8e9e80274b349e780bb10da3a5c581861925fe4ef41218e99040a004c5978e9106363a7c0ec8eab095a3a943ad8b4d88863aa2597c1b101ae03540e781d71d263aac2568ea50762196c1468479065a469a581c0b710da3a5c0d88b2f1d3e2c0c75581d729963a42597c1d91d562c0e2568ac1a9f23a9255ac6291553110c80f4aa581d22a8633e8d96899b06c40ea81d103b23a449f184cd1d552a7e75490711d4529c6807807701d610e42198ea71d4216ec751490b8392071c4854a6983aa0744485c90b1d21298e21d80eb09524e0249ac4430eb524361288e9a921748e4749425184a23a72484cea9120741c4750490181d6))) (q (ReplayFast.packedGroup 6 0x202a2d5c041086e20b2272c4e51d3513be15a89bc89cb095474e43fb88661bfa1b0c4a708524c9a109c4bd1d4a130c75588a9074a022403289030946004400682131d320a94432878f25f221c420642519d5243fc5e98ea129f201047528ead04a23a6c346882c86bb2a947e742df9d22070443a40799d5a006421e8ea11b2e017c0368011001a3a5c45a80791d4a005c74d8fb50e1e4b3416f8e9f06ba3a54aab8e9924920c6c3868e9086bb2a94008800d036e056c43a42df801a3ab400c806d002e3a6c55284b3058240dc06d84e324623a5427f81571d561be49e84157837250ba05bc1c110ce3a4203cce97076201b47568019087a3a846cb800d002e3a6c7da870f259a02dc271950d0cb601e205bcd971d5a10f4750800d003201b400b8e9b1f6a1c3c96682bb00f33a6497f861911f5005e082874680273a546cb8013002e3a6c74e8361016e02e40358027a9963a5a009c879001a004c15a93b4802f02dc05c800d00d63a5c8f0801b1d3e4dbc8e7871506fe1d5c0f685c3002d004e74a8d971d3609e400980b7017202ec00691e11d3e473c1bf80170b8643240f683fb0eae18643b040178df2128c2df4013857e0b0474b91e11d3d0046006802d004e00d447e8e9100263a8c00b8e930242048c00884a3095e12ac2538eab1d4a3a9c2bc847908e2195c35a86f5247e1a0474a84e509de0afc15a82c11d2e3a6c74f815723c2365a008c0111d5601e4552835d056a3a6a03cc8fd1d223aa40088eab00f206d40e08e950b563a7a03cc6211d3e0b0403c85ad1d2e188474f80131d4622742d68e97002e3a4c47e8e9100c20b7c019888d1d320cfc9d393a928320a3c1bf92af1d3518860098ea311fa3a442d68e970636188403c889d05be16b496e8e968c43188404382bb1d3118862d68e9711fa3a4403082df0f1e4c7c15d92491d3116b615f80171d26048c09080330c4116ae26186f927b10efe25d957c86bb009c016800d01ba240c06d84b51d4d0046008827990da3a5a008c0111d360ad413c8079802e3a4c01a8033010e022474c80791d4909e60088e9b056a2a8447e8e910386004c751854305be042496f423f8cb6408a008caa511fa3a440e180131d46150c16f889d002101e625e865b051a060423c4011a1460044209401780263a8c47e8e9100c20b7c04281bb10da3a5c1df8e9b047e2a9430c80791d56150c25787310f2a005a03cc0791d3e00b41df8027047e21b447e81611ac2004c751827909563a943b5862c84f301e474f86f9005a0efc74d835d004e0034552827901b623f474881bb010a018416f810926aa4b2c1be832d02e615745694079877e3a6c4368e9711fa3a4418d8078877f21b474b88fd1d2206ec04280131d460b7c0848027005a003415a8aa104f2036c0828ea7094e3a7466d90bb1d560c6c1b0c8d11d3d09e647e8e91037602140098ea300c20b7c25184bd098612dc3988ea51d563a9c3ca8278847f23f474881bb010a004c751806105be3a6c55283bf0e621e5411f84bd098612dc7528eab1d4e09e61d285431152103211fce9b154a23f474881bb05be021403083bf0e621ecc9aa930110da3a5c11f8e9d06363a7c1ae8161006a007c013802d001a210475586271d320d844368e97040e004c75188fd1d22150c0dd82df006a003437585ad0b5615742b08ea508f211c43258279065a0dcc1c68e950b8a123c753462780263a8c47e8e91001a3a6c1ae823f10da3a5c18d8e9f10823aac2a1802d004e036c55281bb05be021403083bf0e621ecc9aa92cb021200d431386eb0b5a15742b08ea50cb611e2313c00d185a0df432d832d0c4d0efe47e8e9110da3a5c11f831b1d3e3a6c1ae816100263a8c01a801f004e00b400684a3095e12ac06d8eab1d4a1be4a39865b06c30df417e882e847f3a6c1ae886d1d2e004c75188fd1d22009c016800d00f23a7c11f84a3094e1ed406d94051b2e1f1c74a423f9d3601e474f8aa511fa3a440dd808500263a8c16f8109001a4c542a18eab1d520fec459869880f30d74552886d1d2e23f474881bb010a004c751806105be009c0168033001a0efc9aa872f24fe01e411f92cb0f321df42a18e99065a3aac75488c7051a036c325865b1d4a0e94232855d15a616e437585d906c20e0474a43bf80263a8c47e8e91004e00b400684a3094e036c75380ff280a365c8f08e9486bb2a944368e9711fa3a440dd80131d460b7c0848035001a036416082bb1d3e3a6418d832f174201e40b984af095615747558ea508f219e42e042b3896a175c2dc42538df22b4a11fc0131d4623f474880850376042416f93151d52150c75580610e5e1df49aa92cb1ebe0d740b68e9506fe06349f2407980263a8c47e8e91010a06ec08482df262a3aa42a18eab00c21cbc3be93552596410c197925d031a3d7c1bf93e51d29004e1df88d50cfa365c1df8619047e23f474880350636004c74f8e9d0166070c0da81bb1d563a5474984bf071a4ea474c92ff259a1c3c5a84013806a00b447e8e91047e0c6c74f82df077e1864009867d1b2e01e40068e9d04a63a6c1c58373249e3a9c481837b111a3a649d48e93010a4e74213888f24d1094e33e8d9700260efc30c82df006a2a942609269084e058c9ce407985660ae474d8e99154a2232009c8a71b2e08fc47e8e9100263a7c18d82531d2d) (q (ReplayFast.packedGroup 6 0x2f4e367824d29092e8627f8b8f88b20c5c22b4b5b839a4c0a5acc6cf0bee3c9467b4b51896e05625a7c54b26652d3631985e91dad2cbe15f825c871b0e34900473992061ce41a14197825e065a069c0d314a12c962c383ec8487020c02f80df298908f625b824282ab037c01e900f0e1e4b543c5808300be070c25787eb0a864b4c00a8155047a104a581c099052d2a9e011916a954b04741804aa18aaa13ec2ab4a9f8cbe0aec34349fb8bc64c1a139c05904e52436ac681669217016429e9279028d240e15e824891fb07441bd48f98bd25162454c8a90df5236e1b488a92481235625384da8e4b01141e687250139234631e863b1969231e171839a800b129c00248b5836a07a2457c5830b123fe2454c3951eb20e4a453cf891eea3cd46e58f6323c23daa44ec16724d1225e01080330285224649189d5025e2552447c58108f21282446c0fb2075222e36886fa90ff445437d4879869e0d6c6094875896211c2438c47d0b8d21b625693fc90cf3c34a04438981120e22432c05f054e4b4a429c0bf019207fa416d3c119e60d0a406c11503091f6608a81c703091ed660a83148f27059c210476b943e15fc2c2858b13962ee44fd93b713d91d8631f86dc861b1b8c18686b48e8f148428f82248e7f530c0fe90a68e6330bc35a472f96962d62383c5990b9118e659a8d7a8027004c6bf87070c7e18e46be47079afe36243058d7f16491bfe02280e103224fd40b746818cd216da33ec4d50d1d0ee61dc84768caf016c9c24627a0aa08c48e8462185c21a6213bc66704ed17c601a8023028113ce04884bb283d13962ca8d4a89c334a42cf8d5088d3354c6988d6687f7074c27943bf85c20e4a1c6c863086e39da1c5c083054a0a44956435d8c5e1a3a18fc2ab11190b7e082924684f3446c18d901684a307642df421384fe197a0cdc4690cbd058e0e38d551a4a04545c741598582508a060c7d910a60d5c1ad897a81730c6c8dc873f2a9d02de025831e801312a4072847f0ac205bc3a792d10f421c842308009013901e60e88bd880770ad42f8402781de3e1a009ceb326a23ad4658401180aa341a007c3fd0d0e12f432f400d81ce44b2003c2791d3a001c15382551d35001e00680c1000e003c2709404801f001c33e8013001a041c0078ea500223a8c43680790eb5003e47e8e910cfa12b40074013800e02e447e8e91001a037433e8d97020a3a9c25480131d563a5c74e88d11605004e0088ea30cfa365c2548eab0c520942008c8fd1d22003433e84a7095e3a9ca02800f80263aaa003c279001e23f4748800d01ba19f46cb805f004e0dfc003870f0e2a00ec3ab8e95036a21143db80850335001e00680dd0cfa365c80780110006001a01dc38d1d39009e00788fd1d22009c00381c3239e3aaa008c00d11fa3a440da8e95280a070c75580dd0cfa365c553936f1d42224475190ff1d51001e0088e9b11fa3a4400680dd018e19f46cb805f0f6e1e3c9698c170e1e4c7c003936f277a109c202861902b100460078e9d07160044013c087010a222a008c8fd1d2200340808e95036a041475380dd018e19f46cb805f0f6e4b4c387804126de3a842188a9e801f23f4748800d01ba19f46cb8e9f0382009c486800d01ba19f46cb88fd1d223a7c0e0802711fa3a4474f81c10cfa365c02f800d01ba003c3db870f016e3a840b1803b0416003406280c1017e19f46cb80110492186401c8d0707523a9475187071d59058e47e8e911d3e070433e8d9700be003406e800f25a502de33e8d97008202da007ce9f11fa3a44001800f016e1c3c9668b5b04f102de00680dd0cfa403c6cb402b8bb20efa006c02b1d46003447e8e9103823a7c0dd8e93011a01b40e188f8801b02dc75382df00563a8c27282131d2e0a9c33e8d97154a00347508041086e4e040b18089165d00361fd8e99011e0b7c0158ea300da13941098e97054e19f46cb8aa500be00341d4835d0f1e022475284b9227d0d760158ea306ba49a401584c11d450fee05b8ea705be00ac75184e504263a5c153867d1b2e2a9402f8087111a1e3c30c931b2ade3a841d4842106bb19f46cb84e5084e0d7205bc2df00563a8c03684e504263a5c153867d1b2e2a9402f800d09663ab400c80db05763a6404380b70f1e223498d86191f6a16ec75040b780563a8c03684b3001a3ab400c80db058202dc74f42df87f63aac27282131d2e0a9c552867d1b2e23f416f8e9f00563a8c036887e87f713941098e97054e2a9433e8d9711fa0b7c74f802b1d4601b400684a9095a3a9c75282c125c900ae008800d07f602e40ad802a87f719f46cb84e5154a084c74b82a7113a0fec756402b8c423a9c27282131d2e0a9c33e8d97154a3a4401586191d5a0fec38384af1d4a3aac00986211d4e15b418e402b9d22188475384e504263a5c153867d1b2e2a94161800d1d5a186c219880d200e1c1c9608ea51d56004c0158e99115e4bfa015d5571e36196c01588c327222b42310c4e504263a5c153867d1b2e2a9444b45ad80be1edc5a74213857e084a169c47b08c5084e1098ea700d63ab400680192659084e03584e5001a3ab400c80db05a61304751821304910b4e75688db0c32128c33e8d97087613943468aa5001a130c25e86731d563a949c4879325f21ddc3d388952506170c74a820106fe0b4c16a8e99051e) (ReplayFast.packedGroup 6 0x303c5b9834f0b1e193452f46a38d46144c199858f144e4ecc52546a38a2617d40b293cb0b2651f41a683350d46183a557cc9f181a4ecc55748c9990e36645b5433382ca4f2c667940084df0ccc0b4826f2ad2323c4648bea879718ec4d9426f82d20f2c1378c8f1193163c2c388b794c2325c0b288cb0b2a320a327c58f14ad17d62c78a3887972fac36c86bd17bd0cce63b8c7118f218ec36c86bd18d509be137945b0db109bea6c89ac82d305a41378c5f17b6316c3318c650a2619a46318b6505ea3c22137c16904de31b46388663152631d2137c16904de32fc4644271952632ba137cc890cc63274a94816b8cd2326a0b4c9a3135205a45498169116e31d459688ea82d322dc5f08c71193a322422e8513193e230445e9233246e05940b4816b0b26241c52d8c9b06661624327827104de324c2fa87bf0b2e451c70083cb01c64b1a5f0cbe717c62f84549c45d2569230e04981ae916f19c461888c30d9a2f9445b929f180d22de5f288b71526058472e4be58ce22fa2549c67117ca2f6a461c67111852326a8a8c7a9187004c54980131186004c4648c6118cd1a6ea2c869b0db1319e1e494af194d31861e48cbf1915148e019852297cb2f8c5f28bdc916f19c445b8c3198c2318c92a8c66916f30c45f48c7718e231cc45b8bdd1cf6301c33b8c949cf718bc6368e7b0cfa31ba73dc5891ce329540b28e5d9b362d9a5f4c9ad07922fa44758c8c97d326b41e48c8b197e26b25f2c3c917ca2fa264ac01b0d9a0ca44548d8d05c60e6c7f481f30b2130c633880131526004c461801307da23241e490671862322c6464c319cba0f24618816529ce325272eccb12262329a645d4e71915325652e85890a06325426a91f097cb539c5f24c31879249ec5ef4a9398d244c463148c99942327ca5e8c9a918731e48988c728fcf47dc8f5856120cd1f6e63c8a931941050617f82f70281181e00d86068ad3006c2b4433391160d3419986a30ca104ee19f818680d3006c09d8c308037006c3ed83290fce230c3ed887d00d1230e3ed854f0dd21f6a437c39f0799205693290c690030bdc6f247f58b1a15523f0c1110fc11036253840c8fc315740b747d7815606ba00dc01b0fae0c9c3ed40b3816601ca00dc01b0fb7205491687da81a306e40f440cfa7363fb2036c5890aa901ae3598314803721f400d924d00d31fd4400401b81a2033c43e837b0fc221f4036806b003621bc464835700d21b8c3679553118501a6035806924a138167028ff49c9f1ad41a0953e91b70da4a6988da9b1b3a2c45445bd8b7a3a248e5920485730ae46c645bd9f4a16f473d4e4baa3e4bcca3e4e438d52495a3e2c47f0f8910268da91a1095e390a006c4091d0648448ff90cb001a4042721d1a1215646bc7f8800d1cad364e6c9819303223d826c9c007031e3b726c2c5871bcd30966128d8529fa364a518c08d294d28b65148a310c7a28b2662c191198939067838195215538e604c80069c6f0ea422080c724d11f2621587c89c4f47d49048429242d0ede2ba84bb076d37a62e28de886f3032447883789c4b426c77d8191208d1ae635e86b89c0f129423f84d9268a027a702d1d90a864712290c6b50a3f148428f803880eb070403a4e0189aa1a4a24fc49f20c531666a88c591ba137ee0398d55007e001a6fbc4bd253537d60c08521024909160788435048937c6047916c9bdf02149874de9894a03bc0ab938a867b074419e88069adf0a9c07492712945292607493751f6928de06180d70a1528d651a8a3714912c865908d6e990b16642ca8c849bcb0da41a14de38372070c7e2406380c2018c7e84de19a4a085a566cacd254a2b1a6efc927025e25626eec9cb13da54545084ac58c5e2b123e1c2910f85376e7ac86fa9baf1bec0604dd5835e160c6844dd1807e039c8074dbd885a36f26e5c087054a1e3a6e0c1050a1536f677b80412ae936e607380df1db108d611a822311e52e1e3608b869b6f074c0c34db187be4e125f6c7f317d936b625b850a9b5740b4771818f1d99368e0b29330846b08d430b4da1806a008c0a44235846a474251aca371469290e00991b2843b08741148038946f290c51b8a52904749e44114a3786b628da6cfc9db125204bc4ad4d9b869e5002521c353069e290a6ccc1e3288d365e15782ad21ad35de501899d03c6249a42ecd7728822a6242dc85b10b9363635686b309e935fe08e9328974f04840c445478a2e16942a346b98d7e1ae45d34bcb95da1b2c5e54d69966a35a26bed4d3250d1e160d9878496a3040c5a84d7b83665092459c1d9116516f621785bc908b06d44224d67810e55626b2c0e926dd33160de8cc4997312aca5a48df888632e2446c47d11bd08f6082823c80cf019c44644cd894e133201dc10500751e762c4879c9aab00f4aa44d53897a42626a8c18f27ed352e22787f88fb3067c3ec4d15810654720c5c1cf0315336e07c957299b3007c9744cb9896627ea648cc7b1922167c6434cab8cbe130489f4c358a8a097260bc0f520c5304e21e913c981303d46ed43fb8af20fea5ffc05725211e16070878497ef15fc0a241538376054a449c2a711252fd6148954290e307449f548638576196c8ba438d90c60e348f145658a2623ac438856497b3162c2a945f38bd217cca904bd785c607cc1cd4bd585d2558a3a6c59f0e99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x319e06280d90a113196a1992890a11318e54a8dac98c300644288a5d0c2d1a7e34f86bb060a2cf262fc665268131765dc91b098b7248c0f189fe987b14cc35a4c3190aa4a5a617cae10541303e1ec8616877f52b400c8621155e0efa27cc4f909ce036a606d2851735302e46e8d57015e114c01188fa980f147c2bd4bff9642353a5f6c58302892fae1c286b49637030c58d4be98afe16da5f3c4eb09fe036a5f2c8e908a52dce09f8b7297c70ea466b40a5814a036a5f0c1390ad52f7e7df8bdd8a021a625edc2dd27752f36259889c9747076406d4b7d822a06225bbc2a929452dd626182b501b52dce09c803896e307dc4634b6f85ee0c8c5b6c22d24ee34943a6c11502850cce1ad8dea85e30ccc1788c97025232d45f58b750d8a1d3464142f1866604a465a8beb16ea16245308da305e12dae7cd8b1d16d3072c95381fa931704a44db48d1992216642d28c7c86eb55a41ba812916ee53c40948ca311a232ca43cc6730cea036a3f9c7f310f22d524bec6b90db521e63f9887917991fce5f6834f0fe62dda094c3350d9a4a7c094426f86d2198c920826f24a6074ca288ad483df4f147ff4129825215fc0f7453183c64bb20f7c53112fa0cd436681ef0252198c286848913162dac4d5453183de25f419a86cd0252162c2c2858d19aa0b748ad8cc30d3214c406180f913e20a8419d86b50bce2da44c58b6b96a2245a5b4cc8718fa2db457d8af492fb0cd44be8cd5264a251a579caf30d312d962dc887e95e713e451441ef82522d945a386cd15e607bc4d5832911b625f44d392070afe26a2579c12910362d1a0b1caf302c52d965b2915b168d2d9e28b923296cb262c0948b470a9607bc4d58b5183c633e25a3c9ad168e26cc31d89b483df07bc48b4b47936a2da436c4b41a0460a8259dc38f15c52cbe5978b3b08fe11f477e4b3ba322120c7804b2f9e06468c2409192965b0a9486b48399072295257bcd09254616cc37d49efa99e1bea40dc6cd0a191a6e2ca85ca879704f469241ef8b1a04a20b4d58d1139059615a8b2e825304a40b2836929a605a419489ee82d32694094816502d20da40f78b3b26f107be094816502d20f2c0f7836905ca0e5c0fd81030d310f2e094816502d20da4a6982e5072e07dc0f88a2883df0b941b494d3072e358c0f78a2884df4d7c9204169936a26b40b4826f0b1e1a6c0a2855b07963eac138c271122d1a6e0b4812902ca09bc2c7816386d20c8c0b195652956206c17181fa84df05a42ad826f135a0f2c34d89a295e715f40b1c3691ffe200419195652956089c16b816282cb05944d2433781ee02b20b2c98b066e30f40b2401b803637c2518c01b14612bc600d8d8c8a43006c290451f8036147a46dc01b11b52b9e00d8bfe95c7006c6ed421d8036087211ac01b04692b3e00d8caa93df006c4f74aaf80362d42438c01b10e122a600d88a88ae3006c2b8474780361d1a279c01b09e515ae00d856a8e63006c3984277803609da556c01b25c9004600d80109157006c4554a5f803650e200bc01b002d056600d815894bb006c8e84a5b80363d4252bc01b2a0d295600d8e8a9497006c7f44a47803640da51cc01b25c528b600d94b69453006c7dc4a2780363d62313c01b0c4d23ce00d8ba29193006c5a048c18036341a11bc01b046d22f600d8b7c916f006c61744e38036138a17ec01b05f9220e00d94de90a3006c47946a7803640ea351c01b273d1a7600d94208d23006c991468f803641d2328c01b2191193e00d930a8beb006c7b745f380363dca297c01b24b1089600d822481b7006c06d43a3803648c201cc01b00710e1600d922a82cb0e140b28581066e163c1998c9714c2356464743858666320a19bc587066e0e144d689a3079209c429743858b12245a19bccd5066b26d4199d0c3134d0bc62be8c8e84e304bc4a341978792268a0b4c9ad02d2161c4d690c3032e32c43ed94e70ce232a2137c50307da04b66588c690fb604b464b4197a18615f4647827118d105a664194d9190104a6094857d187a04a42c0816518f2430c635416582ca065c294869d0db605a20cbc7db0792430c62e40978592025a0b5c26b0ca105a663495151905059665090c318fd04b626a91ec825304a4366929f02d204b46368bdd180e163c738412d84de04a41c2833702d60ccc334812d1816232452b412d8a2604b45738a4b05e2059419a8ccf279504b628983a3025a05946cd816516da2b3c0f18196825b28a452e812d14710e8e57b8edb22662dba199ca4715c604bc8998b4682d73354094412d85e2220a094c169025231b45ee858718de163c52a920718d504a60948c8f245a2daa094c16904de0ccc1c28337116e17d452d8b6f0d7e0bd446088bd0a2611ec7a188eb0d4e04b409483a30be605aa199c33317d517d6289866327f219a45b88ca505ea1afc68643858b1e05a219bc58702d10cce9168b4684df09bc950826f02d20ccc6368bdd180e335457883370b1e295219bc16525b62d9a199c26f02d20cdc4be8cd506662bcc178949f0c9d0cce2c78513264a28b41998ace866f09bc0b4897d0d46163c19b8af329d6295a19bc9b30d46163c28983370666245a19bc47b0bea059428993cb0b2642fca3e834d0d1e1a449978337054a2b9c4288de907091a8e11386a3191a302c5568b6b069e502a351caaf0d46) (ReplayFast.packedGroup 6 0x40ac2ab8323098a395c2c38b7107da141c2598d311cf632845308c7915623f346344e5786ee0c8c74f839a89bb24049c080df1e050dde1728323045e395c2ab8a431cae098c11782e306460b7c1bb838f09ba07c443c44dd8aae07ec11e926b038e3ffc1788eeb24d20ea4a0e437785be19c472b8557045e0b8c1728323168e13742c38ebd072a15f477583770bc913761178b47047a155c99f822f1dd61d6c26e83ed283913762ff822f0cbe128431284dd2831395e19186e922a6177c19191530dc61ab418a822d02860454574902b10fa161c01a857d069a108411783ed267e0dfc75094d51cae10e475f4ec5a05630e275fc42d218a41bc2648f229d7b12dc2834eb5a33a47cc7294eb3a1de10c48794a1b9436506a0f7d2f303dd0c96192839a9cdb47d48f6843b1cd9309602c83f285bf0b7c61282592b0a47f2612c323184a089c759953105be3e6c172822f16de097415e8eb51d763bac1784ebb8c52506a75ac1cb020607ec276883906f93ace16f8557064a21cc6534ea38bc24d5a612cb1d05bd286e66b862502cd27d6216910c93af462c7f7831b21ed0b7e16f832313ae155c4fa49d785be0c8c439822f13ad27d661291b293af286c7518a12938b275c50589f5197e271216fc2df0daa155c5f9832323653abe8fa8e8d11ea10dc80f92169d5b0ea47754dc1806a008c0a14c0f818a03540fd46858a063704607441b8d5a1ebc672841b0d093aae30094ef0775326614c9522992349a41c648d191a232446428c989d533b3c4e04ea1936e269ca8089a89d3700fc01e8006987309744818392908f039c0f645bd908e16f25b4c39b16d20e4a29acc390a69395e77e909f0992412a463d2d7118e029a6e0c0bf019a142a6c8ceeb18c7162c28145359cae46bc21891a089cb23c417b8d250c0614d2234c4e508d1180e35886010c06260e5b9831485bf2edc4da82df18c62edc113822f16de260a6bcc63d141d260e4c189da85bf0c8c16f4d37a5e6547c37d42df85be2edc69b8263149534de2ab822f148534c6750919498c728845dbcbb71d35260e4c18ad712dd260e56b8a112ac2260a445c63714110b7e1919153136a0b7c44591530aa6318c8d584d71409222e8a98a2085bf154c69b8d7905be0e54935810103f603540e6888b0d050b7e2a98d3724960db49788fed13d626d450284d7235634c416f84b31b2135e61cd915524d634c48d5868d236534de9258a209a633704a41839a88d334dc6bc85a508d1139669884e508d13a9e06c93109d4b040c2844ea3a4aa282a750ce53085a4672612c22f184909ce02c8273006a050a74fd26b29053a7629d83149ca330e472845358a6a1ad2306d2bf0c193a6e81583fc9d330f0c93d48f98c5e23e232ac655140d324e64984a09743031c5d04e97869220444064c0f981e089274ad4e1131d377e6ef89d89d272f9c34c47d7a5e24f1439480c303921f5a605cffd1815121e24389109d232484a8289969d171aec36c427b805a09ea73dc6d506e920e61b4883897971af45e545478d86151a5fac0df17e9399e0778e66800b039c002413b83a204ea607c5fb181d0ae619d82b887e351141f84e7580be45ca1c4c06507110e2e071838a90cb03a4432484189862102263c1bd098d28b64788a2c956f0f0c55b4e71886654ba45dc0ed1175009e0dc8026801306fc0044e678372556a72ed4d32861295ea698a569ca3465c8d08429235d0bee394872705f60c521a1c811068538061dd86ab0c592bae4088aea9beb47dc905842d1d1d376e02c83f49a3f0f1c1e289b897d71b445f54ce58cf62bc2212c1fb01f6109412e4beb8ad62faa1bcc0cb06f1137617b822d09b91cd683d8fab21a21cd47464be18da246dc7ff8ce511151476368851b06460c5435a822d17c1146e28e851b0ad131f65f986dc98571ae436c4343a6fe0d0a5f9cddb045e31f255ecd1f17e630aca668abc853f0a7c9b64a4b8646292a6f8d2f125e607241ca4debaafe2832525c6d10cf6292a6f4cc9d000d31f663e863b14f1376e91494f69b5b18ec53f4c7d98fa20626cdca1112de0d5c4cb4d8d889e09726b1d3df19a5353e15394a29a6b085c686c1fd03b5342631888589a0f3ffc8db81752852036a67bc6af0d621aa40928ccf83ae075437d4cb388ae116420b83f490bf05fc603427b806a007c52b888304f605ec06d485990b2217a658c2ff06e205ec1a5488f89e20f7c9909391267e17ec4474c7d98fa322636d86bb8d763222270c4e10b3234d217cc6b105f20bec428861699570b949dd4ca985fe37d2653c2e5194b0974651c2bf0a89052e19e81d102960c521f1c3e307a622da4bdc97b12c1327e116821f00d301a445b8314993b513c4b2499b8afe2ee24bdc99b1266238c4bd48fd85ee327447e9276993b0bdc8ba8342993703541438c9586ce46da649c023014d32361c98699155e0e6a645c855148d322635e86bf173d211e42393651cce10d473a4c3998723944219919a990f03e45704c6f803231ba640c45d04d602647784c7f9772374a525c8a915e2292c4634c7d8cd225f2553caa700fd091e0628247166d30f630a8c3c98f7031c1754c6f98de036a63bc2b504b931d65cd81428bef17dca4283a919ed31ce983869898e30b9cab14c6f8ae22f72636c221046200e234fc6db241e1a7a635c555171d)) (q (ReplayFast.packedGroup 6 0x158c188822d043e004c0ad86ab0d5e0e1463a415b83f6303c212807d1869019e191806702b606a41cd43afa4aa283a1c6c44d04b90c9635584170ad60eec228807d1969086e20b83af2a49019e0ad82630622087c117822d0646086c0a18119022a0e3403386d3064a14845b49285069219742bd8b5b2a890c962db821b071a0c440ad822d028604540338555064632243154067843e0c8c192839316d230e4935806706910e36116821b028604540ad8263062208bc1138323002621cc2aa838d16d220fc93b85ff0b022e6c474846a871b086c19188730aaa16dc1c6862b8c7246c2235c46b0ad70974315845488d701f443c43ff87fe11421c6c21b045e0c8c4398555236636b4586421b82b6098c18882270646146c09c8569071a14ec999857f0da62da435a860504350e3609c82630ad214ec009841707a6146c116858b08aa114403e824f18ce15aa0adc263044e08b4009825705ae0b8c1c681370c9e2ffc24486071a8a056c06d841508d6005c22b446b80261054113848908d6163411783230aaa21cc37186ab0b060eec92f84491a9a4d9c1a68d211706357c3178d2e9abf286499b89e49a9b095c19181a9081117ce31d85f29a8b05d441f4bff871a0c8c5ff8d018b062c725ffc323071a2ffc191858d0aaa21cc06b924297ff4ec49b34be5a66e28421c6c38d04c634041ff8568907f0d9c7ff45f38c6a48b45de438d84c63404191822f043e08b44c1825700260e3422a845709320fd21c6c2631a0215a410f8323045a260c12b822f00260e345ad85b729ca17cc2c08be4871b087c191822d04c634044c185550ad2045408c8227045e0b8c41f8b6f1ffe0d3445e838d08da15ea1c6c6e30d6e21cc1c68d2109c22e0c5ff8d2f94224cdc4f14bff8c5e1bc450c4b8393fa18bc4ff44e197fe13843178b8289c313846af85951a892ffe697862f17fd34be2708d729a4327a45119337140520fe191821f045a098c68089830aaa21cc41f924297072e0c5084d0184ae098c188822d002600d40a1851b07a634049998ccb99961152680c22d19e300d429d81429997105c1da8bac8ad700d42b58eab1c0212dc65ac4670a112cd665a91b28c732cd431c8d690b2a353265ad1ab23624554346846899373484a8a8d88992b44448a290731e4e47ec806920d055606ec072954a8e57446c8a5901720f61cac8ed4c83850a003a62ec5c91ae12c762db8c5c930b288c4ba9561130924c64978931127a24ec1998940906720cc20d42bf857e2982574d3dd1dd5286e88b8e891e56404c9028155243120fe753926b15d10fdea86866107ed20ce75683f2834b06941a240099b9e3a246d98e031b3a3a0c08680088d0b158474145079dd6501c20d43d78a060f5a19ac5fd1b3a10b47618007066a06447a243d787da141a1bbc833107e3e3219acf5b085a3d72119ce8d21a23cb4264907a80270c8c1bb80130b12004c11982df8b1a154a119d5310466004c11783d68467286c00982df064616241198563046e00d4342841b0669286e009858f00261624009858d05be140c283c41b025b39ec281812c883739b420d8435086e3a3220dce850872485a1ebc58d0b1e0fb216fc0130b12163c58e82e503e6330a009c3230025086e16f821b1a02325440642df85ee2c2c64d880c84f3476c13c8cf0848f26cc4d184d51355004e1bb82df0026162c58e82e50b0a106a009c26305be141c10f8a1b07ae08b411380131306181461c824714c214fc6924a61a82e197a50dc22d01220eac4c143d78496087c283822d1af20b7c1318983006a0ea450d83d705ee058c36988aa87af08bc6bc82df0a0e0b8c131821f045a260c1d483d705e23af429a4a1b8f5e14fc18a4507843e141c61c850704ba087c1168013270a35e416f82630a36260c50d845b0eb611ac233846f0ce229842de8e7b1906323c6658cb4943717fc75d83ba8a0f087c1168013270a35e416f82d705c6286c048875b130611ac233850701b616f409482f11aa6325250dc21f045a089c00982df04c6146c4c186050776197c50d82f71a5d35e65db82de98e716dc3148bb9242918a63148a0309a626fa5dbc6e31d421ba2009c2df0b0a004a516ceb31c35180e143828b018a035406c8a2c8a3b35e4510401385be004c2c58b1d05ca106e9358c7280270b7c20d8ec5176e08bc63180131d463a3475793dd1d95106e16f8ec50dce08bc116821f18c6106c131898307523bac5a3441b85be3b1420d821f045a01ac188825d04c6146c30189831d3e188c1dd441b843e08b417182d70496098c28d898308360c5428e853f14363aaa762cbb70ab13afe60783989d5f04a41fe4ea38afe3abc09488d10b6e486a750c6ad1d393a7e2bf858b08ea395e935839a930722dc4c1462989a2135c4e3406b80d615021c6cbb923690b7e16f832306ef095cac2839a85bf0ddc16f8b1d1f36072c751869885bf18a419182df045e08b410f822705760e344d789b324aa26b2530c50316e2141a15dc3f3075600d4302865f057629821c6c6292836395c1c6821f06ee0c8c76285569caf395c1bb83230736178c314901f1a61395e314901f1563154c47a4629a0560b7c1178323045a087c1138ab10c522d1a558c5ff07e60eac32f80350cea298614281431a4918a6530902b0aae0ddc191825d0c520e32530c227045e) (q (ReplayFast.packedGroup 6 0x2dc45258cd5006e00d40118585028608bc1138315014e1acc35686b10afa22a457883ff15ee0dac1b69113096e240c25185b1082a159c1dd83bd07a2002422680a52365002669b837f08ae0ef421385df001202965f9800d93f223ac4ed40099a2a286c0ad89c51bc600240068ea91d3603ac22e847f270224ec1328ef280d306a4131806700263354191821f045e08b40a586d1014a260c034855506ca329c8d98bf31442283c50b84f714390296191814b0d5a0c5403386d104c6004c66a81a30b1a15549b382e306d60db405242fb94fa19b452a42e380ce335419181a30b1a155411791b317e611a20d1c0350646019c0a586ad062a1b44116826300260d940a18ca707a633c42c58459034611520a5c067064606a410f822d045e098c0098cd511520dac1b6814b0072260c03488b70aaa0d9418a8c7502324a1417d84e308ae10643118a5505c6097217dc8e9196611545f381a3896631920a5c0670646098c45482270352087c3018801045a004c66a8035029616345eb855515e2128c20a84b708a20f4446088ab287a0c446ea838f19ca240c336832300ce2f5c113801319aa16342aa8451287a0bec0d4821f0c0608bc2138583034646cc5f98cdd192a2c8c69e8c9b158a2b1a15fc9e924f627620a5c0670646098c454836d06d6004c66a8365057e15540a583d109c611620a5c323045a00d415f81430026019c66a855504c6089c0d4821f0c0620041b288a9029608bc2138303015e119c72b8a5506fa19a45d0437d8aaa0df461c446993d6276c50795151391119e59d87350c8e2fcc494437d996612dc63242bf8646004c033826303520d94454836b0a360f4c15f83150b1615fc358846706fa395c653868286fb0b8c578841506f9119e20b837d88a62a6c1dd42bf80260f4c18881670a7611520d4c26300ce0c8c0d48bd707fe1ab41be8314835308b4117821f04c6019c0098cd50646058c15f86ad0d521b4418a81a90aaa050c01a836518721dcca0c83f50926197a1b2c07d04ae395c52a83928353089c0338323045a0afc3568315118e06a4117821f0026098c16b8cd513060f4c2c586d10dee33741ca839324d6095c632845307622cba15fc0670646004c13183650646019c13188a906d619dc52a867105c630d20d4c067064606a43568315057e0df637b9366857f0c8c0d486ad062a019c368822d044e087c17d864b19aa058c1be85550286045437b82be86fb119c033832303521ab418a8163024e08bc13182d719aa15fc51086d10dee0e540ee837d17fa2a2494c8d5a857f0afc14285450e55119e0d486b70db106a61318067064606a45eb83ff8cee2bc20d4c0670646098c454836d06d6089c10f88db222608b40098cd502960d94234855507fe138c0d4831518ea231c2ff8467171d0ffe009806719aa11a42aa83ff0646098c1b288db1152052c113822d015e119c52a82e300ce33541918263044e236c454821f222608b405785551a7a24fa234c32300ce33541ff8263115208bc16b86770afe2954171867114420e6c0ee8a0f06fb0df49a38d431ae216546ae446786fe49ac11943ff80ce19c4745437d8b92317492a8d6c83531ac40d488b686cb01f412b8e5715e10b5e1728c8c856f138423442819a06412466040678502004c17293bb00cd0a06191806700260a0418a8d2504c608b435688b70dc616242be8365056e0b5a1b2c57d0bbe0e5415bc34d056d0b5e1c982bd04ae10542748456857b2dc41c994e505ae07c406d428180ce162403382630b0a08b411783230026050c140825707260e6c0e582bd06ca161c1d185df11d20ffa15ec06706460a0412b839307362dc4131837c852b2bb43784281845a019c2c28143022a089c191831100260af41a4858704be49341408929127e0a544e44281864608bc03382630b0a0c4411382bd16de161c009822d028604541a48281107e0e8c4748b71068a22f4229841915fe1b5c2f98dea857b08b4033821f0b0a050c08a822706460c4423383930736444c0e5882f057a0972233c22d00ce098c2c28143006a0c8c117801305ae5064233846b006a158c0f883a308b2161c1fa4563872a3a9c9ff446b8646019c00982d704c62dc42b181f1072a07642be846a8ac7036c1d1841908ad11ae16b806706460e542f28ea70b0e21d47b44467845a019c2c2814308d63a9c2be806728320b5c01a846688d7177ca7244678b0e11c47b442b798fa07ce49489f912ee19344c340678646089c0338d250ac60adc8fe8a7d16d607cc1becea702b10ade15b832300ce34947538013044e0c542b1822d116e087c88993ff1d4e1ac4356841716521ebc33a81a9049e0df453080c30756538a15bc32300ce0c5435686e3056e16342aa8d00856f0c8c03382fb00260c5435686e3044e158c11688b71a4a08bc10f82bf08ce0adc124846a8993160458e446b819e210c8d942b78d621ab420b82b70f5e2ca41258e5688cf0c8c0338d25043e089c15f828500260c5435686e30ac608b445b85550b160f8c1c994e505c6095c935850908a60ec47b442bf85ae3afa15bc62d0ce6092c12782b7057e0e640d483ab1d4a114a212cd9519de348c7f98d8a814b0f44271845129f2105405284a08353119c32f415b9e5e3a3c86984c920f9019e191806723fa06a4191806714fa47f40e582e5044e) (ReplayFast.packedGroup 6 0x7f42bd846d0dc61aa435b8c832486319c4c286ef2986004a1e9c1fd0b6e2ee485a928f29850f4636785ff18e90e3e2bd84bd15810ade37186a9186e199c33282b717ce0df62b88698856f1ca469a856d056d076e36186c50d822e7a0b1c22d044e00940b181db05ee34943a69277068a19841a6897d061b554450b4273927a4cdc49c41db84e60c320b1c1db05ee08b40128d25028600241b5817b068a0d3411781fd0aaa46cc85381631d21076e004822f03b6030410b81fd04e642cc8ed81639aee18ec0b141db8182076a1bcc86114690c8e4c08989266e25fa15bc72916fa16dc69a4273804a15520edc21703fa0de2035c6e30aa900962c2822d044e087c03d8009004a0c8c374827304ae01ac18a813903b623c41c2857f0352035415f88fc83b701ec01283230012087c113822d0dd209cc12b806b062a01f40ed8019056d076e1c281da856f085c15b43799d224272199d13722c60a4478942f590b63424427406b862201ac225869884e70de418a82f511e209ca17acb73070a0f4c66542bf8c0e0afa012c00903fa08b41178227043e01ec191802500fa093c1be831502720bd44788b73070a162c1e9857f0352035406b86e911fa142430384510d6a105c36942f5801208b410f821705ea0e1400c918d110e1f7a17ac009042e01ec113822f03fa0c8c012824f06fa0c5412b807d2656087c0ed808d0032463451a8857110e389444c82c91111076e09c8727042e07f42bf85b70dd20bd45be81db06650df617b8311042e01ac1de83e30032184c1f840258646087c03d800906f20c5409c837d11e22dcc2c583d30afe06a406180d700490df609c81fd042e09cc5b983d30afe2df439385b701822ee48de905d216a398c7fb94c301ce0104947930c86f30bdc188827307c601aa191c3231d390cce5b9860510f22eb2191c22700120bdc03d83110a9a07f42c5857f174e085c060833285c728140f1899e856f463436e884e84e715fc15b4163940a27ac5128bcb266901ee004816304e6504c061807b168603fc1bc82e3045e2c941b586e905e20c8c42d8761109d0de6139941305c6031c06280fd02c6155c0ae876d0d0d0dae17b8d250e9a4c12191d187231a10d48c042fb85f61472139c32304e61ba21b2c971254a25e2191c36505ee3494116822f044e002419182e302863704612811524ee4c141a480d724d20dac33086d30cb22e6a1b5cd31168d0d96139830d8012085c060918884e709cc18a86b30d5a1ac41868322866728ec7608929241e24aa139c2e3045e09cc0b185870646058c0ae822f05c608b40a1803508420ccc4d289ad134654544d343338bba3942191c2e30aad0bee320863f14190b8e2c2816284c731f40ad4163801207f40b188f106f2098c30f82b78fba201440e87df06661ffa131c08b011a030476087d282c7089c1318163056e0bdc5b642b7856e002463e86e9042e46245d4873e856f154c0b1c00904c631f40b182e305ee349493b812702c20adc3748929140a52344cf42b780120bdc47e80c528260b6410f82b70e720972171c00905c61ba413182f598fa261c4bb82f505f50b8e29d82e2860703fca0942e385c60c5217dcc7d018224fc4c3943b14390b8e35686e30ab1058e131800902c60bdc69288fd0272035417d42b786061392132d18d056e462a0b1c26302c608bc004821701820b8c3738eaf0afe162c1324163843e08b44c18035045e002429d858b015e15fc0b143038d9e1562132c5030c5216dc13242e3818231f449f8929144228144cf81e3070d09965dc91d484c7089c13185530992098c8a9826485771fcc8c44265845a02bc117821f04c60aec00481fd0ab60b8c1818265116e00e418a811506463c1485390530322245a191c55b03fa0c8c98280c301ae2154a098c908647085c330842106461fe46984265806a18140a18d251bc230dc2378264864720cc12b824f08422f3c0678e2716ba18cc5af42e384c6156c117822d043e0aec096800903fa08bc131822d0a060c0c0338143022a0c442ad864b106608bc10f80092826095c12780c501862d0c17193050509019e6928de10182019a181ccd90e4d0af60678bcf16a9098e1318bb7045a087c4c18605070a0af417b82bf8d6a198436942bd976e00242bf82bc84c7087c11689830c0a00d41c2822f00120afc17b86b504c6504c06182fb8afe06a2131c57f006a06a406a8a3704c60bec3678c3485f715645a3858b18e50afe116822f00120afa171c559179e033c3958b6316c218ec5ae42bf8afe00d415f858b015e058a15fc2170c0a07f4188857f0d6a16dc35b80c1177242d437894c2857b085c2ac8265818201a2131c0d501860baa0d4c1852609068e9e293590689058e060821703fa06244988ec1122a245c49389210c520b2431e8694814f085c0fe80c1216e530c95280a598b62662034c5b717724762033c50305e2156c31491d28027424c34690b0801301a42c480690b0e01a4033832304c6292c5b882fb014e08bc1138163045a00242b48585116e0c5405286b70afa3354009815b943a27e44c38a0f13923ebc49f40a780ce0c8c131806916e2292c117822d001215a42c288b7062a029437b80a680271b642f980128297149c29540a78cee0af2052caf118ea19dc94240139f820afa004c06702c60c8c009826300d2)))) (q (q (ReplayFast.packedGroup 6 0xa540bd8569082e086c15d86b7077a1b6c03d8a2b141d0a561a28647069a0adc49541ef92fa28844948a052b0e50444cf40b980260c9c14a8013025a07bc126861900120c9c2c381fd0b0216dc5dc8fa9202a433c88c80a701720ada16dc6b90dde1b64508863b13090afe4be82bd909e032a14ac5870aa906a614a927b05f106960098137864e31f409b412d8626004a033c0670b0a004c193812d00260c9c1ba82fb1855068e50e8cff141d065e171892880cf004c12c8013064e15640048013064e019c00983270ab2065c00983270b16068c3c481a5075236445a341a591e215a20d1c50308362d1a0cbc013064e00240cb855b00cf019c178419780260c9c2ad83d700120bdc1168197093220cc5a341978ab60f5c2c78581168e23d420d8a3722d600d40d44165a826095c5ee4163934a065c4d640638bfe19d4530401380261624031413d943a27245078ff313b504de1868977144a0d5c4cf412d9442283c4ed8afd168d032e15b8a2480cf085c06082fb23b5018e009806305ee349411783cb00ce163c3718583034a1adc1a680cb1bba2772065cbb90de101ee4ec893713ee263a033c06305ee089c009848911e201ec0338d2500120f4433380cb04ee05d41a48863193e04dc093822d0796155409683ad057d04b63338605025a1a5c61a84450776143c09e852b13b504f6295922d07a504b61b28698819701f41738c3480f7004c0318d2505ee00240d2807b0012089c5a182650b1e12241e586730aaa160c2db85091669019e00980630796454c033407ba7fe01ae16094fe80cf004c2c7806300260bdc113848900120f2c4788c9f045e156c033866507a20fb40358b432826141420d89b5241e26da035c063043e0bdc39c80130796156c0048d25034608bc4788345019e341c0cf82e7179e0af45f88b632a2e2d72033c58f07da04b4281838707660c8452140638026163c009806300d6002410b8067193e00bc047801d005a51149228583044e01ec63e82db02ba241447388cd1096226c7eb888480f7023c06584c11ed2198447d40678026018c03584c1006e0ed4922806700f604f437486e30d5a1b3c18a8c2d0d1202dc63b413d806e408c113800918fa085c427858302c501ee1138c3680cf018c01b92450026019c260807b082e490c12e84470dd101ee26084230b1a154c37340678026018c2c68009042e019c63e83fd109e105c2c1807a80cf08bc03183b500ce105c1a940678026018c2c683b30012156c521806706220c82035c0910762327a031c0630b1e004a031c009042e004c031806b02ca1b8c35586ad0d521b3c1138315043e08b40938137027a30dc14582db07760ef41ad8583064609cc35b925f17721bbc89a826b143d0d6e14a82f90a2214b216dcc9f24c60b6a0b2c06b0012018c009835b0716089c0ae8165089a1ba21d3cbfb188e0d3c5dd438b982a0c5409b83a7145e08b410f83bb0d6a327c93186cf01961d8c341435b80d6004c192c58d22a50bd606280c70d0d0aee3008e0080d70024009806b042e160c63e884f00d1099615a82ea82cb05943438c7b186901ae3fa801280c7089c0098091193e0eac2c684bd28ba00240318315045e049c55f82650dd21adc36982bb00d600ec33083250a05099635b80370756116c2a985550d9e099417a835b0dde0e2c94a8abd172d0e2e6a492b51a7d0d6e14a929505f30d6c3f242f58cce334c124803b1b19099625e82170d0e0ff406a846f0b7e030413242bb88a20e1c178406b98fa109442786ee80c7004c0488c9f006e0f8c1d58023097a002410b86ad00d61f5c15d86e505f20fc4977803b07fe1a2c27f85830b6e11d433382770cc209240d8806305ea4622031d21b00c64824796917f229612bc1c543ff8a1201f422a43f18026024464f83ab08a10aee0098091193e01ac1d584bd00120aec1c3850501fe23d21f1c65b05150aee10b82ba80d71ab4009858d00d50d6e397835b16962f4219cc339087652a473c43d397122e345cb8d8317290e1e1c38e2687a3198433588fc870f1f248f6842f23c504b61f6812c86d739948eb843123910d4e1d88415153d01ee2a885b70c724762012c02500f634420f9c8bf03e50a563f48b5706a60d5c5a441f39a3a33a4a8a8d4682c718e42db9135052a310203dc3c3078e3382012c3c5078e3302009c00900f60094009924d02c60bdc6928227045a1d341b583450692035c1a6825f03e60e1c510893f243a267a1c3d24d045e2064a6c82b7142107ce17b8227045a34943a692771b82050c11784fb0b0e19844748d6282c701ec009924d044e004c0b1898712ee28944948da30afa27e20b1c00900f6004c0f984fb0d320b0c907816286cb095c22c41f3801208bc0608365144224fc4cf892903e60b24581858113910d9640c94d914fd0ade57686ee82c703041c189a080270094004821f044e08b40b1801311e20bdc692836b0e9a34e493b834506920d3437186b7056e196c42f42b797720d92139c2731281004e0b187b5044e058c00982b686cb1bc405342b7801203040ae836501820c8c15b827312f6238ca5d8a12856f26844a094cd143d029ea6185c9140d004e1168025028600b43a6816300f6089c10f800907a20adc06080a706ca030410b83d30b02004c2c9928f1342530c4a083871445004e08c82170182) (q (ReplayFast.packedGroup 6 0x44a48a982551986040c0d781610aa610621bac375085610e4705441991ea1062192c69904aa16241924419936e26944d594491351105e1068009047105a60b49268852f0b2414b426b927e09ac4c344158b06321a208c0e31b950ffe30d90a087e303a41538e7087cb10cc32243e3894a11f495843d7885223521e9c0f1255a1074147847b1aad0f463cb88fe87974b543c58543095e204c3f543b3808201ccab780e7210d0ebe2918210874f072c0e6947c8747281c4b683571329059e0b388fa871753244f0438788362f3447a4375a17210cc704435b887610bc72d4353a4da307a1a7c0c501860dcc4f84349935626dc59989a6868703148e042f19b3a0bc421885fc8673108c21080c708210c9e4db8a19080a27b2191c63312450c5625b8686861b186c5c543098066007c11c42fba1de12bc87b42f5923226ec4dc94c712910bc66c990291b263b247a5426394b2098c54042e38be251e216dcf3f000d02b649f89c9028a367c0568e3912510afe6198288857b0ce461f42bb89722b3a15bc88b13590a7e2cf86c32a1e443c378427d8b9e171ca6894c284cb0bd4132402984fa00a2143c0d501ae1a22141c0e10abd0a06184860e83e323cc1418a5682bb07c40ae424781321174794422f9382274c1e189ac82c7347c0b1422d9c864a72113c00927d1087e07788ce84370b84617421583661bfa0fbd58d157d07ce19b8ffd0d3107be0728e06834b17e462f865e83470f941ea88f282bb07dc13b415b85f21fcc2028858829714cc5d6413f81862eaa09ec5bd08a604a209cc5230429048eac580ca823327e422e89c8819719e433b80da8173014c14f406980d22e943638bc280d31b243658d4280270414282400d8cda223a004c00d19aa00242c180b9024e032c036801300d223c417b800d017204fc09c8beb0a6e2ce205cc013001a1b4403482f711e2349410f82270ce2093493b800902ee15a44558167157e0aea004c0cb00d2004c0068227001219a45f0834d144207bc4cf406980260574034858f0196004c00680b913b608bc507867103e60f244e440b98b1a01a600480cb0346161c009800d0afa032c1178585141e19c450e85eb0d4a0a02009c013064e21f40064013844e004c08c800d024616042c5858f05ee02e415b82f711e2349410f825500d22bca091c1230b1e004a091c2270026161c00480cb127e24a44cf8a21012e281208cc0130b1e002400980cb0b0e068a036c14b13b5019e5bd8b8e802704f4009822f00ce032c15e40678b1a04f4009813d10fa019c2be8009019604f40ad822704363492033c2bf027a21f40658119048e1644036815b05ee04f46928e9704be087c1138067045a08bc004874d068a0d340d28123277506960d28acd243a288208cc24702b604f410f82f7044e3494033822d1d2e1d340a1834502322422036c15b027a3494093822f019601b4123c0cb027a056c1138009048e3492036c02500da0a1c68842bf827a004a0adc13d02b6004a012c0250fb50a1e30886a10bd214b468b426389ae134c532421b824e086a0adccd502b6032c2bf828682b704f443e80cb045e098c113815a857b33542344263827a21f405cc22f019602e413142b7912e019a131ca21075e285a0eacec31e8e001a09ec0cb064e08bc234858d044e08bc0ea8327019600341318663027a0bdc93b8161064e032c2bf89c913d627e45b38a1c84c7032c193822f03aa002400682630afa068a131c66304c50a562fe84331b3906960d28c5683ab0c9c06581d5050f08bc2344247824e161410dc99f127e27244948531140907562c2822f00120c9c0658a3b03aa288419380cb2ace285a0eac1fd03aa33b45658a9910ba026477141a3933e281449481a3251507bea05893e83ab267c49f9587244d06966268c51183a23e46144187830e07440e986fa8347261c1a78976826f18a412340cb845e032a096cedf1df236bc7768eb923c23c3a091c2570246376c6e085890cca1a5c635412384ae0024091803b08b1048e2aa8aa10b12334c6e088fa819700340538b0714f102e6331800c814f19a4644400d8012004c193800d057d01ee1d388091091003600680090349019e585806910190036113800905ee00343358aeb00ce45d2036ca2b11d6356a034c0d5050e2042033c661001b08bc0048013001a04da031d3c5260a07541a2400d8012004c1938c7d057a004c17b8009001a0c9c1a1825f18fa068a006c227001a1634009800d064e01b40098259043e01a4033807b014e11544748a5f00c5029e03d8067001a01a420b84190b0611c4031407b8b1e0032034c00d0b1a004c193800d00da04b4116800d0012004c193806711e2087c2c7858305ee09642ff8cb3098a3d9433a80a7068a23cc0b0817504360e8c0348bb900f6459c4658b7e814f01e41bd400d844e00240098327001a030416d80ca801b00342ff800911e20bdc10f822d070a161435a86b70afe2ee437680a6801b00240098327057e004c1938009017207bc14a85dd0012004c193825905ee23c405c81ef00ce0adc0918453077a15f44be800c8247105c19081230ad10ade1a2834d12fa032a14ac00900260c9c12c82f7045a23c405c81ef00ce32cc27e887910220bdc478800900260c9c09682590bfe08b405c81ef00ce32cc27e824d10f2131451d8d530bc2) (ReplayFast.packedGroup 6 0xeac9a08df70aba365c9df85a88a5b1e9c295c4e50a3d14860e184d28a0f1a3487c446981ee03cc12e4003820a43cc87b84a9000611a487883b10a0e3b9407980f71c364384152851b21ae1e9c6fb931b092a1482283d0f7000611a487883b10a0e386c07e90e1054a435c6fb865b0b02337a28fd31b1aa9141e08290f30952139406e80c70a3e1c643d585068a4f0644819451f89ca3552234c10521e612a4272851f0f4e1e9498d87990e3a149c87080f701fa11a4772452789ca041487982a9054a43ac86b85271dca14ac8768d551c6e386a295c8ff1a4e15742b0818d027640ca293c4e501e6359470d4521aade43b228fc4e5020a43cc06e84d908fe3b9407b81ef21c1000e08290f321ee12a4272800b1dca03cc07b80f521c207bc70d9081020a43cc27280dd000514769e290328007017c3d387a32636009c00180728a37139408281ef21e5002e08290f321ee12a427280dd018e020c0058fcb00c2070c3db87a30a0f136424190ed09fb41c487a400b820a43cc87b84a909ca037406380c5017e002c84080fb11de386c870803d00e61c643d581ef912a43e203ece1b007a041487984a909ca55aa005c083020a43cc87b84a909ca031427e8797004e017c000800b1c3603f4870807d21e211fc0f78463051e0a44325917521ad01f602f8e1b00fa1d6a27ec4e5020a43cc06e870f0f461364241847f21da43c43ad84412a56386a272c4e521e913de0308fca89d73d9c08a90f089cb041487980c709ca43e421a907121d913a60ca92c3215d139608290f321de10bc87c44e3a6aa13860d981b509a740cc264d3c51f95124e70d90ef08df10cc87c446d887243e208ac18d032240cc08a88d8820b03fc082825c88d706e40db90f7116643aa234cd551c35119e4e881e312351166367855682471a1c0918682819f155c0678eb512c509fe1a686fb0b26172c1c08692801f45dc13f86b1001d1156073937288372ba420d443d801207e60fc84550d3216242c2814504aa3e020fcc1f90b0e10f42c2845900b6141a22cc43d083511562c2858903f209c613889a488a30954374443d84ae1a621b2ca41025e2e520fcc5890b0a161c2f293bb056a3efc1b2805b028a095c22b84c1075228c44148cab044209540fc91b30392072c6308883231235846eb436586ca4eea212c4ff1451105e4e58a2309aa281a163c579290d098639084ad011203847e1872d03ce0984163829287e712d45d143e58d5e1ac409243798a7a300a1aec95306ba25621a5c95312aa18bc4ac43458a660fca192c48719f10afe2ae85b6844b064478341a9886237ea0bec091167e05f423b8471018e035c13b417d82fa1a642b981a88437042c2d141a983522cfc35785f915a20e3a0d4c17d28a62cfc25e8583035215b430b805b110602e416182bf012231b42b882551a1a072408983791d820e0c5268a531666293a108c2fd0695082e48f891d166624aa0d4c4bd28ba185c2be934082fb02442588a730bf24e149a083ab00b605f410881a9270a016c2fc820a84231d1c398420b84220bf4105421184421482105c20f154906a61a28a73270a11240be86e109624d042fc925700b60eac1de82bf0122082c108822114be147c2c18ca90e6237dc0d484ff0bf2495c9c283bd043602b4916896724f625a2108c3ab0bf202445cd822527f5082e539938509624d041a284ff0416160c570420b94e64e141a2832509624d040be85f900b60eac04882210a3e082c1088df71f664e14224844b087a345434b81e5a1fa39848e291d923b64b048b0417d868a29cc2fc9257270a0afc305820b044210f433084ff0892112c21383ab09624d04325809114be160c66d817d1612199c1f292f50da61b5434b81130d160e5c6fb80c11d8207921f2cd610da61f04374417d82fa199c5f3420b84161984608434594e64e1425893410bf20cce2bf875c84231ad4108812114bd0c961a3938483cb0c946d28f0b1dce3bd47778f130c360f9410381e511250c961928e5b1c76399470e8e2f0c361f0a192d26f0f020cca15fc6631a7505d60ba86170bf617e4595845282eb4e14a86408180ca0224255878e80f318bc1e740538b1e01360408417009a016c0118025041a014c27d916f0cc205da029c081082e015c02984190b06009419294290046198c026805b011e19840bb84c517ce05d403c81af1ffe0d140ee82ed0b9e0c1458f8b131a262cc20bbc8fb08a50556004832a81031624012860b084e0634106808f064a4e142fc8851021202047b284ff09d610f4224844b08320cb4a1481a302ee2f9c78b81b100f207645cd868b0cc6198436985450daa0afc32492091e5a3a3490d911b02aa405a15fc7bb0f724b2c0b6906d20f20f2c7db4081804a0c949c2820d011e02040d182be81030c940128663011e08349c288510bf2097c1a693a70cca1a6416180b90d2206bc5cd86b70dde0a4c4a040258b120c9404080250cc623da012c3250b1e0024040820d082e5224011804d0b1a198433180250aa20d2620d912911e90096004869f18f200945158ca0864b12241444081864a10645bc93850692095c0404349864a10645bc858f0b1a4e1432b83ef07521f2c33185890b06154c63f8348864b10642c483248833083415f4325864a105c0298057009a016c01184890b1a163c2c186630cc2))) (q (ReplayFast.packedGroup 6 0x3b942e180f724da43842ae838102de43ac0888214822b04540a7409b802243b42728105058e047c70d83b30e1e1e5c04d807d21e6030c090818525ee09d208ac01121da139408282c7023e386c1d9870f0f2e026c840807d21e6030c0c88115206643c409081850317157447f411f81360b1c840807d018603cc772811f032206548198f67100e05060258140823f0044876810521e603cc772809b00fa0b1c84083211a4e1c6c9e7811f1afe0cf41298fcb0fc240ca08fc10521e603cc772801121da349c390875701fa438403e82c721020c8406e93af21d5026e00890ed058e4204272810521e6026c819811f01fa03cc8708ee5008a120c2c788af21d60e641c082a91146301496784a721ea111c877411f813640cc0c6801121da01f416390810642139408290f301ba386c1d98041080e1c3c38a91df1dca4f3c3ab80f703d243842e1838124da43ac2ae8d7f02de04447e5409b831a0044876810521e6026c70d8407029d026e0c6801121da01f4163908106421ac4356810521e6037406180fd01e6438477280450906349c11f87210e461d5c3bb88af21d60e0415481eb05a2133c08f84f71489004603e82c72102139408290f301ba004470d80fd01e6013c8708ee521ea43fc22690ef00ca129c1a383b703de3d9c0d78043047e026c38d818b115e43aa1dbc2c72102004470d804f01e63b9487a8347089a139448b434780fa030c0c68191032a40cc7b387690a7a51ba190c1b7036a43ac10acd7f1f95004600890f4822b065408a41079af640ca008c2c721020c847e581b500de017c03e810521e6037487f90ef094e041c07b90e1042a4c6c6e590d704320d1c044808521e240cc0908010868f0d1c42090ea868f01bc163908121fe43bc08380f721c2041487984a700be22ec387821e864301f408e935c85ef21f42aa42c7864243b405f80c7018a1a7487080c30d1e3b9407d8e1b00fa1ab435984e5020a43cc17b847b08fe43c41d582c720660d1c93781931ece045c573434780fa031405f828f0522435c107805b05fa0a1217bc4e51aaa1c4438e803d00fa1ab435980dd018a02fc412809d051e0a4411f818d21ae40cc107805b044e0a140c982fd07b60bdc6d08f66864302fc06380c501861a3c77280fb1c3601f435686b309ca041487980dd09060c848198407104a064c1478f67022e015c5738227073a182ca58432181860314063868f1dca04148798483017e1a7487080fb1c36139411f882484eb157413a423f80fa1ac435686b3018a0a3c148823e84eb23fc878423f9c9e435a10fce1b042b13949b84149831a00240a441ef8012045c1bc4171894a43c2001c003020a43cc23f90f109060d1c8764115822a3d9a03ec07d21e9046e406903280fb000c08290f301ba046c8778065094e0854772807d01fa03ec870908102e243b4241804503de43ac87c868d07ae1e943cc871d047e157412941ef81f6420407e90e10106139408290f301ba0aa40db8507083905c603e844d01fa4384272810521e643e43468699136501f610a8ee5020a43cc08d90ef094e000c06380c5017e386c08390810d3a438403e82151c363b94272851f08f6000c10a8ee5020a43cc23f90f1090643b4a6080bf018e031408d90ef020e420434e90e109ca1e9c0b884d527b2198c1c689b282e30414879811b21de129c27281ee820f3b9470d803d020a43cc25384e501ba077429581070e3e1d243aa879b0f4e0b0c6aa870f043e43b40b884d90f0a11ec23f81e7a06654f487841718106041487984a700ca03742e1926d0aba08fc23f90f10af240cc0c881b303ce05c43db8351070508fe06e80c324e6027465c84ea843f3554388870b0e1e1e2c01e8483099a49cc94a886e842b139407980f51c3642049b8810521e6000c08d90ef01ea420407b90e1094e139406e80c70e2e1c643bb87ab042a137c2e1928121d61be4128421581ee4384082850721e5062e1a6838111760e6444f411b8236053e2348ee48237031c00190ff21da139408290f301ba046c870810101fa420470d852d029e53e466890f10dea20843459242829f43b408290f30906024c87c800309ca03740618321031643c425084a509b2170c58d926d10fa15742bb8bf320663334a308b85042a053c7e5418b8aea0edc2c3926c8237000c87f90ed020a43cc04980c721f20b0c346811b088e386c08385d924a616ac87894f90aea0c8208dc2410c4a227203ec4e5020a43cc06e90f91aaa1a349f840038006041487990f70b8a420407d810104b9000e87b800321de11a4772818b210203ec08d807d21e1046e07d8e1b007a041487984a909ca503c08090e101f6386c0418065020a43cc25484e501ba031c061847b090614cc87690d707560a94239864b02364c049b0935528d606fc7e593b92065046e14882a500ca09d41028a5f0a3e10440df81c32066046c7e5418b8106019408290f30952139406e81b90316087c3c7852b1c3603f428390e08317041487984a909ca14c470d80fd21c20aa415290eb21ae146c3d387a525f21e6438e823f21e20e9423f940910da11842a190330aba3f2c19f818a847f041487980dd018a196c299820d22ea08fc147833f0a4e0282299c47b090637dc1d590ec8a6306e408290f30952139406e80c70a561e9c3d884d908f611fc24190f121da) (q (ReplayFast.packedGroup 6 0x521ca38847b1dca039426c400b80160042089d23d1c35034623d849502e21362025c0df1aaa012c38a90f70eae034207bd0d717ea438202bc44100fd002e2c48005800a002c247805680b3355406f840280af001400584b10002142402b8ee500b206340c1842721ea352c70d926f051e1a5c870829100a6435a02bd1490009002e08f818b0226002c02b8142801703dc876811f0316002c70d804121e2060c213818d034e3b946aa80df0902100a0d3c18b0226047c0048cb683173f2c87890f501ee43b400281831a96110c70d90ef095636f40028183088643bc2558d4b1c3643e4030808901ee43b4213811f0a8643dc25a818b031a067c84082f727ad067e25a80410032018400080e7036a3eb49b4870f279e1edc45982a321d6036c1a881d327e640ca0c5c005096a060c22190ef095603dc8768d4b1c3601041d08089084e00040bc870f0f161e5ca968619116643ac3bf90811176438475b86970c960b4c284417980ee386a07bc0050306112487a4005800a43d205bc4c301b5012e077803d1aaa1c4438a871d0eae0274a01878508f6079a005c1130096002a03cc4bf07f6074c878818b0b7101167e78e1a800b43cc0c18427023e00040229081000a386c05b90ef00120514a88818d02263f2c03c90f70aaa21f42c185b680f303bc2e283cb0ea222d2002c059000a43b40c68407035a3b92002d08100b200147e5800901ed00160c1843f21de113470d80ef084e047c00285430aaa43dc43e88c50b6e15740da818d25a21d5caa0884520660dfc0bc9293018243aa02cc11f002101168798183084e047c000804521da0164226843f1c3643bc03c877f0286080c87b81091f96150c40a87ea80f343e400c90f31c3603ac877818d034e067c7729033007a35543878711279e1c7404e940308f643c41d59463046e0de407b81091f9606ec1e5816f2a6e43da022c183084e047c00081c51c3602dc87790f900120e7c2538145031a069c77280450906349c07a81490e3e0d843c38078838b047c000805f01d655bc38792d5279e07143bf814503fa07ec87b81b10392071c0e584a91f9640cc41f90eb02a6044491c8def06b226042ca8172838b06340d384071dc9064698d936921f1060e87a811f0aa5053e4e089c90c62270a0a4d2f90f4e095c87080f10d1a0f5a0a0d45f13bd047e29d90f4823b4eb46aa411b889e504a08bc1ab210104566cb8a62820b1a4412e410182be3f2a07dc2b5097a4bd207bc11306f103d6072881f013903ce21a90f8818b1c347e540a18952289c87b409f800211ec055825721f2438434683d3053a2cb204dc08521f2438434683d309b60aa415287a521d6435c965820d053a4fb4889408789061c9203ec0010e4e007c03f844721de019422790f3094e03bc87c8427006a00b4019805121da40cc7b3810d031e06cc87b85c5022a3b9403e92f321d501f6042834d059602c487090d705620a6cac488f3050901462268257166d00460048144801700240a340018002053a001d31b26e1000600890f700a2420408290f30b8a12a427280dd0106000c26c87a50f461ea438e87570016399c04e8001007a009c70d825721c20b14050400b80fa3d9c02890810016030c0c68191023501f608290f3002243dc02890810b8a12a427280dd0086065408a90ed00fa1fec04e407d8016041487980c708f611fc9a090f080a3004487b807d018e030c062868f02023b9487080511ece021c3a4809b051e0a4411f90d7206606fc10c8285032604349f6409b810e1c7c06180c5018e1a3c77280fb1c3600f4005810521e6037439e87c5013e43b4878847b2681021e06180c5018e1a3c77280fb0a56386a028c00b002243dc3ec9033037e01f410780c3018a031c3478ee5010603ec70d803d0202438408290f3002243dc25484e51aaa137438882a9054a1c7487590d705720cec142865b051e1f14878400b8aba002c043903300a23b940c98f6700ae01f42ae800b010e40cc0288ee503263d9c08b857f0291014603e855d010e15fc819800b031a03d4840818f1ece045c1888050810f002c0c6810521e6004487b84a900fa030c090833d030643ac1a081c521ae021c77280f301ee03d470d90e12102359c2e283810eae211a043c07d0016063409080c303060d0486b8087067a43ac6cb801121ee071404d8e1b01f642040ca81411ecd026e08290f3002243dc25484e5007a2402005c07d09ca026c772800b210203ec70d811f023a3f2c0f7954103d640ca0f7c51f0e9107ae08090e101f6386c272823f24dd047608e870c823f004487b81bf0a41002e04d8ee5020a43cc00890f7095201f427280dd0b8a06e400590eb1afe3f2c08a90ed023e169c3d9875903d1047e00890f7018e150c27e90ee822b120c3fd8d268017004487b81b9020a43cc2e2809b1dca03740f4801121ee06e408290f30b8a020c25484e501ba1d443ac87ad0f5616a494184d90dd61a2c23f8a9521e2196c6cb800b0f6e0194877409b820a43cc00890f7095201f406e80f301ee03d470d90e12102017c04d8d7f21d60e041548e670ea237bc28e409b820a43cc00890f701ea42042e280f301ba3f2c45a87552636087a008c07d09ca041487980dd058e4204190801121da047c70d83b300821c3c3888715279e1c743ab809b2066045469391df03d2) (ReplayFast.packedGroup 6 0x43e4032839f094e01840a482b1081e12f40ac809f21d64b5407290e101e21a341548779051e51a49959033031a06f404d40e58122000407d8a271f961fac87b409f873e00147b380470f061e8c1e7862f04ae0f5c07890e080c343d4000802b1dca012403f844721de129c032842708f630248198085013e06fc0dd818b21ed00ae02a90f5000a3d9c000802b2066064c008811b00c2109c3ad883c80c3000400290f500aa3d9c01590330326004408d8e1b21da011c048805924de11ec147816c8057015487690f5000a3d9c6fe8fcb021600ac87b806101ca43bc17d87eb0a861d0c3ca8ef702f310ac87c40e5926a43d2030d0f51bfa3f2c01590f7038600147b3810b00c2020c02a90ed008e000487980e5043e12a487784b90eb628c4213844705464aac0bc421f8852129c0e4c7eb0a8606a63a187951ded015687a80051ece0154772826121de06a4879801101ca06540c9908120661d1470d8a2d1bf61c3c6fe8fcb079600ac87b41a9a1ea0984258844904a5015602a8001092a02a425e858328e1041e2c480a881ef00147b381c9039e041c84040878866012e8a190ee802300147b38087002243d200ac7a70f7a1922008d0f301ca00147b3804304ea386c00890f1269a500a008c2751c36005487980e5000a3d9c021809304c243bc51681a900b21c3c388871925aa4f3c95c87ab0266012c840821f002243dc3f5810080230014072809304c243bc0d487190f56129c1d580910bb200441fd80f6843f098487784d504ce1722025d0f3000a3d9c00a83bd043e012c87b85c307f623ac6a8903284eb09d400a428580c200147b380430002027496784c705462e8c8754015a1e643b407990f321da101c70d80051ece010c87a80150a4a0a1487784470016154a142cd270e3e1e1c97c8483050a0e7c1b09255079d0ac60028f67010f042c08684d2802b349c38f873701ca010c0438015026503de2ae80f720650a16253828485371a041204285890610a407a427580020142133d283079604048404261887e1d6a11fc5e3047e4202129c48d028627ec840421f800a3d9c0ca85c5009503de0028f67032604343878711279e1c7407b816e82db00147b390330326386c01f805f021a021400090ed080e43cc87a84b1126a178c28490ef107a0e7c9378d550e1e1c449e786fd0e3a081407b816f02da157419682671572199c14290d681ef00147b38193000206fc0de90f721d612ec353869101ed08560028f67032a010c7e5810b036a013c10a87370266149410f847b24e61fbc38d85c30f2e43d42278551269632e48778873203d087e7e5804f036a00147b3923d21da12043f790f50b86113c107c001227a083a10ac04f000a3d9c0ca80e100021c7c3aa9273116a11ec24085c321da112c609820f983e45f2027c1b5000a3d9c0858061032a03840218089000242bc274873b25c249942e1871d25721d54939813308f6120429290ed009e112c1f78c1f073a43dc130870883d7124410f8ee50e3e1c8438e808301c21cdc9708757041e40cc45681ea841f03840028f67032a08fc2278ee91f2107ae0f581d30af20aca0f5d0ef00ca00147b3800121ee0bec0dc81e726aa2fe41518fcb039e2ab20a1d0ef0962000410a81431c36113c9f0850521ee07ac77285891bcd050e10a90ef000a3d9c03780e7046e1c3c38a8757028606340ca8ee52082336c2bc883d21ee07be1e584c8828712c4000823f0a121a5c235820f21c22ab40f78142847f170c2eb81e9037243da11bc0051ba23d9a10ac0051ece40cc086818f036608dc70d803f01ce08543aa875326364b2c039816f040620f210ad0ef046e386c07380051ece00fc81981b3031e12c422d800103d2170c2828427089201cc6bd90ed0e1e48843c592d5042a054c77b8fcb03ae0bea11bc4b10002113c41a421f800a3d9c23d8491043349cc772421583660004556820f856a0b0487081ef21d5080e2ae923a83df03b49d741eb8b8607ac84085e321e907ae04184af00ca00147b38001037203840ca937303d20a8c3aa8aad25c2073c7e5854317f1079e2a184c880af000404785f521ee00147b38aaf096e420443880ed037240cc0c7856103d2546c6a8400b8002002c0f3804f00ad079e00583a90b8643cc0028f671c3600fc07581eb24d2035c25190f908764f9c0f341eb887e43d20f3c0190002225427790e0838b00147b381d7039a074c7e590812066063c45a400b8b8643cc0028f6721da43d400581b1038a386cab780eb0e2a1d5c0f384a921ee17640e990812066063c0f441e7a1f243cc70d956f0e321eac2e184372562225423d848321c202e477241c581ae0004534400ba1ea43b42e190f30016176487b84a9004e386c223855710e60ce2013c0012ade05c438c90f10f560244a7c92b108f621e4a86400ba1ea43b42e190f3000a3d9c000908101de071470d805f2ade05c4387871521e24b543ab809109721d6c06d854f05464bc47e590af116a063c819800b21ee009c8618816838b0014223875b038a3f2c0c193c5097e01f20e2d0ed21e643c423e84a5011203bc2e180051ece000403081b50fde3b940458d85031a4dcc15189bc834f51ec772418baa3e3f2a0c1c4470e9505c6ab78aab07c5002e25f94f90eca15e433885c0800b00142c2800a8287074487540118976))))) (q (q (q (ReplayFast.packedGroup 6 0x4384152805721ae0a74012932a819700147b3810b004e43c42568427088a07248774057804e43c400082a9054a43ac86b8057096e170c28580c5889e43d2043d2650e2a08da025c04b247a386c04390f880970314819808d0096073c089802721e2002c0028f670002017c01f80e700e61c3c0ab82a3096e036a025c00b000a3d9c7e5923d1c3600fc07380730e1e0f2c02540c58016009c87880051ece15846bd8112816f01e4772400b801643d2050c18d01a2418a03cc48111d90186abb935480a34a0445d87708017018487b800b21de01440bc90ec80a343dc0008061001643bc028846f1c35018687b8061000a3d9c00080790142386c01f80e700e61c4438e80b7096a175c282847b0936086205bc0051ece43dc0508e1b007e039c039870f279e4b5401390f1001643bc2558065011202c477280c51f96042c0da81510f6e02dc0e981d9206643ac1ac875e818b43dc0588ee5001643bc0028f670142386c01f80e700e61c3c0eb80b70366147205bc08b004e43c42558065011200043db82a3016d02c60028f67032a0042050c00100a201e603080b1014201e4076823d21c101e605084b5004e43c400590ef09560e9403090ed016201e43a9873b000a3d9c0328089000213849aa82a3018a3f2c08581510196022c06d83f303a643ac81983552631032e00080a1096a00147b390ed008e009c878800b21de12ac1d28061016201e438880731c36019404484e126aa0a8c0628fcb0a0a11ec7728195042a163c4138284818b075c97540a1804e43c400590ef09560e9403090ed016201e43d280a1081e019404490f301de11f441084e30d1618640028f67008e009c87882a309861a0c343864b0252182ca3b40b1a1da018401390f1001643bc25580051ece170c2eb90f301de11f40b884d91c361e9438e9273034d0286030802721e2002c87783a509561e3497c87a700f2170c2eb90f301de11f426c40798e161e640028f67008e009c8788001013e43cc25a850508f601e4230409f8e161e6423e88ff00f30f3c2ae860b025216da030c07900c200147b3807921da011c213802721e2002c87783a50956170c2eb854f21e603bc23e84d90f4e4be43c390f906c20f3c30c860b0b0e053a03cc427004e43c400590ef095601940028f670002112422690f31c3643e4077803f00e60064022870f0e924b542fa90eb036e22e486b801b03a6075c8198fcb021a063c3af8fad244a0542030c427004e43c400590ef0956019404480051ece00048768061096a113c70d90f901ce4da400c870f08d61edc15180db03a6075c8198fcb031e067a030c00b21da009c87890f308fa03bc21390ef21f2114c030903303a601e41eb87a50f32026e47f80918aba4d7a03cc01900021a345ba90e080c3009c87890f3000a3d9c030818f0366043423e8047074a019404487a70f4a4be439b87870e0a4b2ca04836102620f3c17985ed02de145ca7d4061804e43c4122805584ae4382005c02721e202240028f67000243fc8768047074200ac87980ef094a11f40058427088e386c87c81712ade170c3878719279e1e5c3d5846300f20914325903321c2326408681b30ebe4dac73a826d21ad002e000802b00aa16140054055848221cc2ac402b897e175c22185050a16160414d4027800a3d9c87a802b2102009c7728195002224d40138ee5005642040028f67032a004402a90ed008e43d40a1847b03d6386c41e8058804f125c25e802700c243cc015908121ea00147b3809b012243bc671875b28ca157422390331af6386a048c02721ea17440488e1b1bce063403090f3094e0194013802b210203bc0028f6707f640cc08685830b7211d40ec90eb0162196c86b409180c243cc02a90ed004e164c0159081000a3d9c22d956f0e1e1e2c9e784cd0122170c1fd9033021a06cc0c7921f02dd024603090f300aa43b4ab787150eae129c0328027005642040778091000a3d9c00081c501b60a8c04f90330af217040658474813f02140d9818f08a9009e015908100c243cc077805521da00147b3800121ee12a40dc85c5013e07a40f6818d031e0dfc6f380a92066386c01184372ade11c4387855d0f5a16a4375802703de43ba013d0f300aa43b42bf800b004e07440bf807b21d5027e02a90ed21ea1d5498d956f1c36027c53890ee813f1d4404d805521da1d5498d956f1c364be487b802b210243d400284cd03ce0f2c03ec07d1f95026e02a90ed084e10a43ad90ee80c300ac84090f5126a050a015d0f5000200ac7728061096212442f185090136035424884b1012209dc0d58d0f08e5026e87a8061096200ac772849113f6109c46f90ef00aa43b404880051ece00042798a3925ea43dc17d90331f96150c08681a90fd5018602a90ed0122000487980611c36017c075956f0e1e4f3c04d809f21de12e41d890f902be3f2c05080db09e628c40d881cb21ee40cca1f90eb095237bc6cb83590cb605cc2ae8478814302448798061013e43bc25c815f1f9601548768e1b2ade4c6c06a90f31c3603ac02f8001020a43ac0e0825d01421a8c45c90d6813f040425390f50136015487680611c3655bc38792d5263603ac02f80010fd643dc2ec83fb09e640cc151808503761e3a04dc0051ece042408580c480c300ac772805521da43d40488001009201fc213844721de) (ReplayFast.packedGroup 6 0x3f2c01280170a8643dc87a877f031a045c0008ee50236004200bc025002e00147b38fcb0216009c87890ef074a12ac032800b210202240239409008a1cec3cc871d1972118c2ae864b003643dc2b09033009206340d08ee50086027407180a30e024384147820504d24f0c86b4049801642040e38427030a007c933401ba1de009c87883a509563f2c00b80470826011439d879908c617bc3258cb90aba1d043be871d25961864012800b210200040e6801b21ae0154027805721d601248198185152e36da024c2ad06fe18640059081000a3d9c0dd832f24ba4f6c1af86c91dca1bac30e8049162a0efc1fe405789861be46794055801642040e680010036435c0028f670216063402b90332086015487581f51ff1015e0c6800b210200147b3808d0342289c77290e10086038c04e4055801642040e680010036435c0028f6702164c5c821832d21d60b049c9404f801642040e6800103fe176487a404b867e2aea022d0ef1f9600147b3810b00020112023c0051ece042c000879124ca01163f581532ae243dc81990eb011a17d2012cfcb21de009c87880051ece386c01f802509260114a044025808e386c00b8fcb21de150c87b90f508de002c84085d9039a00147b3803f004e43c4877802521e603ac039870f0f2e024465c4025a1de002c840802721e20c74012855d093632e4772851f0f35011e0028f671c3600fc00b8fcb0216009c87890ef0956002c84090ed107a072487b90f50bb2011c879831d0aba32e43cd931b00ed011e0059081039a009c878956f0e1e1e5c04d4025801642042ec81cd000212d428a850921f200645144017800a3d9c7e5810b004e43c487784ab0016420423d801721e6009487684811dca023c41e81c921ee12d42ed841524a501163c8879524ca1c640598bf8804b3f2c00b90f308f643bc0128ee5001642040228e1b0e8a43d2022d0f5004e43c400590810892178c107846f0239009600b90f3001642040d58cda802f11ec01390f10016420423f847d1dca43b40d58c1680170114876802500162f8c012801701623b94877804728f628b2023c02721e20e9498d92f9002e43cc07780051ece10340278c551c35002e00b80b11dca0114876800b21e6171407781b900021d540f4818d093d0116012801701623b9400590f30b8a009c87884ad037200147b383a108fa05c470d80f30012011c07784d90f4e1ea43c38757079a07a4097818d1b0a2bd2012c00b002e43cc2e2802721e20114877802521da05c470d844721e90116213804521da009601290f4808b009c87883a50016005c87985c501de12b423e817109b2386c3d3804f25f21032012c427002e02c4772800b21e6171407781b90002113402287550f4e02840f44017801606e401390f1000a3d9c02590ed008e005c87a8025084e113c2218e1b21de039c039931b0101009687a8017009643b400581b9004e43c40028f6700aa009402b8ee501c2120493980610e3e1c6c38e859525c2055c03c90af00be43bc7e58e1b0966073c0c14057a1ea012c04390ef00ae39ac41e4057802e00147b3804b21da011c00581b9004e43c402b808125f24c6c05b4025804a005c01390f1009643b41d080051ece011c00584ad037202d4772808721de015c040807925f24c6c3cc8461078602de0399409009e386a043c001010d02d61d0848124e61bcc2304087a2d6008c24e807d820e44f203cc017004e43c400584ad03720224032805726a90156012802721e2012c87683a1001600147b390330ac235443a787a110da12041e18ee51af651ec70d4025800a3d9c02590ed008e002c01390f100aa40cc086818f0ac20094099406189021fba02ad0f50bba43d400b802721e2012c87683a1000a3d9c023800b095a06e4044800100aa140c285847b096643bc03280570f1e4d543c3871d079a49cc41e8e6b1dc9015e87a80e101ce3b947358e1a80ab012c876802721e200147b38055039e21547e5810b00f212747724055802e012c876802721e2002c25681b90112015402b807d010e018470d805f03221e3a030c0611dca023e73590f4810f03b40ef81e121c20b94611407d80aa012c02b891a80c3005c02590ed004e43c400584ad037202240028f6701c2065424087cd00c1015e876802721e200147b380010afe06142c5801f021202a405b405580ae163402a4057802e00147b3804b21da011c01390f1001612b40dc80891c36039c9b54055a1ea012c876802721e201542738e6b1dca12044dc40558002479a012ce3d1aa1005e00b8e1b004a0314000804f154e43ba027c00b0b2600140f3854300fa43d200bc0b5000a3d9c02590ed008e002c043842700e61c3c02a90ef07963f2c027805721f2438400c8016810f012c876846d009643d405a80051ece43b4023800b000201cc38a8757010e43bc259808f047e16140c6800904e1023e5ec8504810f00147b38047016a01cc38782a3004e43c425680011e660f2c30c8fcb009e438402b84b70d2e0c54091812880af009c87881cf285a03da012c0b5009643b40128e1b00ae11b44d34057800a3d9c02590ed008e009c878800b095a109c039870f0f163bdc8778055888643d2012c0251f960154027c00105520a9487590d7011e132a012c02721e2012c87680051ece002c85780871c36013c77280cb04ae)) (q (ReplayFast.packedGroup 6 0x17ec6364057a39a458473091c521fa12ac1f8404d809a382c0768e3e809b03a40739094802b005403680d10b0a01b405980150b0e328c067804d195a03ac072809d0daa026c02b860b0d16002405880db01de190c3dc878b019610cc6e38dcd24ea36d2077c4050195036e4d384331b8e36ec30d80da819f005403680d11946005403680b30136161c0268cad019e0344072809d134e10cc0a089e50c36388a067c09d01de101400a806d01a2002406740ef802a00242c482708197032c4d789071361039604e8587009a02cc656806d002a015c068858501d6039407880cb01de484a078c405142627cc4e193b708ba03be2a1901081d749e439340e58282279448389e681c709c44488405177d02762c3804d016632b404e806d002a0344a0d91ff01c63e740a0858500120ef42c4933d05ea117493d89ce81a3161c068409d80da161c00a809d01a31d9c2a58ada813b01b4059809b002a015c2c3809d009a506c071858501a249e400480e50bca2f7c8ad86e109da162424f86ad04e2027c14a882d0311039600a941b01ca09543b640e58136161c02680b3195a01b400a86e92332032c2ee853481c70024058c5890161034604d80152836161c02680b3195a3e546e280cb087603447cc40db9a8234a422e8cc881a317747cb40cf8b122242065c9a9136211744d140b79dc202dc76c40c59b72039c06f8ee1016f150c75840b380da185c35486e10bba02ca05ac94b2612259a059c06d002a185c004927d009a161c1dc90212836026c34c85890b7a02e40a2827106ee268a036c0090b1231f42c28d9f00d902c62c28144815b046450e40a794ee28cc53d8afb1481028e82b82252155026e0b2801580ae027427d843d0a9e16242c284270c161a2c0048cab028a02441958f831efe3e147ab928317e60052048c00900fb31f46cf4057809a0024110805727762f6c26182b522de01f4344902115b208c41ea80a30192074c0ec821118fa34144ad407d80ae4eec16182b5098631c404e85850012161c0268b450cd216cc5148c6f011a007401680310116051c20581af0496095480d809121f1015e02b82550b0e01345a285d1014e1624115866f22b616cc34c86511ffa026a02bc221009a161c0538589045645bc2d885b30cde31bc334809d147602b434c850100ae16bc03e40ad8b0e01345a285d1014e16241158a3b0b6216cc8ad809b0ae1029e2e8804d0146029c47b8767050d029e05180a70159028e05180cd0b8102b60268286814f2b4c2c3822b0ba200243b38c7d0b0a02b2051cad3272e14ba050c36515bd02762ef85d50bc210f204dcc7d010f0064425883b120a233412388e6809b161c32b809b009a562c34c850104ee057404393bb0b0a08ac685409b809a562c34c850104ee06c42fc86172776198433284230b1215f42c285dd0bc2174c24f8cfb0136027400488230c8e027e48993091221027612c824d0bf2185c93c81a50cc652940c4813b04260024411812d114e020c64e8271101e07946e983571d2a2fba04dc04d277617e430b858524f24aa42be81a519f61a642ee85890cc6199c33086e90136062410986d31c9d026e02686990a0217742fc86652776185c2c4849f0bc21614330842300fe41a44308e53236646742198916811f2724a938928809b17e402686170afa33ea026d58b0cca15c433086650bf2185c18b865f0532013412b80b90496506434b86630586002412a808f249a16140a280010122367c907880e8123001c7c283911efa0c347bd408f8cca17e430b83170a6a030c33285f90c2e0c5c331958b011e1ba40fc85f503ae1614067408f809a17e430b860b0d16023c36a854b104609c40038f850f020e42047c5f90c2e016cac585571a5a0bf40a5408786ce0e5a03ed18d20ae42ac8979159198a3c1a03cc20d22dd014604484ab00a101de15690e280cb10d46e14061a8f641840d7405586d60d6c8e184331cbd013e4ac80498092029c4ad4049809e52fc366929f0091013e053895b0b0e0b94024c951128a163c1924047a76624b2022c3571285006e1bf894b0ce2006c4ab8ad7128d006e4a2922315b2006c4a6402b8d32095c30b8cd3076a05da013c94d004e430c4ad4027929a006c012c94d12a22ccc4ae401b92a233e44a5848715de254447585952442171c23e80178b1e2522008c037004608e2005d5532319001606481d307ca00e2000d0f5003600147b380171c3600fc008800b2102009c87880890002110c21f90f321f243b4ab7817100321c3c38c87970f56223447f82450c9615748708c9921f613040ac90f721d6166c08a401b8022000402290f30036009487b802b21e9006e00d90ed002e11b470d4025800a3d9c00b8e1b007e01dc4d3802721e212b4012801b21da0e840028f67002e386c01f870f0e221e5c38583cf08c2182c2d2898a804b01148798011004a49a4011801b21da009c878800108f6120403e8ee4808b009c878801b21da0e840028f67002e386c01f80eb086e55bc0b8847d29621c3c38885c30c161e5c04f812911fe321487b4025803643b400b8e1b0022009c87884b3097e43cc87b84372ade05c44d3870f0b2a0f4200dcbe30021005e87a801721e600440059081004e111c3a2947b21da2cbc25080f31345005e000811b21e90046005908102be43bc00590810002) (q (ReplayFast.packedGroup 6 0xf0405d81311cea0bcc18240bb82560ef4085800912ae198c9c28d3e812704cc09a810f060900f60dc819501c2374438a875703d217143e7804300e20dfc1478093007a02ec01d9159086610e48a791432299024e0218195037201c41c1825502a606e40ca80e11ba21c543ab81e90b8a170c388871d24e611ec38792d5008601c41bf931b01260774093814d02b212bc2ce84ad215e05440a793c51fbe3f747ed844307ee140a0acd2d500be090c45c83552072086c9e28fd282a7020c0dc819501c2374438a875703d21c3c9e7804300e21d7c6a883510b2e4daa0a8c1af299105360ca814d0f9d053e9e28fe0829b097c14940bb807a06e40ca80e11ba21c543ab81e90f9e010c038814d051e3744162814f01761c3c3cb80e1008605441c182af055a000488f880b0c96196c55a9151229e219c1d2859508c905461bf828f0075053e1bf803b22a90536041803d037206540708dd10e2a1d5c0f487110e3a49cc23d870f25aa010c038837f0f9e0a3c02f809326d6055c257859d0b2e42bc62c814d233a46941d8803b1bee34f20a6c14d1fce110c06d414d934e110c9e2904c807b020c0dc819501c2374438a875703d21c3c9e792d50f9e010c038814d02a200f49b5855d0b3a3164857814e82a30b141c1835506a24e0c3af814f9fd64f14828414d9ba21c4438e9273032a1f3c0dc804300e20dfc14780930b260774213814f05460b148488383029a0abc15680c7000244ac17586651015053e0418dd10e1e017c070804303724dac0ab84af23461d6c8cd414d884e01bc15782ad000244ac405865b165e4fbc29a403d810606e402f803d1aaa11ec38781570f6e468c2578ce32335052e00b8b99022d05268da861b233d051e2c18c2e8287005c99280e88253002409480168283002409dd49b002d04a6984897682470884115828b062628ec09385f108ee31f41858957160228cc5938ae519022a7208ec34901b502266348c8f195e515464b408381121b6c041408981061af435f8876810b15b40ce4083825202240418085023a20c441b92211055047609187e3010a066440140858b0a0024094811d0fa1020e0138123010a020c0a0813b0afe45ec452413b8282066409d414182521f4209dc57d1005048e091813b0afa48d43fe413b824604ec999854b0fe104ee0918085011215f42c288e5217e234a094c5890247048c40180850ffa4d2c3fb41238012048c2c187d0824715fc08ec0170fe20214041917a823717e430b8419198e066c199411985ca046408d869914fa0d9c8fe810303f61e7416b411ba3fa1784a29411985ca56046464117860a005a014c029091104561c994670735044e3668166821b0cbc074410b80122c62084c69115c5041e1d3950a820b1b345b24101921e24cc0f1893c816f02dc7de82912116423c2a18fba81f7119c4c740f7aaf61842079c5810b6d03c626b80da81df135413f838280cf4eec27d924d15b2153c12d8067087903a600480172612257a072c00901bf4c2400b40db8012005c984896280b3515c2138162808f0dd4023403d807a0162068c3ad068901a635d8068819f007c25b82e128a209ec0a68b40816714e41f640b19f4e10dc7c940ad883e4f7456e409d8d9e1b8c3b3902117a610fc1d48b5880570f7ca5984f10055026e6d3842b1b51023e0478a8f1505023e3198637150d013e06f922f1bf5012601e80411e31011e86290bd085a3852022c04518fa15340238a1d0a9227ac5028b330cc62892023c54d18fa15244f58a050b1615fc32589f9015a4882022cc7d0a9a15245028a2113d615fc4fc8595109a162c4e440278012005a00dca1d011e02b41358ef0802f005c01294f72542256a00bc025002e013c00d895b01361b7200dc01b004a251400b915b0a9e163c04e401b8036161c00b401b928e009400b804f0b1e02ca00bc025004e254ca7b895b254225140228959002e0d2c31e801b2446251a022c025004e254ca7b895b01620112013c049004a009c4ac866912aa011c898895a8093011c5f9895a808f00940138959002a01163318048804f009434594f712b61b34013822d0a1a01144a38503026e2534a0d935312a9011611680ca804f2524a7b895b008a009443e8329004e2512022c02522b61b342a58a671296251c74c894c804b03944ae80ef129200944a994f712b6033c022402581a20094072895901de252446b8946804b03a406880e512b200942a79333128a08ac02340d1845603a40728959125a036c4a3863701a1036e072895901b62514164895d1516250a06dc95d01d6036a077c0ef12b903964ae80e501df161c06d40e592ba039406780da81d7153c99940e9a9ee256a072c01501b50126012895712a201244a480e5129e51544a640e58b060274950894481b72544599894c81a3032c4aa404592b2254426a860b06ba2554068902b008a2512068c94d0d861baca8c86f0819f254c4a4894d0b0a54544a540b1a54202c2065c6cf204217dc1268872802f53dc4ad92a1002e161c0584017a9ee256c36686e10196254433e8016819753dc4ad89450166251c2a6802681672544488948f128902c60588955128a206c00dc01b0cd22562058c0b3128e29b405840b3969a2522058d3f912b5027619289508137190431a863b128e2554a598952802b15f400a406d8c2e) (ReplayFast.packedGroup 6 0x6945bc402d801a0954016405597720af2024c3f900a900b61fc8221001a005437186e90d5234ac30b8257009200b402b4055810600ec02a408391a2020a036c01500a6082424440578aa61c9c2248c610811012600686e30d521ba4a3e809d05ca0b0c11580150a9a2b0c2bf80db17720c9ca4c94930b1a25944898b03125d00b601686e30d52185c0068d2b0d5a1aaca3e822105b2027412482e705ca0024161822b002a015c213802b015605f4024806d0346051404693c510c2082a046c12502c202d45dc89d7119625aa036c00d04ae51f417286d5002a182c345809a809300b42c1804919ea082c0608b0304e5015e3748051802a154a006c69900a200342278302801b01440068699088612dc8a1902101590036028869910d63294194800d167e015c0468b2b0cc601b2046c051001a015c00a8bd880db00546618b4302f9015e34c9391089205d2006c86b194a0ca434c84b704561b5400a860b0d16015c9c2800d084e4e447b2806d16f2160c0468cf3013703045dc8082811b08ac009406d90d608ac036801381ca004a036c86b194a015c9c2869900a20034213854d04564e447b284b719e60f74036828725e2185c3578009028a1ac4092808d002a0ca434c84c504fa0e8a046c009002a1b54305868b0106005c9928bb9030203a2006c86b00ae4e14028822b002a154c0068c2d0113162c661405780a21a64224822b002a329436f8057198e154c2c580ae80af014434c8449096e08ac00a805706861a2403cc00d0aa5015e0288699089200541f3855280a31a643b386e10d52185c2dd86e904b2456c03c828725e2557400a8c2d2666080444084b719e608ac389824d0daa182c345812d00ae09e404484270f0239147088e7f00a239da044c76722b601e400a8c2d0d321b8435486170932330a03cc0790dc21aa434c87670c2e16ec8ad86e904b20054044857f18fd022603c86e10d521a643b386170b760ef4374915b04b2002400a8dd3002e02d45dc85832922082a03cc07901b5021e2c7814480f3199c8ad876707ba08c43749333001208ac9c8822d1d26189c03c817b010e0514029830e810f1b8435686ab024a4bcc58440839e22398c3c091dc80f308ac10b817d198d015e02b91da80d32744a4e933880bb0e3c59f857a80930604603403d8b56392200dc3290231004e009887d22b6003400a85531876179c015866312e624bc00d848902d603a200dc00922b6154cac18145181637a2009c66318fa002400a800d142e03945ca8adf178e17bc0348ba50a224a549e480a109122d4a006c58b0cc6002400a800d007a004c00d866d2ac634b4239805d003a00b4064820128fe012202ec05d0026006c2c586630afe1a647b292570ef6558c01e800d002a16340fe8a29220234b447d92570bce0f8400482310c4e04ac0c38cf70a76048c3b9824f023e31f40538a17032e0ffc051401b8afe005400986990b160d4c66180ff018602fc02e8d2d007a198c006823104420e1403c86b50c2a006c2ac838680f30bf443f40139a5a004c88083e111f61a5c66940138afe163403c858b002a19b400986690cc600f400d8559083603f4830401b934e430c00d40798afe162c00a866d002600f434586631a5a11cc934808300f20cdc043801b0b1619b400a801304ae14d2043cbf304ae14d48d091af1f0a3c1ca0a91a9094e390423f80f48093022c2bf8c7d0091020e00a805d0cda0034084858d10a501e6006803d02a9012604681af010d00f62c6805d0dc221f4334929d2836162c331800d002a15fc29c853b00f2328c12c8a3b0266330c06180dd24da27c4979808903fa036c023810103720e2c04d8c1b1e6e04c460c8049007a020c2008f228267095443e412b94ba32c451440af87d634b400a8c3d04aa2be417e409b813612bc219842b1c3e38c430d831e813702bc0958291013610e478a412ba2ca10e471f40af9c6610e489c408983fa036c6fa8047020202248a08f21052245c2044c433085639ba02ec6d10cc61aa492b8ac31a5a185c21083bd0afe1b4436686b7002a31f450b801b001204ac262808900ba33345828d4680bb31f402e83311ae9017628b85ef20922c0402e8b8481132ebc9848b26803702244d3400d803619bc0068663026a0f841f3801528a60b9437b8855148e0e5a00dc57f029a0da40a6836d001a0f9c3318cad002a04d41f081330b1a0fac057837f0512061c51482e90d3203fc94f855904662fcc00d414d801a0f8400a83e70df60d4ca294135811a2b54ac04133826602fc066857f107227ba099cb3b0d3219bc645400d8afe0032098d10513ea38aa006c6630cda00543379175026216340999021001a20e45ea858b28a603fc30b86af026a150494f8558826b4a7c0918ca6801b162c09980150df61634a298697001a0d4a099c6a90c2d04c66f286ad04dd04ae34c825704aa14d2041c08310c9043e04185ac8217020c95640e189aa27da067c06b04a102ee0e881d328f9024e27a8523051901c63368504801b19b45ea800d0cc601c441c8591072e495c35489ee80e319b45ea94430c42088c52a80cf046900366d8800c80bf002400b930912d500f604181b9032a03846e887150eae07a42e287110e3a49cc95c870f0f9e010c038805f007a0a4416482c526d6055c2ce85a101262adc32984850792)))) (q (q (ReplayFast.packedGroup 6 0x333c04986e1016e0a3c05f84c5211a1a5c0628427089e13c4224955d029601342c981d90b9a000c0208e191c42385c71180ed054a013a020d55d292e01047168e331c6a03b4027c4ab02150106aae80411be637641b18e3a8083081c076810b059e4b9c3ba845f263e3a0c4498e728007039c027806900820aac00180e700e64dc418d931b22ba02048af40739fca3f6c7ee84ab1ce1010602090dd224101066a78d6f008244ec30d913880d301a486d90d921aa01045bb406980e601a4818810d21c501a60738002809f039c027806900e601d4001c2cf00061dd203ac0e721ca3f2481890e721c60444255807480e70a9403b406981ce436c8178fc700824c32027c04f055e0aac1539120809f039c027806922464494255810e80d3353c3e380411fa9013e073820711610136002804d009e38346f685611c25013e0348e791c8e38a47408e8f01da12acaa6404d851e001433480b10d16013402780e7015201cc046912722d23f8c8bc90450556081c0208111071102a605490e92062158487340a9811a440c86f911d054a2922046c00900d2052a027c04f00e6422480c8561210901ce6a78d6f0082186c3f3404fa1363ef483f861b13c90136147800501620024345804d009e063415081ad011a01cc8418d4f21290236020803f1f1501ce03987150eae07a4034910b1a9e45c2034c595137602344e6404f828a02a474d85fd009e01a47908ed90b2a5322062c0b100261b34370808b0aa502fea1a80b780261b340048669000a001c0458663075e004418483010c1208ea045c0130d9a1b8c05c8539002619a4366929d000e02c405b947d24da506c04580db04b216f205cd15b002502de00986cd0dc214e412c801300563e8433486cd253a506c00280b1027a022e2c5807080f34a1435a40078b06001a018c00927f5001e00980d10d9a4a743318581019600140048bf700f20074018808b0032406c1fa8fa30fda001c2408f9280f3034403c842500f219b41be407980261b3406880b1253a198c05f866d0012032406185b514b61bec2c1834d0076034c262807900d224542e78101090e312c074407981a2004c36686e101a6113c22480c90d2e1314058929d074e198c2da866d0186296c05f85810012032c05d85830cd215ec359811317da302c7258427017215740ea8079282201a203ccd9d0d9a0014058868b132203146fd87170eee037416a80b71d2201e44c640dd8f3e3ec462c82da81a7004c36680d1253a198c2da866d0192030c52d8581019602ec334857b0d66044c28786fb069a21f434c82c304b6114c1de83830a52263a034c01700d22602068c0130d9a1b8405887d481971b3400481f7162d02fe2c080130d9a19a40049435019602fc486912881970b74a1a84ff0172051a05fd435016215fc009800501b601c41f680ff156102e6331820d204502d63b9811c8163016400940af89a2036a056cc7d10d102ae63e8884814f18cc06d40a38786036a025c2a1009606ba050c57f00bd025616480ee80b3456c2e880a700b2456c051854f01b602542de80cb28350166053887d22b61b3494f80050df60d34051854f01b6152c02c80090b0e16242ef8adb24f2242c46e80a1283609641788927121e502c48a40a7a2b6153c2a58b25014d016e02d80d1044d029e8ad80090a9e0164053801119ad029e43e80a304b204f2051c5dd22b5028605d955480b301648ad40659bf215847344059812a17742a780a1283619ec9f790210a9e0284a0d867b0a96002493494ed27de036c2c3867100ca153c06d854b0afa017c004858928ae016499e8a9311d626e2050c54b0a9e036c1158b250b79023e04780da813b16f406d4065813a0c640328dc8813b02c46e7409b8d9a00240b4408d997e278a02ec021003e008c02e83010475020e49094af124501e61e483c5131e4a7406d406d8b06017a02ec0210046182202bc58100bd015631b80da80a7162416f4051878e036a024c9d1293a005a01dc00912ae4cec0048957226625ca01cd1670d9a04a2016c139182100ae00a83290025005643e801398fa04a2006c4bd001207dc23c4005801208ac002809d002500160068015000a228458d85150a5d0016015800d03ae074c0648221002a08b431385b7003e00d42c18145000a358465d402b801a035c04e801501e6003406987cb002a30b4282400d801a00e401580b9084e00b422886d50c161a2c12a82570dc61aa430b843f1c9a46843c08efe807300342288039002a1f5201cc00d05ca08ac01d800d013a0b9c00a823100fe01e4a0d805501b500b60068451005a0274172822b002a0954371887d0d52185c01c802b089207f4a3a80530b0606945284039801a0b94228802d04aa21f402486e30d560b9c11580150072015c08d805100b9015e58480518b0650da01cc00d08a2095437186a9002a00e456185528093072c5884039801a095443e8257013a0b9411586d5002a182c34580b90072085c0ad80488073003411582550dc61aa430b8451005a0b9400a8cfb00da07f2016c02d001a0b9402b807916220744064821705b219fc1108051046234b41c282fd007214ec0924051805a015c02840798456005403c915a80af027411592f3002600ac116800d05ca2c4410b80c903a2189c004800d0456095437186a91ac2185c0a280530b06) (q (ReplayFast.packedGroup 6 0x16c50680a71429016e02d82b6810b2e4c501406580260ca4032839b00260ca443e93330a9a2d3c172858b01420afc2818137005a46b2032c013065240ac2c68b4f00ca0b940098c0f24d621f43434065802616345a78c0f20560ca408a8c34807b00f40428065011a017c0498dfe811b47a42b0906480cb01d40388064810b021403a80711cdd0216743805f23dd00f604687e700ee0262018d3dd203e00c48c0400b8c321a2c00594f9087e2aa42239185230200f48c3406393fe28642cf89e4806301dc8c3402d805a2ec4503402d8b4a018a006c0130b161614370915b0d9e00c406580130dc21b3c01680c5001900b6016801280c716644f0403180261ba4018869900c6096c0064063802600c434c86e904b60332018c0130dc21b3c2c5858d010a07cc00293330b0a07f4050915b057e1ab400480d100620ef429f800f016e018c04180b51e6e43440ca94c30b4a3cba05ac99113da25a41c588e08063004c00486e10d9e1634171803101690346009914309660b8c92d40858026163404286e8816f004c8ad9333016d033600986e10d9e031622b84c1171d027e43f809f059a1cca042c0c500264ccc2c280a10b160ef4370915b0d521b3c0428cdb0406003c06682dd054212dc9e08213016f085c05b40cd8026456c065cc670629021600986e10d5208ac36786ad22b64ccc004943504b2003422b8b8f010a005c06580cd264a03a46c380f71415033650894e71445032e50c899929e625c2062c58d0012031c17180c4818f1ba400940c58026096437086cf016902fe009822d000a140a006c0130dc21b3c00640b78182476a056c2bf235902ae028805b0c1902a602e9204813f1cccaa382be813341dc90c85612421024e73e85611d0d02461ec83e911e5021606b80c7019a0aea03ec07d0025012e025822e80fb16240758b4f20560ca4004807d028a01ce7c280911ef24f747bd8073010a36fc7bf80ff06dd024603880691efe407c7bd407d8b1200242c2809100fa177c99940918b121614048832920560164004880f11221b0468d8394812316242c28090811b3a3c3428e0280f301e486090cd00e6383a03cc08d00f2021470a408d9c1601d486240479cc601cc8e3400f8026003c36785390dc101066ce80730bf9003e0098585077a010400780470892023404994f300124ccc04c84f1098a163400b93330b3e263448a848b0b9606548994099a9e62652049c00f00061614503858d001e023402384492666000c2c284c529861a6c050408d801e011c2248003008216144f289ed13c24ccc4c88357170e0282023c00f000a000c0208585098a48f4023808d13c628444cb8a3d13f9023605389e5000628644ff859f0b1a02942e6400f8b0a318c2c28041001e16ec2c584492666456c09f8c6706f61454978808d133a0d5c511408d9c0a27a2020c00f12ea010491e80478652329a020c58512da000c262858d12f225a44b089130b3e455a007c585001e0234023862f0b16456c9998bb516be2e045e289e50b3e01042c68a3e808f02348ad800f0b0a011c1f08bb317822ccc5ce4047801e1a2c2c28055008d0236007868b0b0a153402a805b008f140c1f38bbc801f1a2c2c2800f00aa016c28183e71411003e3458585098a0ef42c5844907c204fc633915b26660dec046862f0126314c6b98ce700122cf4023800f10b2300499c944728023664245812703ba05844618a90808f363c02387be801f314c345858d001e2a445648099052d024e31794f3266631145998990811b456c999808d1886313c6248aa3132102368ad808d29e63602046d15b29762842045c55708b21b8a042c42f01b5020621680da80f310c406d4077886e036a03ac43b01b501ce21980da80e310d406d40698856036a02fc43901b5017620280da80b718f406d404f8af6017a026c059020d012e3058162808f1174050404183c64e92018c69701fe00b4227854b011100b612c86e8800f0f1406d4003800e000a015c04701b5001e01c800700231b8c0094007800e2a32006c41b01b5001e33480b10012003406480c301ae0dc4008866304f6001c015858f1566215435986ad0d62004c370908d08920eec10e402b801a02c4015858b10aa0dc4016947d002500b637a929d002500ae00480b1001a0dc40088663000e035c064866900721bec34b85b51a7216449c884990846007611488c880230034331837101aa35f40e990ad01aa45d2006c66f016200345f384f90056198c008822b0d2e330c08180f901fe0a8412f80310026036c33486cd0dc21b8ca3e82410096010400e856f0059012e058858313e100c60588cc301f20a8412f935b01fe040c11580db0cd21bdc00993a90dc21b8ca0d801d008216340258c0d0061010649280412a062a0a020c3231d9d007606d818d003a0fb419a8c0d26ed007629d85390669004600e800d09f202c42448ffd17ce30c40098071018e004405884890012027a008c0050d9a1b8c37080b1091219a400887d500bd004636680090aba0042016c1850ede048403c401181b6016c008830926ee107c0c28334803b02c400684f917ce03fc038400d8e06007401780090472001405693090155001e042848f1535000e33480b100121bac3458013000a1b34003805f0056022c331834f005a0174337866d001a04140d883a70176) (ReplayFast.packedGroup 6 0x7c00885390171004600f80b10006011c01f80110026318c09e4013803e19ec00940118b1a162c00f80b90a760284023801f000602c406e8011283600e400d80c3017600941b790630062016c0414025800602c428180dd013a51ec0ea809f011e47c2008c01f008e506c00180b100720ef4012809d009a51ec2c580a10036030c05d806120c2032c04f808f219a48140088120804b007c00180b1007228dc012404780fa007a022c58b017d008e15f802b0242026c90591f701023a3a00fc067008a170c074801f009e011c91e80ff00fe0284011916b018200b48ee91bd00d2471a023c04f003e003400080e90182015c025804680af01142e1899a808f011c8ee404b8012012a027c0450b862fa200fc00d008a170c074858d0b1614e4060801f00821a6409b811c808b01142c2807a808b161402289e0809712cc0b440458b0a281c05086c301361bc2000c0f30001010612d8000807f09640004037849a0002019c58501b9009e229809c803f007c013807100ee3992013ce5f00be475a00fd1bb1cb201d48df4015966625a2008c05d0149002e07d804513a10006063802701f6005404680030002018c00080c7004e00443938035003e4bc406b80c30192057c979951f01f600540468003231642a408680a504f607c45bc4001818e009c00887270066005404692f101aa0924000803701ae00d49ef801f01924bcca8f80fb0006002c0a48689007e07c4036859500f500fe00a8003018e009c07d8011278a309ca8f92f325e20324393801f006a00dc019808d01aa092400580d727be00040a4803f02be1ca40228009011604247ab403f8b3e169403d804f00ae37dc1084037818e009c00892f1002a0234393803500660354124801f25e6000c4f2800b1cba0462018c0410189009e00a808d000a0044004950925e21c9c18480d505ba30d2012c01b006100560468011002a4bc406b80d50d0d00460638025006e00443548617000a08ac04686ad0442005400481430e72046c1c64025818e00942a98037000a009a01bc025006e00fc021c969166625b201fd4f301da2ccc0664037802a27b401f803700ba28440538092804f162c013403f8012005c0638045002a00dc4ee8a1112f227b428880bc806f00540468a188063000c02b8502805f53cc0674027818e011428181370095009601b80af018e03ec05880250672108c03580311c91009606380b50012162403980b1101e02bc07d85c3005e010c01280e31c9a460c01f81070246428428c812f004d010e0398589018e02d407d800901c63f9a017c0c7016a00242c48073015e03ec0718589018e02d407d80b10b863f9ca3d806f23063bfc0838043024600bc8508195036a246c051828280e7002406380b50b12051407d8072815f002406380b50b12051407d80b100e6022e407958306ae045400b4037818e02d407d808a805f463c1b78e4c8053026c9464021806e00bc0108028813f098c05780f114d5026e2ca85a5140d006e00d809e8027026c00940a580360292002c005002502ee05d80128247006c81e404d80360134009412180360e2a08fc01b1b35047600d827c8237006c132406b803601aa03dc01b00f5046600d82f8822b006c74a411380363a42088c22d0025043e00d8d76821b006c42c40c180360302085c50d0025042600d94c2820f006c5a1410599fa004a081c01b26fd040600d930481fb488c00940fb8a9e004a07ac6e1002503ce36f801281df1b3c00940ed80362642075c01b131d03a600d821681cf006c1b940dd803607f206dc01b1319034e00d899681a3006c48a40cf80362672066c01b132902de00d8960816b152c00940ad8ece004a04cc05914dd021e02c891a805307c4014404b8026006c025924d10fa0264063854d0012005c04380cf230e01b40fe8145214a3dfca61958306ae3a52043c0130096493443e8099018e15348d6806d0026006c0048017009621f492681fd028a42947bf838b01f6530c2cf949c809746ac05a8589015a022c0259193015a021c7bf800901c64f748cd404b815a021c7bf80090096377c8d7808b00aa2242025c013016a02b40028587009502d62a980ad8026152c43e80a1013300b405640878026021c439941a810f466c00491af00d2464c29e8087121501f6542801280cf004c2a6800c80b3273402c80670036263c4e88a3d12cd019e00d801300b227744c78b5113a101660098059004e2e5c0048b0f05de203c183406580ce004a013c967003653cc4c7401b80260ca4066807d016e009c00d891f297225b200dc01b019a02d405b802701a2279448e812f00ca278c317828080cb004c01380cd013202dc48e812f253e1aa40048065028a08ac9908939147638e44dd40d1819a02dc0048065002a0a7c4079294819b019403e80b5002a27444ea89dd1546273200dc01b00ca276405b800900ca377c94a89e8819707542fe8069018b36ac7a740b780264a8406580b7018a07d42c781dd0036105c2e740cb816e03140fa8a06816f03140fa80b713c2032c2d2806c8197004c43981db0dd902de06280b71325031604c801301d621f40368df1073606341bf8257057e00b472a90a91fde039c5e4931d1089006e00d8012816f166403640b5a056004a04cc01300ca4ccc03e85528127004c439941b23410236439801280b7))) (q (ReplayFast.packedGroup 5 0x7e00e94f30085007600080eb01a6036c1e4927b01d9006e0068a23005e25d200cc00f001a05040688011922653cc495400d8002002400b8011001a003ca15812f123a006448c801b28ae08ac00080090162005c0078013285604bc48c804900720254487401baa2a003a00cc001000e00340078009002e50ac097891d0a22560c36582ef0032515c500803b0ce221ec491401980020bbc007812f1b6252cc99d8f091245004e000800f01da045494a400d801a01b2008c001001200344f489d9252a01b46ef400d8002002400b800d002202dc2c78115226500460008009002e0034058801112da44cc2c780488023003407289690b1e3564489400f8002021a006c0b1001a00044ec8085140615944e3400d8162003407680db197a0332006c00d001202c400b930912d900360068039001e26ec04a822b1271003e0048017197a33aa006c009002e000400680b1001e00444e68cbd13710046289951319d5003e00089d10a26544c4df400d816227f44f18cbd1381001e00080b90162154a000c00101de03f4004800701ae003444e82ed022d003601f8007000203bc07a810b01fa162c42a801a800f00fc00080fd000e03bc07a8539004e1d6c050858d0216335c26080350e6654cc01e4007800203bc07e810b0b16003400380f918410036007800101de042c07e80ff00820222003c00101fa03bc085858b01ea003c00186610ed6011405980a1098a163400883f922d600d4a99800d000e044c3838b211a664edc6b5400d801233d2003c00d0b1a000407e8013000e2c140ea854714e9004600080fd01de042c2c5834301ea003c0018661008a02cc008851500120674050858d002600ac01181210032040c00e8161005100760018101003a35f2007c00101de042c07e8c62801b0004077853b01e900062c2803f00220284033800d0002003c3c9901f0eb64f74120842305fe00f406b858d2a65003e006800f003714e4013400f801e019c631400f80ce506c0508003057e004c00d801f00f2003c01690d2803f028400182bf0b1a00140338121014a044c04d805d014e482a00dc58d0006001403380a10026008c01580a5014e044a009c58d00650046008801f016200dc2c580130222000c375801b0199004e00f80390012004c008811102d2009400f80b10b1a037401c80090026004408881690b1602fc018803f00f100c6008801f01621634004858b017e00e4009811102d2000c090810f0062029407880a8806f08ac0084031803e000c2c680b1021e00e40048013002204440b48055014a009601b9484803704dc49e8a030caa0154913401381b2035c07381048023) (q (ReplayFast.packedGroup 4 0xe0088007001e27fc000c00d000a004c00e8003002200540008009002e006c0568a18803b0014001801c802b001400a80128003003400180011666008200cc007000a007c07d800d0012005c00c8003003627f400ec9e3023e2f9200dc00d0006006c00a8a1913da25e433085110d96280450f4015a9e6005200dc007001a000c07d8a0729e625b2009c009002500460048018800f0024002800701de004402980f4800f008c00380190036004ca79801c804700640118a09000600640558a14804700644b8802329e6004a011c0191431000600089dc804300044e6401d80022e4200dc0011a310046000801b002e004402c80512921004600680030022004a00dc921000204ec04c40138036004c00b401b8b1e007200cc0df003200144b74019803200044b340198c32006c1de8051079200644b2401b81ee005a00cc00d27220b9c02084f12af2163c229817729f2324a007c06500190016002800d801200340108019003e002400780010b1253ccac1400f8032002400b85892856003a00cc01b001a002400c8021802e4c244bc4019803e0064006802329e624bc3ee896d2816025c1a680c112260084244938501c202444b240238456006200fc009002e4c2405b40198032163c00c8589001a007c508800113ba272c1e4927b13d9) (ReplayFast.packedGroup 0 0x70002000c05680190015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37848 : (runProg 6 (evenMask 217) (s37848,get4 s37848 0) p37848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h82 h84 h91 h107 h110 h116 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4022 u12 12) u76 76),Z7272,(R u1 Z3 1)⟩,⟨(R Z809 u76 76),(R (R Z4885 u12 12) u76 76),(R Z7823 u44 44),(R Z809 u76 76)⟩,⟨Z1770,Z5580,Z1770,Z1770⟩,⟨(R u121 Z2547 121),Z6776,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,(R Z4352 u91 91),(R Z7413 u28 28),Z194⟩,⟨Z1064,Z5039,Z1064,Z1064⟩,⟨Z1931,(R Z5677 u107 107),Z1931,Z1931⟩,⟨(R u119 Z2873 119),Z6871,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u71 Z368 71),Z4704,Z7606,(R u71 Z368 71)⟩,⟨(R Z1282 u91 91),Z5371,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2076,Z5764,Z2076,Z2076⟩,⟨Z3319,(R Z6995 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z644,(R (R Z4819 u12 12) u76 76),(R Z7733 u28 28),Z644⟩,⟨Z1614,(R Z5459 u91 91),Z1614,Z1614⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5856,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3613,(R (R Z7133 u28 28) u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4064 u91 91),Z7298,(R u65 Z22 65)⟩,⟨(R u84 (R u82 Z894 82) 84),(R (R Z4901 u12 12) u76 76),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨(R Z1815 u107 107),Z5609,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u119 Z2652 119),Z6811,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z271,Z4424,(R Z7446 u28 28),Z271⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5209 u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1973 u118 118),Z5696,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4745 u12 12) u76 76),Z7634,(R u65 Z430 65)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5391,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2128 121),Z5786,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,Z7019,Z3376,Z3376⟩⟩,⟨⟨Z680,(R (R Z4837 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),Z680⟩,⟨(R u1 Z1666 1),(R (R Z5477 u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z6719,Z2409,Z2409⟩,⟨Z3670,Z7160,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4196 u91 91),Z7346,(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z4964 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,Z5631,Z1848,Z1848⟩,⟨Z2683,Z6833,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z319 71),Z4491,Z7469,(R u71 Z319 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5290,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5715,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z3029 57),Z6923,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4783 u12 12) u76 76),Z7670,(R Z487 u76 76)⟩,⟨Z1490,Z5413,Z1490,Z1490⟩,⟨(R Z2186 u122 122),(R Z5807 u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3428,(R Z7058 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4853 u12 12) u76 76),Z7776,(R u7 Z722 7)⟩,⟨Z1717,(R Z5498 u91 91),Z1717,Z1717⟩,⟨(R Z2453 u107 107),Z6739,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3823,Z7195,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4292,Z7370,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1024,Z5000,Z1024,Z1024⟩,⟨Z1893,Z5657,Z1893,Z1893⟩,⟨(R u119 Z2852 119),(R Z6852 u44 44),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4620 u107 107),(R Z7578 u28 28),(R u7 Z336 7)⟩,⟨Z1223,(R Z5326 u91 91),Z1223,Z1223⟩,⟨Z2056,Z5741,Z2056,Z2056⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6943,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4800 u12 12) u76 76) u91 91),(R Z7701 u44 44),Z599⟩,⟨Z1578,(R Z5440 u91 91),Z1578,Z1578⟩,⟨Z2310,Z5832,Z2310,Z2310⟩,⟨Z3503,Z7077,Z3503,Z3503⟩⟩,⟨⟨Z773,(R (R (R Z4869 u12 12) u76 76) u107 107),Z7798,Z773⟩,⟨Z1752,Z5524,Z1752,Z1752⟩,⟨(R u110 Z2495 110),Z6757,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7244 u44 44),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4028 u12 12) u76 76),(R Z7276 u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R (R Z4889 u12 12) u76 76),(R (R Z7828 u44 44) u116 116),(R u1 Z830 1)⟩,⟨Z1779,(R Z5589 u107 107),Z1779,Z1779⟩,⟨Z2556,Z6785,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4372,Z7420,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,Z5045,Z1073,Z1073⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5681,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u119 Z2877 119),(R Z6876 u116 116),(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z387,Z4724,(R Z7614 u44 44),Z387⟩,⟨(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),Z5376,(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154)⟩,⟨Z2080,Z5772,Z2080,Z2080⟩,⟨Z3323,Z7001,Z3323,Z3323⟩⟩,⟨⟨Z650,(R (R Z4825 u12 12) u76 76),(R (R Z7737 u28 28) u44 44),Z650⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5464 u91 91) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5860,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3641,(R Z7141 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4084,Z7302,(R u65 Z26 65)⟩,⟨(R u84 (R u82 Z902 82) 84),Z4940,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1819,Z5615,Z1819,Z1819⟩,⟨(R u119 Z2658 119),Z6815,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z295,Z4452,(R Z7450 u28 28),Z295⟩,⟨(R u7 Z1137 7),Z5234,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z5700,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z6897 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z447,(R (R Z4749 u12 12) u76 76),(R Z7646 u28 28),Z447⟩,⟨(R u84 Z1438 84),Z5396,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z5791 u107 107),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3384,(R Z7025 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4841 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),(R u110 Z691 110)⟩,⟨(R u65 Z1689 65),(R Z5481 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2425,Z6724,Z2425,Z2425⟩,⟨Z3692,(R Z7167 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4240,(R Z7353 u28 28),(R u65 Z62 65)⟩,⟨(R Z969 u91 91),Z4978,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1855,Z5638,Z1855,Z1855⟩,⟨(R Z2692 u20 20),(R Z6839 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4510,Z7476,(R u71 Z324 71)⟩,⟨Z1197,Z5306,Z1197,Z1197⟩,⟨Z2033,(R Z5720 u107 107),Z2033,Z2033⟩,⟨(R u57 Z3033 57),Z6927,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z491,(R (R Z4788 u12 12) u76 76),(R Z7676 u116 116),Z491⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5421 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2279,(R Z5813 u107 107),Z2279,Z2279⟩,⟨Z3445,Z7062,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4857 u12 12) u76 76),(R Z7780 u116 116),(R u71 Z736 71)⟩,⟨Z1729,(R Z5505 u91 91),Z1729,Z1729⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6743,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7216,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4308,Z7377,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1030,Z5008,Z1030,Z1030⟩,⟨Z1905,Z5661,Z1905,Z1905⟩,⟨(R u119 Z2856 119),Z6857,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u7 Z340 7),Z4648,Z7585,(R u7 Z340 7)⟩,⟨Z1228,Z5345,Z1228,Z1228⟩,⟨Z2061,Z5748,Z2061,Z2061⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6964,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z615,(R (R (R (R Z4804 u12 12) u76 76) u91 91) u107 107),Z7709,Z615⟩,⟨Z1583,(R (R Z5445 u91 91) u107 107),Z1583,Z1583⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5837,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3519,Z7101,Z3519,Z3519⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4873 u12 12) u76 76) u107 107),Z7803,(R Z780 u12 12)⟩,⟨Z1757,Z5529,Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4004 u12 12) u76 76),(R Z7251 u28 28),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4036 u12 12) u76 76),(R Z7281 u116 116),(R u1 Z14 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z4893 u12 12) u76 76),(R Z7835 u116 116),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1790,Z5596,Z1790,Z1790⟩,⟨(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R Z6789 u44 44),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4396,(R Z7434 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5050,Z1079,Z1079⟩,⟨Z1954,Z5686,Z1954,Z1954⟩,⟨(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),Z6884,(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4735 u12 12) u76 76),(R Z7619 u44 44),(R u1 Z398 1)⟩,⟨(R u82 Z1322 82),(R Z5382 u107 107),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u57 Z2086 57),Z5777,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩,⟨⟨Z654,(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z7742 u28 28),Z654⟩,⟨Z1649,(R Z5468 u91 91),Z1649,Z1649⟩,⟨(R u110 Z2396 110),Z5866,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3647,(R Z7148 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4091,Z7321,(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4949,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1825,(R Z5619 u107 107),Z1825,Z1825⟩,⟨Z2668,Z6821,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),Z4470,Z7456,(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5256,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z5705,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6902,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4770 u12 12) u76 76),Z7652,(R Z461 u12 12)⟩,⟨Z1464,Z5402,Z1464,Z1464⟩,⟨(R u110 Z2163 110),(R Z5795 u107 107),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3390,Z7037,Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R Z4845 u12 12) u76 76),(R (R Z7763 u28 28) u44 44),Z705⟩,⟨(R u65 Z1698 65),(R Z5487 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,Z6728,Z2435,Z2435⟩,⟨Z3753,Z7177,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4265,(R Z7357 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),Z4985,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1865 u116 116),Z5645,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R Z6843 u28 28),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),Z4570,(R (R Z7484 u44 44) u116 116),(R u71 Z328 71)⟩,⟨Z1206,(R Z5316 u91 91),Z1206,Z1206⟩,⟨Z2041,Z5727,Z2041,Z2041⟩,⟨(R u121 Z3055 121),Z6935,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4792 u12 12) u76 76),(R Z7691 u28 28),(R Z514 u12 12)⟩,⟨Z1555,(R Z5426 u91 91),Z1555,Z1555⟩,⟨(R Z2289 u107 107),Z5818,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3469,Z7069,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4861 u12 12) u76 76),(R Z7785 u116 116),(R u71 Z745 71)⟩,⟨Z1739,(R Z5512 u107 107),Z1739,Z1739⟩,⟨(R u110 Z2481 110),Z6748,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7225 u116 116),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4324 u91 91),Z7383,(R (R Z162 u12 12) u20 20)⟩,⟨Z1041,Z5017,Z1041,Z1041⟩,⟨Z1919,Z5666,Z1919,Z1919⟩,⟨(R u119 Z2862 119),(R Z6861 u116 116),(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u7 Z344 7),Z4668,(R Z7591 u28 28),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5353,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,(R Z5753 u107 107),Z2068,Z2068⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6976,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z623,(R (R (R Z4808 u12 12) u76 76) u91 91),Z7715,Z623⟩,⟨Z1595,(R Z5449 u91 91),Z1595,Z1595⟩,⟨(R u110 Z2326 110),Z5845,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3545,(R Z7118 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z794,(R (R Z4877 u12 12) u76 76),(R Z7810 u116 116),Z794⟩,⟨Z1761,Z5549,Z1761,Z1761⟩,⟨(R u57 Z2521 57),Z6767,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R (R Z4011 u12 12) u76 76),(R (R Z7255 u28 28) u116 116),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4044 u12 12) u76 76),Z7294,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4897 u12 12) u76 76),(R Z7846 u116 116),(R u65 Z854 65)⟩,⟨Z1797,Z5602,Z1797,Z1797⟩,⟨Z2613,Z6807,Z2613,Z2613⟩⟩,⟨⟨Z267,Z4412,Z7441,Z267⟩,⟨(R u82 Z1103 82),Z5054,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u110 Z1961 110),Z5692,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6889,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4740 u12 12) u76 76),(R Z7627 u44 44),(R u65 Z422 65)⟩,⟨Z1355,(R Z5387 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2100 57),Z5782,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,(R Z7014 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4833 u12 12) u76 76),(R Z7748 u28 28),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1657 u128 128),(R (R Z5473 u91 91) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2404,Z6714,Z2404,Z2404⟩,⟨Z3663,(R Z7154 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4100,Z7332,(R u65 Z34 65)⟩,⟨(R u82 Z915 82),(R Z4954 u91 91),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1834,Z5626,Z1834,Z1834⟩,⟨Z2674,Z6826,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z315 7),(R Z4478 u107 107),Z7461,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5273,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5710,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R Z6913 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z476,(R (R (R Z4775 u12 12) u76 76) u107 107),Z7660,Z476⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5407,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u110 Z2173 110),(R Z5800 u107 107),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3422,Z7053,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4849 u12 12) u76 76),Z7770,(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5492 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u107 107),Z6733,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3793,Z7185,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4276,Z7363,(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z4995,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z1870 u116 116),Z5652,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 Z2758 119),Z6848,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4594 u107 107),Z7569,(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),(R Z5320 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2052,Z5736,Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6939,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4796 u12 12) u76 76),(R (R Z7695 u28 28) u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨Z1564,(R (R Z5434 u91 91) u107 107),Z1564,Z1564⟩,⟨(R (R Z2293 u76 76) u107 107),Z5824,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3475,Z7073,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4865 u12 12) u76 76),(R Z7791 u44 44),(R u71 Z751 71)⟩,⟨Z1744,Z5519,Z1744,Z1744⟩,⟨Z2487,Z6753,Z2487,Z2487⟩,⟨(R (R Z3988 u12 12) u76 76),Z7239,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4336 u91 91) u107 107),(R Z7392 u44 44),(R (R Z166 u12 12) u20 20)⟩,⟨Z1049,Z5032,Z1049,Z1049⟩,⟨Z1923,Z5670,Z1923,Z1923⟩,⟨(R u119 Z2866 119),Z6866,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u71 Z364 71),Z4688,(R (R Z7595 u28 28) u116 116),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z5361,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,(R Z5760 u107 107),Z2072,Z2072⟩,⟨(R u119 Z3257 119),(R Z6988 u44 44),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z635,(R (R (R Z4812 u12 12) u76 76) u91 91),Z7720,Z635⟩,⟨Z1603,(R Z5454 u91 91),Z1603,Z1603⟩,⟨Z2336,Z5851,Z2336,Z2336⟩,⟨Z3551,(R Z7129 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4881 u12 12) u76 76),Z7818,(R Z805 u76 76)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R u121 Z2538 121),Z6771,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R (R (R Z4016 u12 12) u76 76) u107 107),Z7265,(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4023 u12 12) u76 76),Z7273,(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R Z4886 u12 12) u76 76),Z7824,(R Z810 u76 76)⟩,⟨Z1771,Z5586,Z1771,Z1771⟩,⟨(R u121 Z2548 121),(R Z6777 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4356 u91 91),Z7416,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5042,Z1067,Z1067⟩,⟨Z1937,(R Z5678 u107 107),Z1937,Z1937⟩,⟨(R u119 Z2874 119),(R Z6872 u116 116),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u71 Z369 71),Z4708,Z7609,(R u71 Z369 71)⟩,⟨Z1288,(R Z5373 u107 107),Z1288,Z1288⟩,⟨Z2077,Z5766,Z2077,Z2077⟩,⟨Z3320,(R Z6996 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z646,(R (R Z4820 u12 12) u76 76),(R Z7734 u28 28),Z646⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5460 u91 91),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5857,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3632,(R Z7134 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4068,Z7299,(R u65 Z23 65)⟩,⟨(R u82 Z897 82),(R (R Z4902 u12 12) u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1816 u107 107),Z5610,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2655,Z6812,Z2655,Z2655⟩⟩,⟨⟨Z272,Z4425,(R Z7447 u28 28),Z272⟩,⟨Z1129,(R Z5216 u91 91),Z1129,Z1129⟩,⟨Z1977,Z5697,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4746 u12 12) u76 76),Z7636,(R u65 Z431 65)⟩,⟨(R u84 Z1431 84),Z5392,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2131 u107 107),Z5788,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3378,(R Z7020 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4838 u12 12) u76 76),(R Z7754 u28 28),(R u110 Z682 110)⟩,⟨(R u1 Z1669 1),(R (R Z5478 u91 91) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2412,Z6720,Z2412,Z2412⟩,⟨Z3689,(R Z7161 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,Z7347,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z4965 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1849,Z5632,Z1849,Z1849⟩,⟨(R Z2688 u20 20),Z6834,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4494,(R Z7470 u44 44),(R u71 Z320 71)⟩,⟨Z1182,Z5299,Z1182,Z1182⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5716,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z3030 57),Z6924,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4784 u12 12) u76 76) u91 91),Z7673,(R Z488 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5414,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2207,(R Z5809 u107 107),Z2207,Z2207⟩,⟨Z3430,Z7059,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4854 u12 12) u76 76),Z7777,(R u7 Z723 7)⟩,⟨Z1723,(R Z5501 u91 91),Z1723,Z1723⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,⟨Z3854,Z7196,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4296,Z7371,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z5001,Z1025,Z1025⟩,⟨Z1894,Z5658,Z1894,Z1894⟩,⟨(R u119 Z2853 119),Z6853,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u7 Z337 7),Z4624,Z7579,(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),Z5328,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2057,Z5744,Z2057,Z2057⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6944 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z602,(R (R (R Z4801 u12 12) u76 76) u91 91),(R Z7703 u116 116),Z602⟩,⟨Z1579,(R Z5441 u91 91),Z1579,Z1579⟩,⟨Z2313,Z5833,Z2313,Z2313⟩,⟨Z3505,(R Z7078 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z774,(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z7799 u44 44),Z774⟩,⟨Z1753,Z5526,Z1753,Z1753⟩,⟨Z2498,Z6758,Z2498,Z2498⟩,⟨(R (R Z3999 u12 12) u76 76),Z7245,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4030 u12 12) u76 76),Z7278,(R u1 Z11 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z4890 u12 12) u76 76),(R Z7830 u116 116),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1782,Z5590,Z1782,Z1782⟩,⟨Z2560,Z6786,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4376,Z7427,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,Z5046,Z1074,Z1074⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5682,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2878,(R Z6878 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),Z4728,Z7615,(R u1 Z389 1)⟩,⟨(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),Z5378,(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2081,Z5773,Z2081,Z2081⟩,⟨Z3325,Z7002,Z3325,Z3325⟩⟩,⟨⟨Z651,(R (R Z4826 u12 12) u76 76),(R Z7738 u28 28),Z651⟩,⟨Z1637,(R Z5465 u91 91),Z1637,Z1637⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5862,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3642,Z7145,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4087 u107 107),(R Z7303 u44 44),(R u65 Z27 65)⟩,⟨(R u84 (R u82 Z903 82) 84),Z4941,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨Z2659,(R Z6816 u116 116),Z2659,Z2659⟩⟩,⟨⟨Z296,Z4456,(R (R Z7451 u28 28) u116 116),Z296⟩,⟨(R u7 Z1141 7),Z5246,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z5701,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z6898,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,(R (R Z4750 u12 12) u76 76),(R Z7647 u28 28),Z450⟩,⟨(R (R Z1443 u76 76) u91 91),Z5397,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z5792 u107 107),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3385,(R Z7029 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z4842 u12 12) u76 76),(R (R Z7759 u28 28) u44 44),(R u110 Z693 110)⟩,⟨(R u65 Z1692 65),(R Z5483 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2426,Z6725,Z2426,Z2426⟩,⟨Z3696,(R (R Z7168 u44 44) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R Z7354 u28 28),(R u65 Z63 65)⟩,⟨(R u84 (R u82 Z997 82) 84),Z4979,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1857,Z5639,Z1857,Z1857⟩,⟨Z2719,(R Z6840 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),Z4530,(R Z7477 u116 116),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z5310,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2035,(R Z5721 u107 107),Z2035,Z2035⟩,⟨(R u57 Z3034 57),(R Z6928 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4789 u12 12) u76 76),(R (R Z7683 u44 44) u116 116),(R Z492 u76 76)⟩,⟨(R Z1499 u125 125),(R (R Z5422 u91 91) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2280,(R Z5815 u107 107),Z2280,Z2280⟩,⟨Z3446,Z7063,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4858 u12 12) u76 76),Z7782,(R u71 Z739 71)⟩,⟨Z1730,(R Z5508 u91 91),Z1730,Z1730⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6744 u44 44),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3966,(R Z7217 u28 28),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4316 u91 91),Z7378,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z5009,Z1032,Z1032⟩,⟨Z1909,(R Z5663 u107 107),Z1909,Z1909⟩,⟨(R u119 Z2858 119),Z6858,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4650,(R Z7588 u28 28),(R u7 Z341 7)⟩,⟨Z1232,Z5346,Z1232,Z1232⟩,⟨Z2062,Z5749,Z2062,Z2062⟩,⟨Z3211,Z6965,Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R (R Z4805 u12 12) u76 76) u91 91),Z7712,Z618⟩,⟨Z1588,(R Z5446 u91 91),Z1588,Z1588⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z5839,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3521,(R Z7103 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z782,(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z7806 u116 116),Z782⟩,⟨Z1758,Z5530,Z1758,Z1758⟩,⟨(R u57 Z2512 57),(R Z6762 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7252 u28 28),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4040 u12 12) u76 76),(R Z7285 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4894 u12 12) u76 76),(R Z7840 u116 116),(R u65 Z849 65)⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),Z6790,(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,Z4400,Z7435,Z247⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),Z5051,(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u110 Z1955 110),Z5687,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),Z6885,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4736 u12 12) u76 76) u91 91),Z7620,(R u65 Z415 65)⟩,⟨(R u82 Z1328 82),(R Z5383 u107 107),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u57 Z2089 57),Z5778,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,(R Z7007 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z657,(R (R Z4830 u12 12) u76 76),(R Z7743 u28 28),Z657⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5469 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2401,Z5869,Z2401,Z2401⟩,⟨Z3649,(R Z7150 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4092,(R Z7322 u28 28),(R u65 Z31 65)⟩,⟨(R u82 Z908 82),Z4950,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1828,(R Z5621 u107 107),Z1828,Z1828⟩,⟨Z2669,Z6822,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),Z4472,(R Z7457 u44 44),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5264,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z5706,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z6907 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4771 u12 12) u76 76),Z7654,(R Z462 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5403,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2164,(R Z5796 u107 107),Z2164,Z2164⟩,⟨Z3412,Z7047,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4846 u12 12) u76 76),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5488 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2437,(R Z6729 u116 116),Z2437,Z2437⟩,⟨Z3754,Z7179,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4268,(R (R Z7358 u28 28) u44 44),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 Z1004 84),Z4990,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1867 u116 116),Z5646,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R Z6844 u28 28) u44 44),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),Z4583,(R Z7486 u116 116),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),(R Z5317 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,Z5728,Z2042,Z2042⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6936 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4793 u12 12) u76 76),(R Z7692 u28 28),(R Z515 u12 12)⟩,⟨Z1557,(R Z5429 u91 91),Z1557,Z1557⟩,⟨(R (R Z2290 u76 76) u107 107),Z5820,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3470,Z7070,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4862 u12 12) u76 76),(R Z7787 u44 44),(R u71 Z746 71)⟩,⟨Z1740,Z5514,Z1740,Z1740⟩,⟨(R u110 Z2482 110),Z6749,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7227,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4328 u91 91),(R Z7384 u44 44),(R Z163 u12 12)⟩,⟨Z1044,(R Z5023 u107 107),Z1044,Z1044⟩,⟨Z1920,Z5667,Z1920,Z1920⟩,⟨(R u119 Z2863 119),Z6863,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u71 Z361 71),Z4672,(R Z7592 u28 28),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),Z5355,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2069,(R Z5754 u107 107),Z2069,Z2069⟩,⟨(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),(R Z6980 u116 116),(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z625,(R (R (R Z4809 u12 12) u76 76) u91 91),(R Z7716 u116 116),Z625⟩,⟨(R Z1600 u91 91),(R Z5451 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u110 Z2330 110),Z5846,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3546,Z7122,Z3546,Z3546⟩⟩,⟨⟨Z798,(R (R Z4878 u12 12) u76 76),(R Z7812 u44 44),Z798⟩,⟨Z1762,Z5550,Z1762,Z1762⟩,⟨(R u57 Z2522 57),Z6768,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨(R (R Z4012 u12 12) u76 76),Z7259,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4046 u12 12) u76 76),Z7295,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4898 u12 12) u76 76),(R (R Z7849 u44 44) u116 116),(R u65 Z856 65)⟩,⟨Z1803,Z5604,Z1803,Z1803⟩,⟨Z2623,(R Z6808 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z268,Z4416,(R Z7442 u116 116),Z268⟩,⟨Z1105,Z5204,Z1105,Z1105⟩,⟨Z1963,Z5693,Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4741 u12 12) u76 76),(R (R Z7628 u44 44) u116 116),(R u65 Z424 65)⟩,⟨Z1358,(R Z5388 u107 107),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z5783,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4834 u12 12) u76 76),(R Z7749 u28 28),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5474 u91 91) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2405,Z6715,Z2405,Z2405⟩,⟨Z3665,Z7155,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z4116,(R Z7333 u28 28),Z35⟩,⟨Z928,(R Z4955 u91 91),Z928,Z928⟩,⟨Z1837,Z5627,Z1837,Z1837⟩,⟨Z2677,Z6830,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z316 7),Z4482,Z7462,(R u7 Z316 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5275,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u71 Z2018 71),Z5711,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6919,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,(R (R Z4776 u12 12) u76 76),(R Z7665 u116 116),Z483⟩,⟨Z1484,Z5408,Z1484,Z1484⟩,⟨(R u110 Z2175 110),(R Z5803 u107 107),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3424,Z7055,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4850 u12 12) u76 76) u107 107),Z7771,(R u7 Z716 7)⟩,⟨Z1706,(R Z5493 u91 91),Z1706,Z1706⟩,⟨(R Z2450 u107 107),Z6735,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3794,Z7190,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4280 u107 107),Z7364,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 Z1013 84),Z4996,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R u119 Z2761 119),Z6849,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4596 u107 107),Z7570,(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),(R Z5321 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2053,Z5737,Z2053,Z2053⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z6940,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4797 u12 12) u76 76),Z7697,(R (R Z541 u76 76) u107 107)⟩,⟨Z1566,(R Z5436 u91 91),Z1566,Z1566⟩,⟨(R Z2294 u76 76),Z5826,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3498,Z7074,Z3498,Z3498⟩⟩,⟨⟨Z754,(R (R Z4866 u12 12) u76 76),(R (R Z7792 u44 44) u116 116),Z754⟩,⟨Z1746,Z5521,Z1746,Z1746⟩,⟨Z2489,(R Z6754 u28 28),Z2489,Z2489⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),Z7241,(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4340 u91 91),(R (R Z7393 u44 44) u116 116),(R u84 Z179 84)⟩,⟨Z1051,Z5034,Z1051,Z1051⟩,⟨Z1924,(R Z5672 u107 107),Z1924,Z1924⟩,⟨(R u119 Z2868 119),(R Z6867 u116 116),(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u71 Z365 71),Z4692,Z7599,(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R Z5364 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2073,Z5761,Z2073,Z2073⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6990 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z637,(R (R Z4813 u12 12) u76 76),(R Z7721 u116 116),Z637⟩,⟨(R Z1604 u91 91),(R (R Z5455 u91 91) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2347 u125 125),Z5852,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3608,(R Z7130 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4882 u12 12) u76 76),(R Z7819 u44 44),(R Z806 u76 76)⟩,⟨Z1766,Z5571,Z1766,Z1766⟩,⟨(R u121 Z2541 121),Z6772,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4018 u12 12) u76 76),Z7266,(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4024 u12 12) u76 76),(R Z7274 u44 44),(R u1 Z5 1)⟩,⟨Z811,(R (R Z4887 u12 12) u76 76),(R Z7825 u116 116),Z811⟩,⟨Z1773,Z5587,Z1773,Z1773⟩,⟨(R u121 Z2550 121),Z6780,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4364 u91 91),Z7417,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z5043,Z1070,Z1070⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5679 u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u119 Z2875 119),(R Z6874 u44 44),(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨(R u71 Z370 71),Z4716,(R Z7610 u116 116),(R u71 Z370 71)⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),Z5374,(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2078,Z5767,Z2078,Z2078⟩,⟨Z3321,(R (R Z6997 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨Z647,(R (R Z4823 u12 12) u76 76),(R Z7735 u28 28),Z647⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5462 u91 91),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5858,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3633,(R (R Z7135 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4072,Z7300,(R u65 Z24 65)⟩,⟨(R u82 Z899 82),(R (R Z4903 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1817 u107 107),Z5611,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u119 Z2656 119),Z6813,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z288,Z4431,(R Z7448 u28 28),Z288⟩,⟨(R u7 Z1132 7),(R Z5221 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z5698,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R (R Z4747 u12 12) u76 76),Z7637,Z436⟩,⟨Z1433,Z5393,Z1433,Z1433⟩,⟨Z2136,(R Z5789 u107 107),Z2136,Z2136⟩,⟨Z3380,Z7022,Z3380,Z3380⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4839 u12 12) u76 76),(R (R Z7755 u28 28) u44 44),(R u110 Z685 110)⟩,⟨(R u1 Z1672 1),(R (R Z5479 u91 91) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,Z6722,Z2413,Z2413⟩,⟨Z3690,(R Z7163 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,Z7350,(R u1 Z42 1)⟩,⟨Z943,Z4966,Z943,Z943⟩,⟨Z1851,Z5633,Z1851,Z1851⟩,⟨(R Z2690 u20 20),(R Z6835 u44 44),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4504,(R Z7472 u116 116),(R u71 Z321 71)⟩,⟨Z1184,Z5301,Z1184,Z1184⟩,⟨Z2030,(R Z5717 u107 107),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z6925,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4786 u12 12) u76 76),(R Z7674 u44 44),(R Z489 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5417,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2209,(R Z5810 u107 107),Z2209,Z2209⟩,⟨Z3441,Z7060,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4855 u12 12) u76 76),(R Z7778 u44 44),(R u7 Z725 7)⟩,⟨Z1724,(R Z5502 u91 91),Z1724,Z1724⟩,⟨Z2463,Z6741,Z2463,Z2463⟩,⟨Z3866,(R Z7200 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4300,Z7372,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,Z5005,Z1027,Z1027⟩,⟨Z1897,Z5659,Z1897,Z1897⟩,⟨(R u119 Z2854 119),(R Z6854 u116 116),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u7 Z338 7),Z4643,Z7581,(R u7 Z338 7)⟩,⟨(R u84 Z1226 84),Z5338,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2058,Z5745,Z2058,Z2058⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6961 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z609,(R (R (R Z4802 u12 12) u76 76) u91 91),Z7705,Z609⟩,⟨Z1581,(R Z5443 u91 91),Z1581,Z1581⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5834,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z7080 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z778,(R (R (R Z4871 u12 12) u76 76) u107 107),Z7800,Z778⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨(R Z2505 u128 128),Z6759,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R Z4000 u12 12) u76 76),(R Z7246 u116 116),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4031 u12 12) u76 76),(R Z7279 u44 44),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z4891 u12 12) u76 76),(R Z7833 u44 44),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1787,Z5592,Z1787,Z1787⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6787,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4380,Z7428,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,Z5047,Z1075,Z1075⟩,⟨Z1951,Z5684,Z1951,Z1951⟩,⟨Z2897,(R (R Z6879 u44 44) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),Z4732,(R Z7616 u116 116),(R u1 Z392 1)⟩,⟨(R u82 Z1316 82),Z5380,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2082,Z5774,Z2082,Z2082⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4827 u12 12) u76 76),(R (R Z7739 u28 28) u116 116),Z652⟩,⟨Z1638,(R Z5466 u91 91),Z1638,Z1638⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5864,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4088 u107 107),(R Z7305 u116 116),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4946,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1822,(R Z5617 u107 107),Z1822,Z1822⟩,⟨(R Z2663 u116 116),Z6818,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z297,Z4464,Z7454,Z297⟩,⟨(R u7 Z1143 7),Z5250,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z5702,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6899 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z458,(R (R Z4768 u12 12) u76 76),(R (R Z7648 u28 28) u44 44),Z458⟩,⟨Z1447,Z5399,Z1447,Z1447⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5793 u107 107),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3386,(R (R Z7032 u44 44) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4843 u12 12) u76 76),(R Z7760 u28 28),(R u110 Z696 110)⟩,⟨(R u65 Z1694 65),(R Z5484 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2427,Z6726,Z2427,Z2427⟩,⟨Z3750,(R Z7170 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4256 u91 91),(R Z7355 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4982 u107 107),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1859,Z5641,Z1859,Z1859⟩,⟨Z2738,(R Z6841 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),Z4548,(R Z7481 u116 116),(R u71 Z326 71)⟩,⟨(R Z1204 u20 20),Z5312,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2036,(R Z5723 u107 107),Z2036,Z2036⟩,⟨(R u121 Z3045 121),(R Z6930 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,(R (R (R Z4790 u12 12) u76 76) u107 107),(R Z7689 u28 28),Z493⟩,⟨Z1553,(R Z5424 u91 91),Z1553,Z1553⟩,⟨Z2282,(R Z5816 u107 107),Z2282,Z2282⟩,⟨Z3447,(R Z7064 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R Z7783 u44 44),(R u71 Z740 71)⟩,⟨Z1734,Z5509,Z1734,Z1734⟩,⟨(R (R (R Z2479 u44 44) u64 64) u176 176),Z6745,(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z2479 u44 44) u64 64) u176 176)⟩,⟨(R (R Z3973 u12 12) u76 76),Z7220,(R (R Z3973 u12 12) u76 76),(R (R Z3973 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4320 u91 91),(R Z7379 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z5011,Z1034,Z1034⟩,⟨Z1911,Z5664,Z1911,Z1911⟩,⟨(R u119 Z2859 119),(R Z6859 u44 44),(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u7 Z342 7),Z4654,(R Z7589 u28 28),(R u7 Z342 7)⟩,⟨Z1235,Z5348,Z1235,Z1235⟩,⟨Z2064,Z5750,Z2064,Z2064⟩,⟨(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),(R Z6967 u44 44),(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z620,(R (R (R Z4806 u12 12) u76 76) u91 91),Z7713,Z620⟩,⟨Z1589,(R Z5447 u91 91),Z1589,Z1589⟩,⟨(R u110 Z2323 110),Z5841,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3522,(R Z7108 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z7808 u44 44),(R Z783 u12 12)⟩,⟨Z1759,Z5531,Z1759,Z1759⟩,⟨(R u57 Z2516 57),Z6764,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R (R Z4008 u12 12) u76 76),(R (R Z7253 u28 28) u44 44),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4042 u12 12) u76 76),(R Z7287 u44 44),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4895 u12 12) u76 76),(R Z7843 u44 44),(R u65 Z851 65)⟩,⟨Z1792,Z5598,Z1792,Z1792⟩,⟨(R u82 Z2596 82),(R Z6791 u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z261,Z4404,Z7437,Z261⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),Z5052,(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z1957,Z5688,Z1957,Z1957⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6886,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4738 u12 12) u76 76),(R Z7621 u116 116),(R u65 Z418 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5384 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u57 Z2091 57),Z5779,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3355,Z7009,Z3355,Z3355⟩⟩,⟨⟨Z663,(R (R Z4831 u12 12) u76 76),(R (R Z7744 u28 28) u44 44),Z663⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5471 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2402,Z5871,Z2402,Z2402⟩,⟨Z3651,Z7152,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4094,Z7323,(R u65 Z32 65)⟩,⟨(R u82 Z909 82),(R Z4952 u91 91),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1830,(R Z5624 u107 107),Z1830,Z1830⟩,⟨Z2671,Z6823,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z305 7),Z4474,Z7458,(R u7 Z305 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5266,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u71 Z2012 71),Z5707,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6910,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4773 u12 12) u76 76),Z7657,(R Z466 u12 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5404,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2166,(R Z5797 u107 107),Z2166,Z2166⟩,⟨Z3413,(R Z7049 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4847 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5489 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2443,Z6731,Z2443,Z2443⟩,⟨Z3756,Z7182,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4270,(R Z7359 u28 28),(R u65 Z68 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z4992,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R Z1868 u116 116),Z5649,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6845 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),Z4584,Z7567,(R u71 Z330 71)⟩,⟨(R Z1208 u20 20),(R (R Z5318 u91 91) u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2044,Z5731,Z2044,Z2044⟩,⟨Z3071,Z6937,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4794 u12 12) u76 76),(R (R Z7693 u28 28) u44 44),(R Z518 u12 12)⟩,⟨Z1558,(R Z5431 u91 91),Z1558,Z1558⟩,⟨(R (R Z2291 u76 76) u107 107),Z5821,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3471,Z7071,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4863 u12 12) u76 76),Z7788,(R u71 Z748 71)⟩,⟨Z1741,Z5515,Z1741,Z1741⟩,⟨(R u110 Z2484 110),Z6751,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7230,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4332 u91 91),(R Z7386 u116 116),(R Z164 u20 20)⟩,⟨Z1046,(R Z5025 u107 107),Z1046,Z1046⟩,⟨Z1921,Z5668,Z1921,Z1921⟩,⟨(R u119 Z2864 119),Z6864,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u71 Z362 71),Z4674,(R (R Z7593 u28 28) u44 44),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5356,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2070,(R Z5757 u107 107),Z2070,Z2070⟩,⟨(R u119 Z3254 119),Z6983,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z628,(R (R (R Z4810 u12 12) u76 76) u91 91),Z7718,Z628⟩,⟨(R Z1601 u91 91),(R Z5452 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2332,Z5848,Z2332,Z2332⟩,⟨Z3547,(R Z7124 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z800,(R (R Z4879 u12 12) u76 76),(R (R Z7813 u44 44) u116 116),Z800⟩,⟨Z1763,(R Z5558 u107 107),Z1763,Z1763⟩,⟨(R u57 Z2524 57),(R Z6769 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7261 u44 44),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4048 u12 12) u76 76),Z7296,(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z891 82) 84),(R (R Z4899 u12 12) u76 76),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨(R Z1813 u107 107),Z5606,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2635 u55 55) u179 179),Z6809,(R (R Z2635 u55 55) u179 179),(R (R Z2635 u55 55) u179 179)⟩⟩,⟨⟨Z269,Z4420,(R Z7444 u28 28),Z269⟩,⟨(R u82 Z1108 82),Z5206,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u110 Z1965 110),Z5694,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2940 57),(R Z6891 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z7630 u116 116),(R u65 Z427 65)⟩,⟨Z1360,(R Z5389 u107 107),Z1360,Z1360⟩,⟨(R u121 Z2119 121),Z5784,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z7017,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4835 u12 12) u76 76),(R (R Z7750 u28 28) u44 44),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1659,(R (R Z5475 u91 91) u107 107),Z1659,Z1659⟩,⟨Z2406,Z6716,Z2406,Z2406⟩,⟨Z3666,(R Z7156 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4120,Z7337,(R u1 Z36 1)⟩,⟨Z935,(R Z4960 u91 91),Z935,Z935⟩,⟨Z1845,Z5628,Z1845,Z1845⟩,⟨Z2678,Z6831,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z317 7),Z4489,(R Z7466 u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5276,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5712,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,(R (R Z4777 u12 12) u76 76),Z7667,Z485⟩,⟨Z1485,Z5411,Z1485,Z1485⟩,⟨Z2177,(R Z5805 u107 107),Z2177,Z2177⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4851 u12 12) u76 76),Z7773,(R u7 Z719 7)⟩,⟨Z1712,(R Z5494 u91 91),Z1712,Z1712⟩,⟨Z2451,Z6736,Z2451,Z2451⟩,⟨Z3795,Z7191,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z88,Z4284,Z7367,Z88⟩,⟨(R (R u84 Z1021 84) u116 116),Z4997,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1879,(R Z5654 u107 107),Z1879,Z1879⟩,⟨Z2764,Z6850,Z2764,Z2764⟩⟩,⟨⟨Z334,(R Z4608 u107 107),Z7572,Z334⟩,⟨(R u84 Z1221 84),(R Z5323 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2054,Z5738,Z2054,Z2054⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z6941,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4798 u12 12) u76 76),Z7698,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1574,(R Z5437 u91 91),Z1574,Z1574⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨Z3500,Z7075,Z3500,Z3500⟩⟩,⟨⟨Z758,(R (R Z4867 u12 12) u76 76),(R Z7794 u116 116),Z758⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨(R u110 Z2491 110),Z6755,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),Z7242,(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4344 u91 91),(R Z7395 u116 116),(R u84 Z186 84)⟩,⟨Z1054,Z5036,Z1054,Z1054⟩,⟨Z1925,(R Z5673 u107 107),Z1925,Z1925⟩,⟨(R u119 Z2869 119),Z6869,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u71 Z366 71),Z4696,(R Z7601 u44 44),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z5366,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,Z5762,Z2074,Z2074⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z638,(R (R Z4814 u12 12) u76 76),(R Z7727 u44 44),Z638⟩,⟨(R Z1605 u91 91),(R Z5457 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5854,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3609,(R Z7131 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4883 u12 12) u76 76),Z7820,(R Z807 u76 76)⟩,⟨Z1767,Z5575,Z1767,Z1767⟩,⟨(R u121 Z2542 121),Z6773,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4019 u12 12) u76 76),Z7267,(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4026 u12 12) u76 76),Z7275,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z4888 u12 12) u76 76),(R Z7827 u44 44),(R u1 Z823 1)⟩,⟨Z1777,Z5588,Z1777,Z1777⟩,⟨(R u121 Z2551 121),Z6782,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4368 u91 91),Z7418,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z5044,Z1072,Z1072⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5680,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u119 Z2876 119),Z6875,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z386,Z4720,Z7613,Z386⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5375,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2079,Z5770,Z2079,Z2079⟩,⟨Z3322,(R (R Z6999 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z649,(R (R Z4824 u12 12) u76 76),(R Z7736 u28 28),Z649⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5463 u91 91),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5859,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3635,Z7139,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4076,Z7301,(R u65 Z25 65)⟩,⟨(R u84 (R u82 Z901 82) 84),Z4925,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨(R u119 Z2657 119),(R Z6814 u44 44),(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z294,Z4448,(R (R Z7449 u28 28) u44 44),Z294⟩,⟨(R u7 Z1135 7),Z5222,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z5699,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6896,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z440,(R (R Z4748 u12 12) u76 76),Z7640,Z440⟩,⟨(R u84 Z1435 84),Z5395,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2145,(R Z5790 u107 107),Z2145,Z2145⟩,⟨Z3382,(R Z7023 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z689,(R (R (R Z4840 u12 12) u76 76) u107 107),(R Z7756 u28 28),Z689⟩,⟨(R Z1680 u161 161),(R (R Z5480 u91 91) u107 107),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2423,Z6723,Z2423,Z2423⟩,⟨Z3691,(R Z7165 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4236,(R Z7351 u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z4967,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1853,Z5637,Z1853,Z1853⟩,⟨(R Z2691 u20 20),Z6836,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4508,Z7474,(R u71 Z322 71)⟩,⟨Z1196,Z5305,Z1196,Z1196⟩,⟨Z2032,(R Z5718 u107 107),Z2032,Z2032⟩,⟨(R u57 Z3032 57),Z6926,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4787 u12 12) u76 76),Z7675,(R Z490 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5419 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2210 u44 44) u171 171),(R Z5812 u107 107),(R (R Z2210 u44 44) u171 171),(R (R Z2210 u44 44) u171 171)⟩,⟨Z3443,Z7061,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4856 u12 12) u76 76),Z7779,(R u71 Z733 71)⟩,⟨Z1726,(R Z5504 u91 91),Z1726,Z1726⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6742,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3868,Z7215,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4304,(R Z7375 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,Z5006,Z1028,Z1028⟩,⟨Z1903,Z5660,Z1903,Z1903⟩,⟨(R u119 Z2855 119),Z6856,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u7 Z339 7),Z4644,Z7582,(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),Z5340,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2059,Z5746,Z2059,Z2059⟩,⟨(R (R Z3121 u116 116) u122 122),Z6962,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z611,(R (R (R Z4803 u12 12) u76 76) u91 91),Z7706,Z611⟩,⟨Z1582,(R Z5444 u91 91),Z1582,Z1582⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5836,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3517,(R Z7097 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z7801 u116 116),(R Z779 u12 12)⟩,⟨Z1755,Z5528,Z1755,Z1755⟩,⟨Z2507,(R Z6760 u44 44),Z2507,Z2507⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7250 u28 28),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4032 u12 12) u76 76),Z7280,(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z4892 u12 12) u76 76),Z7834,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1788,Z5595,Z1788,Z1788⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z6788,(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,Z7431,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5048,Z1076,Z1076⟩,⟨(R u110 Z1952 110),Z5685,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R Z6881 u116 116),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4734 u12 12) u76 76),Z7618,(R u1 Z395 1)⟩,⟨Z1317,Z5381,Z1317,Z1317⟩,⟨Z2083,Z5775,Z2083,Z2083⟩,⟨Z3351,(R Z7005 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z653,(R (R Z4828 u12 12) u76 76),(R Z7741 u28 28),Z653⟩,⟨Z1640,(R Z5467 u91 91),Z1640,Z1640⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5865,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3645,Z7147,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4090,Z7320,(R u65 Z29 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4948,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1824,(R Z5618 u107 107),Z1824,Z1824⟩,⟨Z2667,Z6820,Z2667,Z2667⟩⟩,⟨⟨Z298,Z4468,Z7455,Z298⟩,⟨(R u7 Z1146 7),Z5252,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5703,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6901,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R (R (R Z4769 u12 12) u76 76) u91 91),(R (R Z7650 u28 28) u116 116),Z459⟩,⟨Z1461,Z5401,Z1461,Z1461⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z5794 u107 107),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3388,(R Z7034 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4844 u12 12) u76 76),(R (R Z7761 u28 28) u116 116),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5486 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2430,(R Z6727 u44 44),Z2430,Z2430⟩,⟨Z3752,Z7173,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4264,(R Z7356 u28 28),(R u65 Z65 65)⟩,⟨(R u84 (R u82 Z999 82) 84),Z4984,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1862,Z5642,Z1862,Z1862⟩,⟨(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R Z6842 u28 28),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),Z4560,(R Z7483 u44 44),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z5315 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2038,(R Z5724 u107 107),Z2038,Z2038⟩,⟨(R u121 Z3046 121),Z6934,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z509,(R (R Z4791 u12 12) u76 76),(R Z7690 u28 28),Z509⟩,⟨Z1554,(R Z5425 u91 91),Z1554,Z1554⟩,⟨Z2285,Z5817,Z2285,Z2285⟩,⟨Z3449,(R Z7066 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4860 u12 12) u76 76),Z7784,(R u71 Z742 71)⟩,⟨Z1735,Z5511,Z1735,Z1735⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z6746 u116 116),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R (R Z3974 u12 12) u76 76),Z7221,(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4322 u91 91),(R Z7381 u116 116),Z141⟩,⟨Z1038,Z5015,Z1038,Z1038⟩,⟨Z1914,Z5665,Z1914,Z1914⟩,⟨(R u119 Z2860 119),Z6860,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u7 Z343 7),Z4666,(R Z7590 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5352,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,Z5752,Z2067,Z2067⟩,⟨(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),Z6973,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z621,(R (R (R Z4807 u12 12) u76 76) u91 91),(R Z7714 u44 44),Z621⟩,⟨Z1594,(R Z5448 u91 91),Z1594,Z1594⟩,⟨(R u110 Z2325 110),Z5842,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3524,Z7112,Z3524,Z3524⟩⟩,⟨⟨Z787,(R (R Z4876 u12 12) u76 76),Z7809,Z787⟩,⟨Z1760,Z5540,Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z6766,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7254 u28 28),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4043 u12 12) u76 76),(R (R Z7288 u44 44) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z4896 u12 12) u76 76),(R (R Z7844 u44 44) u116 116),(R u65 Z853 65)⟩,⟨Z1794,(R Z5599 u107 107),Z1794,Z1794⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6806,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z265,Z4408,Z7438,Z265⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),Z5053,(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u110 Z1959 110),Z5691,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u119 Z2914 119),Z6888,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4739 u12 12) u76 76),(R Z7625 u116 116),(R u65 Z421 65)⟩,⟨Z1353,(R Z5386 u107 107),Z1353,Z1353⟩,⟨(R u57 Z2095 57),Z5781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,Z7010,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4832 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5472 u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2403,Z6713,Z2403,Z2403⟩,⟨Z3661,Z7153,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4095,Z7326,(R u65 Z33 65)⟩,⟨(R u82 Z910 82),(R Z4953 u91 91),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1831,Z5625,Z1831,Z1831⟩,⟨Z2672,Z6824,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z306 7),Z4476,(R Z7459 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5271,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5709,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨Z472,(R (R Z4774 u12 12) u76 76),(R Z7658 u116 116),Z472⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5406,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u110 Z2169 110),(R Z5799 u107 107),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3415,(R Z7051 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4848 u12 12) u76 76),Z7769,(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5490 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u107 107),Z6732,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3757,(R Z7184 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4272,(R (R Z7360 u28 28) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z4994,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R Z1869 u116 116),Z5650,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 Z2757 119),(R (R Z6846 u28 28) u116 116),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4592 u107 107),(R Z7568 u28 28),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),(R Z5319 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2047,Z5734,Z2047,Z2047⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z6938,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z519,(R (R Z4795 u12 12) u76 76),(R Z7694 u28 28),Z519⟩,⟨Z1560,(R Z5433 u91 91),Z1560,Z1560⟩,⟨(R (R Z2292 u76 76) u107 107),Z5822,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3472,(R Z7072 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4864 u12 12) u76 76),(R Z7789 u116 116),(R u71 Z749 71)⟩,⟨Z1743,Z5516,Z1743,Z1743⟩,⟨Z2485,Z6752,Z2485,Z2485⟩,⟨(R (R Z3986 u12 12) u76 76),Z7232,(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4335 u91 91) u107 107),(R Z7390 u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1047,(R Z5027 u107 107),Z1047,Z1047⟩,⟨Z1922,Z5669,Z1922,Z1922⟩,⟨(R u119 Z2865 119),(R Z6865 u44 44),(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u71 Z363 71),Z4686,(R Z7594 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),Z5357,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,(R Z5759 u107 107),Z2071,Z2071⟩,⟨(R u119 Z3255 119),Z6986,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z631,(R (R (R Z4811 u12 12) u76 76) u91 91),(R Z7719 u44 44),Z631⟩,⟨(R Z1602 u91 91),(R Z5453 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2334,Z5850,Z2334,Z2334⟩,⟨Z3550,(R Z7128 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z804,(R (R Z4880 u12 12) u76 76),(R Z7815 u116 116),Z804⟩,⟨Z1764,Z5564,Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z6770,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R (R Z4015 u12 12) u76 76) u107 107),Z7262,(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R Z7297 u28 28),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z892 82) 84),(R (R Z4900 u12 12) u76 76),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1814,Z5607,Z1814,Z1814⟩,⟨(R u119 Z2651 119),Z6810,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z270,Z4423,(R Z7445 u28 28),Z270⟩,⟨(R u82 Z1114 82),(R Z5208 u91 91),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u110 Z1968 110),Z5695,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4744 u12 12) u76 76),(R Z7633 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5390,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2126 121),Z5785,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,(R Z7018 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z679,(R (R Z4836 u12 12) u76 76),(R Z7751 u28 28),Z679⟩,⟨(R u1 Z1663 1),(R (R Z5476 u91 91) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z6718,Z2407,Z2407⟩,⟨Z3668,Z7158,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4192,Z7344,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z4961 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1846,Z5630,Z1846,Z1846⟩,⟨Z2680,Z6832,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),Z4490,Z7468,(R u71 Z318 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5281 u107 107),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u71 Z2021 71),Z5713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,(R (R Z4782 u12 12) u76 76),Z7668,Z486⟩,⟨Z1487,Z5412,Z1487,Z1487⟩,⟨(R u110 Z2180 110),(R Z5806 u107 107),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3427,Z7057,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4852 u12 12) u76 76),(R Z7774 u116 116),(R u7 Z720 7)⟩,⟨Z1713,(R Z5497 u91 91),Z1713,Z1713⟩,⟨(R Z2452 u107 107),(R Z6738 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3800,(R Z7192 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4288,(R Z7368 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4999,Z1023,Z1023⟩,⟨Z1885,Z5655,Z1885,Z1885⟩,⟨(R (R Z2770 u118 118) u125 125),Z6851,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4616 u107 107),Z7575,(R u7 Z335 7)⟩,⟨Z1222,(R Z5325 u91 91),Z1222,Z1222⟩,⟨Z2055,Z5740,Z2055,Z2055⟩,⟨Z3107,(R Z6942 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z4799 u12 12) u76 76) u91 91),Z7699,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1577,(R Z5438 u91 91),Z1577,Z1577⟩,⟨Z2308,Z5831,Z2308,Z2308⟩,⟨Z3501,Z7076,Z3501,Z3501⟩⟩,⟨⟨Z772,(R (R (R Z4868 u12 12) u76 76) u107 107),Z7797,Z772⟩,⟨Z1750,(R Z5523 u107 107),Z1750,Z1750⟩,⟨(R u110 Z2493 110),Z6756,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R (R Z3996 u12 12) u76 76),Z7243,(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4348 u91 91),Z7412,(R Z189 u76 76)⟩,⟨Z1058,Z5038,Z1058,Z1058⟩,⟨Z1928,(R Z5674 u107 107),Z1928,Z1928⟩,⟨(R u119 Z2872 119),(R Z6870 u44 44),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u71 Z367 71),Z4702,Z7605,(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z5369,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2075,Z5763,Z2075,Z2075⟩,⟨Z3318,(R Z6994 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z641,(R (R (R Z4817 u12 12) u76 76) u107 107),(R (R Z7728 u44 44) u116 116),Z641⟩,⟨Z1606,(R Z5458 u91 91),Z1606,Z1606⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5855,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3611,(R Z7132 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z808,(R (R Z4884 u12 12) u76 76),(R Z7821 u116 116),Z808⟩,⟨Z1768,Z5576,Z1768,Z1768⟩,⟨(R u121 Z2544 121),Z6774,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7270 u116 116),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37848 ok37848)
