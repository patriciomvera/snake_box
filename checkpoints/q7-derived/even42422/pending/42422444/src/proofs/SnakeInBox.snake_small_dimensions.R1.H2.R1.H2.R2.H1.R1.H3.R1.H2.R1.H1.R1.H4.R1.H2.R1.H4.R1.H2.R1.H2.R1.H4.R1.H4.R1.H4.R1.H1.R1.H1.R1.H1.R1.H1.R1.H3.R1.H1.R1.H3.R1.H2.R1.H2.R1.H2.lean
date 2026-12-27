import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 7305793448880598712356) (lf 57349)) (node (lf 15235113123) (lf 8486403079600620503068) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 9150611991234194735176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 8191246156226359771144) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 900799099506311300) (lf 3473785) (lf 7969930297422576746566) (lf 900799099506311300)) (node (lf 11068262641749675245580) (lf 13422362664) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 113263322349706) (lf 1144040757645852758) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007735) (lf 675621310113693716) (lf 1007735) (lf 1007735))) (node (node (lf 936845489248239752) (lf 1026915282100977708) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 9150485875051465343020) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 1103503967650562116) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941693) (lf 7305793440084505690132) (lf 1941693) (lf 1941693))) (node (node (lf 10671595675) (lf 9329000534) (lf 10671595675) (lf 10671595675)) (node (lf 96114251527134608588390430) (lf 1116992771199778870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 792708304429383688) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 8781623039076013375510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138823) (lf 3539285) (lf 936849888703545382) (lf 1138823)) (node (lf 1026915284114751620) (lf 954848890023739420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927851487757353094) (lf 15301640278) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500754985) (lf 6272559594774731063308) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 116554004594728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 1144050653250650218) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 900825483422728203) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 981879282807259180) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 7969624018563054534664) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203706269886) (lf 999880488116797460) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10478164982626875818004) (lf 1117019160754192486) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140200551833759) (lf 900825485704495168) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967087321) (lf 7674584199774221926408) (lf 14967087321) (lf 14967087321)) (node (lf 3408169) (lf 972867685371379744) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 7674728336952530599984) (lf 2483134469)) (node (lf 1035927981061849222) (lf 9371981903129110954012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 16643981418) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 6272586616372495335436) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187979) (lf 1026906486276390940) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1035953265466703912) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 675621316220600340) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 909808493555613716) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558702747780) (lf 1117002668079775816) (lf 116558702747780) (lf 116558702747780)) (node (lf 12886417590) (lf 9372062976718496792620) (lf 12886417590) (lf 12886417590)) (node (lf 14564368585) (lf 8191020976244990836744) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 7010501420816051503126) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 1116978477548240924) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1116998268757917760) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 6494019600652427411464) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 891820483057057824) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3506539) (lf 972888582535184458) (lf 1105927)) (node (lf 10920940892388331913224) (lf 864791188308672552) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 119310502125705) (lf 9371972926716181774420) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 972854491231813644) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 125351036780551) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 9150404810258172526636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 16443179040) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 6494001592850987663380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959255) (lf 16643981323) (lf 5972959255) (lf 5972959255)) (node (lf 104466222497946) (lf 119858981978166) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610245001371) (lf 675614717875765256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 1071957876451164182) (lf 3277079) (lf 3277079))) (node (node (lf 4362346513) (lf 8412535038512355262492) (lf 4362346513) (lf 4362346513)) (node (lf 46734143692867) (lf 8412670170690432434248) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134568226422339960868) (lf 936849886690279432) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3473729) (lf 747687705076613156) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 7969885242734605287460) (lf 548869)) (node (lf 6778298403) (lf 116558702215196) (lf 6778298403) (lf 6778298403)) (node (lf 56629748359235) (lf 9371981927318366765128) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 909801898499457032) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1138699) (lf 3219847) (lf 972891875701358672) (lf 1138699)) (node (lf 11068532859376786243596) (lf 1026930672914726952) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 1026940568922259546) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 828744804740546580) (lf 1007715) (lf 1007715))) (node (node (lf 5570207763) (lf 94565113888779) (lf 5570207763) (lf 5570207763)) (node (lf 20669939732) (lf 119858310889516) (lf 20669939732) (lf 20669939732)) (node (lf 119311307415701) (lf 134704133898320) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7453376399873705295892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579283) (lf 1026940568519524363) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 981884781439172662) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418639) (lf 909801896485847048) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244321) (lf 101165404782618) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3359067) (lf 1071957877524906022) (lf 1204363)) (node (lf 1368103) (lf 1026906483659030556) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 17046683734) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731139051561) (lf 7231790286609372577804) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 86321394720901) (lf 774704900767711243) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 116555346772008) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1103464381204840456) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 7969687075554907602964) (lf 1728691) (lf 1728691))) (node (node (lf 1946329093) (lf 105562445103168) (lf 1946329093) (lf 1946329093)) (node (lf 135802102669463) (lf 1144008871808516140) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 666607513789169672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 8191048005539336503318) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 1144050654123114616) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 119859653066816) (lf 175926223028272) (lf 175926223028272)) (node (lf 122060556402896) (lf 6272640657369000624136) (lf 122060556402896) (lf 122060556402896)) (node (lf 3309867) (lf 972868784883023904) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 936845486496284720) (lf 4630814725)) (node (lf 22542605918217) (lf 819749693805658152) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1026937269984608340) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941677) (lf 7305604284502109274124) (lf 1941677) (lf 1941677))) (node (node (lf 1695889) (lf 1116978478823964700) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1117019159478976552) (lf 12819226795) (lf 12819226795)) (node (lf 14027399313) (lf 1103473178103300116) (lf 14027399313) (lf 14027399313)) (node (lf 17114800375) (lf 81370840039444) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838921751) (lf 14228217940) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 8486367065097252634678) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 6051207670890045292552) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244301) (lf 6494001593950499291158) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 94568469331996) (lf 6375596055) (lf 6375596055)) (node (lf 97322144410151951708749891) (lf 8486529200181396406336) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007331) (lf 7969759126551875895304) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 909835981346619424) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3309935) (lf 118759604682840) (lf 581639)) (node (lf 10994736874783047434250) (lf 981884780365135912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311039013001) (lf 1144030862041235540) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773452495) (lf 7453250294686092181516) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731785) (lf 9329000488) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 864785692227010604) (lf 12953460911) (lf 12953460911)) (node (lf 51132995625029) (lf 1103489671851704356) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905573990584) (lf 7305676346494193844244) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5972860937) (lf 116554004594699) (lf 5972860937) (lf 5972860937)) (node (lf 1548461) (lf 139650191573046) (lf 1548461) (lf 1548461)) (node (lf 999920078253801626) (lf 6125012661583527231496) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424537) (lf 7305793441184017317910) (lf 3424537) (lf 3424537))) (node (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 9371900862525073948744) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260036) (lf 1071957875511640072) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195205) (lf 7969786163542802956324) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 828759099599880230) (lf 286739)) (node (lf 3020201989) (lf 126454307012636) (lf 3020201989) (lf 3020201989)) (node (lf 56630687948871) (lf 14227783764) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 972852293282758664) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 614411) (lf 3441021) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 14227767336) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1117012562409242714) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 8191029990041315360788) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 136350985551916) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 5682227753418909384712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 115457101795695841518534718) (lf 891794097059708948) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286173) (lf 1117012563684425818) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 9371981917422762115126) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658223678075989245982) (lf 74773770272776) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309861) (lf 936833390257373210) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3490139) (lf 828759099868315690) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 8412697168098940895260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 136354072559706) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757233557544) (lf 7969660049559096819724) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 774704907479523466) (lf 10470121500) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449485359) (lf 125351037157416) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1103496267042521096) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 738671705165398036) (lf 2007253) (lf 2007253))) (node (node (lf 5704491029) (lf 954873081225707592) (lf 5704491029) (lf 5704491029)) (node (lf 135801968320663) (lf 9150566939844758159404) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 6493920521460625080328) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 882787994900365334) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873420) (lf 900805692213231644) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691389105) (lf 139650862661696) (lf 106115691389105) (lf 106115691389105)) (node (lf 14765719760) (lf 7231871349203642138632) (lf 14765719760) (lf 14765719760)) (node (lf 3457325) (lf 104465953177632) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 104465953521726) (lf 13221568645)) (node (lf 57727112241161) (lf 954857684640038952) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1144030862041071700) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833871) (lf 747674506507845644) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302663) (lf 105562444922920) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 7084369473998944649260) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1103500665894404116) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 828752501322055700) (lf 17114783927) (lf 17114783927))) (node (node (lf 86871553228934) (lf 14630469643) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685041819) (lf 900819986804178998) (lf 12685041819) (lf 12685041819)) (node (lf 52232909840411) (lf 828744803935240200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7969786155846221561878) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 8412490002516081475612) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 13422477384) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 7305703361494888349704) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522871) (lf 108858631045152) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3391859) (lf 7453376426261984362564) (lf 1630343)) (node (lf 1417261) (lf 1144014369366392872) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 119853881704534) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960177) (lf 7305793435686459179020) (lf 16040960177) (lf 16040960177))) (node (node (lf 5436088337) (lf 139647037456424) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 9150449846254446313516) (lf 12953460881) (lf 12953460881)) (node (lf 51133264076821) (lf 134704671424600) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007725) (lf 891813891221798932) (lf 1007725) (lf 1007725))) (node (node (lf 1261056276323024904) (lf 116557561544788) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12684992669) (lf 8486457137089800208438) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 7305604282303086018568) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 882787997316579350) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 8412580074508629049372) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 109958277021768) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820014244) (lf 7453367386077380771848) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211591) (lf 909828290805055524) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 855785095410728998) (lf 1138821)) (node (lf 125905692565667) (lf 954848888681562140) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 14227947604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 5682263784414951669772) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 15435874344) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 1117018059967381604) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 6125012668180596998164) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 981884780365135883) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 8412670155297269645356) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 6272523563778688778248) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 7969930269934786052116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51129237069837) (lf 1117018059967332363) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 7822320312737077985344) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 828752500516749320) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 8191210137324945391642) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3318163) (lf 909820590197129258) (lf 872488965)) (node (lf 127005875298467) (lf 1026906484061798428) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 136354743648356) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 675616912067182604) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385031) (lf 85767678558219) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 1035947767908483112) (lf 4228243495) (lf 4228243495)) (node (lf 184723389923344) (lf 666609718919331852) (lf 184723389923344) (lf 184723389923344)) (node (lf 8121147479) (lf 101165002129428) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 1026930675263766600) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 9150611975841031946284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 7305577260705321746440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 82470351667222) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 981870486713860124) (lf 2214846491) (lf 2214846491)) (node (lf 106115624304816) (lf 9150539929242110165056) (lf 106115624304816) (lf 106115624304816)) (node (lf 7181492323) (lf 7969741112153366380552) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 118759604551712) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 107764488405060) (lf 11074183301)) (node (lf 57727649128457) (lf 1035922479140667432) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502125765) (lf 9150566961834990714964) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503516619794991923246) (lf 882782497342226444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 1138728) (lf 1695903) (lf 1695903)) (node (lf 26941055115281) (lf 819749695953223724) (lf 26941055115281) (lf 26941055115281)) (node (lf 102157552558725185994768402) (lf 134702523662358) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264484952) (lf 7674584206371291693076) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214780949) (lf 15435874315) (lf 2214780949) (lf 2214780949)) (node (lf 12819194011) (lf 9150485880549023481910) (lf 12819194011) (lf 12819194011)) (node (lf 122610379350171) (lf 7453160220494521352200) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 936849887629803542) (lf 3293455) (lf 3293455))) (node (node (lf 2214846493) (lf 100066027552796) (lf 2214846493) (lf 2214846493)) (node (lf 14161633475) (lf 13422641224) (lf 14161633475) (lf 14161633475)) (node (lf 13134568226422340206660) (lf 855785093397463048) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899282953) (lf 3375481) (lf 7969930296323065118788) (lf 4899282953)) (node (lf 26941055082509) (lf 981890277923356712) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 125351439925334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973843120) (lf 891789699013197836) (lf 15973843120) (lf 15973843120))) (node (node (lf 14026940557) (lf 11543830572) (lf 14026940557) (lf 14026940557)) (node (lf 417827) (lf 8043681230626878980140) (lf 417827) (lf 417827)) (node (lf 12544200349672429731860) (lf 1103490773510832196) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007277) (lf 999900282278887444) (lf 2007277) (lf 2007277))) (node (node (lf 85232590831888008332066826) (lf 125353654517846) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 981884780365398070) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 8191047997842755108872) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 891795196571336726) (lf 3326235) (lf 3326235))) (node (node (lf 11476983971) (lf 7822320292945868685340) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 981894677043822664) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 882780300735184904) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 101166076461092) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 7674728330355460833316) (lf 90117)) (node (lf 8338730055520019054755) (lf 900805694495195164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276495052932) (lf 9371972920119112007752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 891787499989942280) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 109960357789828) (lf 3506553) (lf 936857581124190278) (lf 109960357789828)) (node (lf 11068532859376786292772) (lf 954873077803057192) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119860593516682) (lf 136347495776342) (lf 119860593516682) (lf 119860593516682)) (node (lf 974947) (lf 6051207677487115059220) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1026915279751708683) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9371846803936382615596) (lf 1466531) (lf 1466531)) (node (lf 119311307530389) (lf 134703328591940) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 7674728321559367811092) (lf 1810621) (lf 1810621))) (node (node (lf 10537361555) (lf 136348502523990) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719070564040734) (lf 1144014369366655030) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1826911) (lf 101164196823048) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 738675003700281370) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3359063) (lf 972878685722574886) (lf 1204359)) (node (lf 125355399856260) (lf 9150539909450900865052) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 15435874390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273269289) (lf 6493920523659648335884) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488486540) (lf 981901273039798312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 134700107522068) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 7305604288900155785236) (lf 2023603) (lf 2023603))) (node (node (lf 172051) (lf 12886007872) (lf 172051) (lf 172051)) (node (lf 135802505339063) (lf 1026915279752052780) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 8190984947447971807240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148553160883421374) (lf 6125012669280108625942) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164982626875817996) (lf 136347495776267) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9371810785588483047582) (lf 9150485886046581620800) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967087313) (lf 7969732104954111623176) (lf 14967087313) (lf 14967087313)) (node (lf 3457321) (lf 90166933094432) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 882802290967740464) (lf 4630618117)) (node (lf 1035927981531652230) (lf 1116978477548781596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874309) (lf 17046683754) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 828747003226963980) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187975) (lf 1035913685531148316) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 125351439925288) (lf 12819243183) (lf 12819243183)) (node (lf 1712335) (lf 693635714730115092) (lf 1712335) (lf 1712335)) (node (lf 7986798679) (lf 936830091722489876) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1144024265575612488) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 7822284278442500816950) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 666607518621007880) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 7231862349700968775702) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1144000075715117084) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8412697187890150195264) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 828755799051681800) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 936856480001851424) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3539307) (lf 111063023288394) (lf 73735)) (node (lf 1400875) (lf 900819985864507432) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 1035944469642133588) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911023) (lf 828752500785184780) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 125351036780555) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681310224) (lf 9371765739143089799212) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569875) (lf 16442523680) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437720) (lf 828753600833699860) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5972877321) (lf 16644137080) (lf 5972877321) (lf 5972877321)) (node (lf 103366039781530) (lf 125356540198966) (lf 103366039781530) (lf 103366039781530)) (node (lf 120410684874907) (lf 8781325793804024987656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 7305766419586253045782) (lf 3293463) (lf 3293463))) (node (node (lf 10625612834976808796176) (lf 8486322014807327686684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530236715075) (lf 8486457146985404858440) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307497681093) (lf 972878683709308936) (lf 130307497681093) (lf 130307497681093)) (node (lf 3522881) (lf 828755800930730020) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 891802893152731172) (lf 155659)) (node (lf 3020234789) (lf 10469687324) (lf 3020234789) (lf 3020234789)) (node (lf 47834058006599) (lf 1117002666804592712) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 7969930263337716285448) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1035937872303685672) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 9371972930014716657754) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 7305586274501646270484) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 169328146415636) (lf 125355869110316) (lf 169328146415636) (lf 169328146415636)) (node (lf 121510330671253) (lf 134704670769240) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902529118) (lf 7674737328758622568468) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698143899) (lf 1026940571136852058) (lf 14698143899) (lf 14698143899)) (node (lf 17114341567) (lf 9150566945342316298294) (lf 17114341567) (lf 17114341567)) (node (lf 12913148743045081579550) (lf 936823494652723208) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277089) (lf 855768595756744730) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3391835) (lf 7969876236634862157862) (lf 1335435)) (node (lf 56627600613411) (lf 1035913683047989276) (lf 56627600613411) (lf 56627600613411)) (node (lf 1646665) (lf 125358956118106) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 7305577262904345001996) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293082253) (lf 864776894657298443) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1103472077786349576) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 8191048004439824875540) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 237589) (lf 1116998270033264704) (lf 237589) (lf 237589)) (node (lf 105015642841255) (lf 8412697176895033917484) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 6051198663690790535176) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 738672804677025814) (lf 3260675) (lf 3260675))) (node (node (lf 846763051944411276) (lf 774704900767809564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028256) (lf 125357211287616) (lf 175926223028256) (lf 175926223028256)) (node (lf 14899970264) (lf 6494001586253917896712) (lf 14899970264) (lf 14899970264)) (node (lf 3326251) (lf 91266444738592) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 882809992917844030) (lf 9463472261)) (node (lf 57727112241189) (lf 864785690750451752) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1035944469373567060) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 7674539165976971395084) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 1144000075715018763) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 1144040757645852712) (lf 16040452267) (lf 16040452267)) (node (lf 1712273) (lf 134702523645972) (lf 1712273) (lf 1712273)) (node (lf 16712130791) (lf 1071938082556870676) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 1106006) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644571321) (lf 864791191127326774) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 828753600967917590) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 9371972915721065496640) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 8191120055436793167880) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 936857579513495584) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3342703) (lf 1071975470918910040) (lf 1122439)) (node (lf 11745468587) (lf 1026920777309929512) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211819716) (lf 9372062998708729348180) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203773452463) (lf 828759097855049740) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473609) (lf 136348502523944) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 8043645201829859950636) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995624981) (lf 134702523793446) (lf 51132995624981) (lf 51132995624981)) (node (lf 1040507) (lf 765693307493105684) (lf 1040507) (lf 1040507))) (node (node (lf 5972959241) (lf 981901273039798283) (lf 5972959241) (lf 5972959241)) (node (lf 1548445) (lf 954863182332723254) (lf 1548445) (lf 1548445)) (node (lf 990912328639266970) (lf 6272586614173472079880) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490073) (lf 7674728322658879438870) (lf 3490073) (lf 3490073))) (node (node (lf 2886000675) (lf 7822284264148849655836) (lf 2886000675) (lf 2886000675)) (node (lf 11953868501719538221060) (lf 981894675970048072) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099008066820260004) (lf 7453340364479616499720) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227973) (lf 792723701350400036) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 7305703377987562766374) (lf 548899)) (node (lf 6778363941) (lf 10469851164) (lf 6778363941) (lf 6778363941)) (node (lf 98530627489893313900199942) (lf 119860995244116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 999873891047030792) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155211) (lf 3473789) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 704552) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 1144034160576118874) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 675621314945531924) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 954863182198259723) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 139649520484396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 630578716770140168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388959) (lf 7969903248337021779988) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236565) (lf 1144034160575987723) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 1116992771199942710) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 6125057697579801018376) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 972862187813208090) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3539291) (lf 972878685991010346) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 8486484144393913319452) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 40136939708425) (lf 139652607492186) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564976683) (lf 8191020978444014092300) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 774704907278172292) (lf 954848891969896476) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 126450683002920) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1103500665089097736) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 747678904554356756) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 109960223178824) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 9371927868729675431980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 828743704423596040) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 891795194289324054) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 10469310492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171377) (lf 954868679890862144) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 7305658325498614562824) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 108863999754272) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 891820490707484740) (lf 10000375941)) (node (lf 26940786647049) (lf 94563771711528) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 8412697198885266473044) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076833839) (lf 765688905285763084) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 109955994943495) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 7379517379178834346028) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 1103503964429336596) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 7231862348601457147924) (lf 16577781943) (lf 16577781943))) (node (node (lf 100065692762246) (lf 14630871130) (lf 100065692762246) (lf 100065692762246)) (node (lf 12684976283) (lf 8412616117599299239990) (lf 12684976283) (lf 12684976283)) (node (lf 104576584825608357357961242) (lf 7010438362724686807048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 855785094336987158) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 8486276978811053899804) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 119860189937736) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971973) (lf 7969786148149640167432) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162431) (lf 999910174259494944) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1122313) (lf 3424627) (lf 7674737355146901635140) (lf 1122313)) (node (lf 26941055131685) (lf 900825483422728232) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819656) (lf 1117012562409111638) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040730801) (lf 7674728317161321299980) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436219409) (lf 139646432772107) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 109962706092076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 122058139721822) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007709) (lf 909828289731313684) (lf 1007709) (lf 1007709))) (node (node (lf 1261056276323008520) (lf 1117009263874179083) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1564735) (lf 954863183674900534) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 7453178234893030866952) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 7674737329858134196246) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 8486367050803601473564) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 1117002666804428872) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7674728314962298044424) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 936849888569327652) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 882806693175001126) (lf 1204357)) (node (lf 125905692565637) (lf 8043735265026314502172) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 136353669906516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 666609712812425228) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 868392) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1144039658134257764) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 6272586620770541846548) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1026920777309929483) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 954857686116761644) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 6493884492663606050824) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271902) (lf 8191291198819703324692) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143888187405) (lf 1117018061242564708) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 900825484362317888) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 7231862342004387381256) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 747687700647411744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 909828291610361904) (lf 2483101701)) (node (lf 127005875364007) (lf 9150611967044938924060) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 139653278580836) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288167125515646877738) (lf 7969669056758351577100) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647199) (lf 85771235803164) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 119853881704488) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 134702523580428) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 855765297221861396) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 1035937874518523976) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651826838) (lf 9371972904725949218860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 7453151213295266594824) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 6125057705276382412822) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1026906483658653724) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 9371900858127027437632) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913024067) (lf 8191102041038283653128) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 122058139484192) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 936857586492899398) (lf 13221666949)) (node (lf 10920688686960707141640) (lf 94565113888808) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 110514274869385) (lf 8486529211176512684116) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538181550126) (lf 891789696731185164) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 116557292929064) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 8043600165833586163756) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698586323) (lf 101165137092630) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 7969732111551181389844) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1543675913) (lf 868363) (lf 1543675913) (lf 1543675913)) (node (lf 12013887643) (lf 9371846809433940754486) (lf 12013887643) (lf 12013887643)) (node (lf 121510733373595) (lf 7674521149379438624776) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 972878684648833046) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749213) (lf 7822239228152575868956) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 136352864600136) (lf 15235375299) (lf 15235375299)) (node (lf 13134568226422340206628) (lf 882806691161735176) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3375425) (lf 828753601907441700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 936856481612562500) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 1026926274868150312) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328513094792527882) (lf 1144039658134208598) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130857723101360) (lf 909804097522712588) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 11879456905) (lf 11543085067) (lf 11879456905) (lf 11879456905)) (node (lf 417811) (lf 8412616112101741101100) (lf 417811) (lf 417811)) (node (lf 12544182333624451366932) (lf 1103492972534120516) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 101165002719252) (lf 2007261) (lf 2007261))) (node (node (lf 10404368998033204142090) (lf 126452897726550) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 69823350956079) (lf 1026920777310191670) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853149) (lf 693629116385280008) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 7969930271034297679894) (lf 3375389) (lf 3375389))) (node (node (lf 12013854883) (lf 900805693153017884) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276696404162) (lf 9150566955237920948296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808136231) (lf 7453376393276635529224) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 1071957877390688292) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 882795693897973796) (lf 155653)) (node (lf 1351717) (lf 9150485866255372320796) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404100) (lf 1035937872572366920) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143526567) (lf 8781541966586139164680) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 109960827576454) (lf 3539321) (lf 972886378143219782) (lf 109960827576454)) (node (lf 11068532859376786292748) (lf 109956934729768) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119860392116362) (lf 1144050653250650198) (lf 119860392116362) (lf 119860392116362)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 1026915282369413164) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 116559775957036) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 1103512763743715396) (lf 121510330785941) (lf 121510330785941)) (node (lf 134156258083004) (lf 7969876226739257507860) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 120407060603027) (lf 136348770959446) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575607) (lf 8412697182392592056374) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451415) (lf 882780298318970888) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 747682203089240090) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3408215) (lf 999900283486847014) (lf 1335431)) (node (lf 1026915284114751620) (lf 9371900838335818137628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 868438) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 828743704692031500) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887652990688889487364) (lf 85770966990876) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 1026937269984591912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 1103463281693196296) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 7453178241490100633620) (lf 1859795) (lf 1859795))) (node (node (lf 1946329107) (lf 12885426187) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 94565114232876) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 5534689829625983565832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 7010456384819777716246) (lf 3187075) (lf 3187075))) (node (node (lf 10478164980977407000588) (lf 136348770959466) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 14967054545) (lf 8191093033839028895752) (lf 14967054545) (lf 14967054545)) (node (lf 3522857) (lf 792724797103849504) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 7674737344151785357360) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1144000075715657756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 139654620758136) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 7010456379322219577356) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302673) (lf 85769020735499) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1117018059967332392) (lf 16040468655) (lf 16040468655)) (node (lf 1712329) (lf 1103472078591655956) (lf 1712329) (lf 1712329)) (node (lf 7986798647) (lf 972858889278324756) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659603) (lf 14228185172) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261814) (lf 8043645207327418089526) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762026697) (lf 5682272789415183171592) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178765) (lf 7969732112650693017622) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 6715389547731715719196) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 8486484164185122619456) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 7305676339897124077576) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 999906875724562464) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3244399) (lf 972891881070067792) (lf 188423)) (node (lf 10994466657705893576714) (lf 12214255656) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 9371981933915436531796) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718415) (lf 828753600296828940) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 125353654517800) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 7379562415175108132908) (lf 106114751783085) (lf 106114751783085)) (node (lf 981901281160872082) (lf 134702523777060) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905708437688) (lf 7969741118750436147220) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214764553) (lf 17046683659) (lf 2214764553) (lf 2214764553)) (node (lf 104465551409306) (lf 12214681654) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867210) (lf 693629111553441800) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 8191210135125922136086) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 9150404801462079504412) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 954873079279550536) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 999900281473581064) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 828759099465662500) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 936838889426518052) (lf 286731)) (node (lf 55528357437477) (lf 119857237147676) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 1144024264971468872) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 936823496263729160) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 1117002666804314152) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1035947768177016922) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 7674521155976508391444) (lf 1007667) (lf 1007667))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 10134659219) (lf 10134659219)) (node (lf 20669825044) (lf 126455380754476) (lf 20669825044) (lf 20669825044)) (node (lf 9003002018649834406084) (lf 5460866824533992112136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902529086) (lf 7969885233938512265236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111123) (lf 119853881704459) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 9150611981338590085174) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357382577569822) (lf 972852292208558088) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326241) (lf 882790193923620890) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3440987) (lf 7969885243834116915238) (lf 1597579)) (node (lf 56628540153895) (lf 85769021210652) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 126458467762266) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 7453151215494289850380) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 702640716170477700) (lf 900805696441352220) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719399) (lf 1144030862041055272) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 134702523547656) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 693635713455046676) (lf 2040053) (lf 2040053))) (node (node (lf 5704491029) (lf 1144019866924613643) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841239) (lf 8486484153190006341676) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603593) (lf 6124985639985762959368) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 747680004065984534) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 819740897712603164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926222913568) (lf 126456722931776) (lf 175926222913568) (lf 175926222913568)) (node (lf 14899970256) (lf 828753600028393480) (lf 14899970256) (lf 14899970256)) (node (lf 3375405) (lf 972874282441244704) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3408231) (lf 891817192172601406) (lf 10000343173)) (node (lf 26940786663433) (lf 900814488306286632) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333810761) (lf 116555346788436) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 7969687071156861091852) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 94560953106443) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 136347495776296) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1103486372243030036) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 6125057704176870785044) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 704523) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819341483) (lf 109963377180726) (lf 12819341483) (lf 12819341483)) (node (lf 52233044189267) (lf 6272568599774962565128) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293453) (lf 7010510428015306260502) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 774704903586414620) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 9372062987713613070400) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 765686710423339016) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 972886377069330464) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3482023) (lf 122058139566174) (lf 1237127)) (node (lf 11745452195) (lf 1035927976698888232) (lf 11745452195) (lf 11745452195)) (node (lf 7969930299079227113608) (lf 1026940568519524438) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144045712428351662) (lf 909828289194442764) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5435957257) (lf 136347495235595) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 8412580083304722071596) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 1103489672254357546) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 7674638249566820237332) (lf 1007723) (lf 1007723))) (node (node (lf 1261056276323024916) (lf 1026937269984591883) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953559213) (lf 8043735279319965663286) (lf 12953559213) (lf 12953559213)) (node (lf 999919527894007962) (lf 6493947543058389352456) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522841) (lf 7969876227838769135638) (lf 3522841) (lf 3522841))) (node (node (lf 3422871587) (lf 864776896133988380) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 1026930672914841672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099004218327990436) (lf 8191210127429340741640) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342661) (lf 855785095276511268) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 7969786164642314584102) (lf 77978150488493595035746308)) (node (lf 6778298373) (lf 136349911810076) (lf 6778298373) (lf 6778298373)) (node (lf 98531217785703672605851654) (lf 125358553464916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 1071931485487693832) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269899) (lf 3506557) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 14630469672) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 13651140118577370775602) (lf 693635708623208468) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 954857684774584364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834291348) (lf 6051162634893771505672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310388927) (lf 8191264177221939052564) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236557) (lf 1035953267949748324) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 9372062982216054931510) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 6272631650169745866760) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 828753601236353050) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 101166479114282) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 981870487788011548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 126459138850916) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 666609717644263436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 954848888546885643) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 139646433148968) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252492816) (lf 134699302060040) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523817079) (lf 765693303332274196) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 109960491614280) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 8486529189186280128556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 7010429355525432049672) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 972859988789952534) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651824268) (lf 954848888546983964) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 869299194305118384) (lf 8412670166292385923136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181475939) (lf 7453232278088559411208) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 111063023042592) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 936856486981271620) (lf 11074117765)) (node (lf 57727649128485) (lf 981879282806915112) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 8486484175180238897236) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438324303) (lf 101164465258508) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695879) (lf 109960223064104) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 100067101294636) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 134700107366420) (lf 6107619411) (lf 6107619411)) (node (lf 1144050661371723958) (lf 7305649324896429572116) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 100066162565254) (lf 15301640203) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819259563) (lf 8486403093894271664182) (lf 12819259563) (lf 12819259563)) (node (lf 104576584816600607743361050) (lf 7231799291609604079624) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 891813891356016662) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 774704904928591900) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 125357748158536) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 8191147077034557440008) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 118754235842592) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4899020805) (lf 3539315) (lf 7969885260326791331908) (lf 4899020805)) (node (lf 26941055131661) (lf 12885426216) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211803272) (lf 1144034160575987798) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906513073) (lf 882782499758440460) (lf 15906513073) (lf 15906513073))) (node (node (lf 9731940489) (lf 139647305891880) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 7822320301741961707564) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 16443179112) (lf 51132995510293) (lf 51132995510293)) (node (lf 893021) (lf 936849887495585812) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 119855827861590) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 9150539923744552026166) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820701) (lf 7674539163777948139528) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 7969885235038023893014) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 9150449837458353291292) (lf 12013838499) (lf 12013838499)) (node (lf 125908377215173) (lf 1144024264971305032) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 7969876220142187741192) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 972878685588357156) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 891813892429758502) (lf 1335429)) (node (lf 94569074278532) (lf 8412670146501176623132) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007083520195) (lf 139652204838996) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498665) (lf 6051198665889813790732) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 16643981352) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 1144040757645885542) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 828747003763834900) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1035927979182309430) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 9150539918246993887276) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 7305541231908302716936) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271870) (lf 936830093333495828) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 51129505521677) (lf 1144039658134208523) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325151) (lf 8412616123096857378880) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 7305649318299359805448) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326247) (lf 101166075904032) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 101166881767472) (lf 4630585349)) (node (lf 819750800901554310) (lf 9371972895929856196636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 15435907174) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176132714901618730) (lf 6051225687487578062860) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 647215) (lf 981870486713761803) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1117012562409111592) (lf 7449600047) (lf 7449600047)) (node (lf 184723389874192) (lf 1103489670241091596) (lf 184723389874192) (lf 184723389874192)) (node (lf 8523800679) (lf 882786895388737556) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558232961156) (lf 109958276907019) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 1116987273641803820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 7674512142180183867400) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 6493992586751244533782) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1035913683047612444) (lf 4228128799) (lf 4228128799)) (node (lf 106115490054320) (lf 981890277923536960) (lf 106115490054320) (lf 106115490054320)) (node (lf 6913024035) (lf 747672311913824264) (lf 6913024035) (lf 6913024035)) (node (lf 3326257) (lf 12348882976) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 108864000032838) (lf 13221798021)) (node (lf 10920940892388331929636) (lf 1116987273641295912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119311039013063) (lf 1026937270387376212) (lf 119311039013063) (lf 119311039013063)) (node (lf 110621361574202983892762670) (lf 909804095509102604) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7600842271574581133446) (lf 9060401192) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 8412535047308448284716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 134700241584150) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 8191093040436098662420) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972877333) (lf 1138794) (lf 5972877333) (lf 5972877333)) (node (lf 104466222563498) (lf 116560447045686) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245066955) (lf 7969669054559328321544) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 999900282413105174) (lf 3211543) (lf 3211543))) (node (node (lf 4362346525) (lf 819740899860201500) (lf 4362346525) (lf 4362346525)) (node (lf 8338874188302428700867) (lf 139651399532616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134550210374361710628) (lf 891813890416492552) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408193) (lf 7305658340891777351716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 972885278631592004) (lf 79174032212100)) (node (lf 59926672416781) (lf 1035933474257109032) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385788735498) (lf 126450951569494) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973613744) (lf 936825695286984716) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940553) (lf 11543863340) (lf 14026940553) (lf 14026940553)) (node (lf 1499315) (lf 8486403088396713525292) (lf 1499315) (lf 1499315)) (node (lf 12544200348022960848916) (lf 1103496271069052996) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007229) (lf 7305766418486741418004) (lf 2007229) (lf 2007229))) (node (node (lf 10404368998033136959498) (lf 126453166162006) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956063) (lf 1035927976699150390) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810645) (lf 738665108095631368) (lf 1810645) (lf 1810645)) (node (lf 3391773) (lf 936831192845123606) (lf 3391773) (lf 3391773))) (node (node (lf 15235080355) (lf 8043681221830785957916) (lf 15235080355) (lf 15235080355)) (node (lf 954873085387358340) (lf 8486529204579442917448) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798918) (lf 7674737322161552801800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 7305766427282834440228) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 7674737337554715590692) (lf 286725)) (node (lf 3020202019) (lf 9371846795140289593372) (lf 3020202019) (lf 3020202019)) (node (lf 47833655337027) (lf 9150620998433449492552) (lf 47833655337027) (lf 47833655337027)) (node (lf 127008828350631) (lf 8191264170624869285896) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 109960827576452) (lf 3187075) (lf 1071965570348154950) (lf 109960827576452)) (node (lf 11068532857727317475340) (lf 981894675969933352) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981897982089117834) (lf 8486529214475047567450) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 6493929535256949604372) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 1812111379) (lf 1812111379)) (node (lf 20669939748) (lf 11543429164) (lf 20669939748) (lf 20669939748)) (node (lf 121510599237829) (lf 1103496271203270726) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 882786897804951572) (lf 2089087) (lf 2089087))) (node (node (lf 14698127515) (lf 139646433148939) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 8486484158687564480566) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451407) (lf 891787497707929608) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 765696601867157530) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3424599) (lf 101166210678822) (lf 1597575)) (node (lf 125355869642884) (lf 981870486714236956) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177416278150) (lf 16643981398) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738601) (lf 7010429357724455305228) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887652997286160605194) (lf 85771235426332) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8707709976289488437388) (lf 1035944469373550632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 666607519896076296) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 7674539170375017906196) (lf 1859763) (lf 1859763))) (node (node (lf 5704425491) (lf 954868679756480523) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669479) (lf 1116987273641639980) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 5682263782215928414216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 7969687076654419230742) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875768844) (lf 139646433312779) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356162593) (lf 12885606464) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832836817) (lf 738665112659066888) (lf 14832836817) (lf 14832836817)) (node (lf 3195179) (lf 101166210138144) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 891809490222497840) (lf 4630683653)) (node (lf 26940786663461) (lf 9372062967922403770396) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 981901273039814740) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941733) (lf 7231817308207136849932) (lf 1941733) (lf 1941733))) (node (node (lf 1433745) (lf 1116978477548142603) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1144039658134208552) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 738671711003901972) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 999880487445200916) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838725143) (lf 14227767307) (lf 5838725143) (lf 5838725143)) (node (lf 16644513974) (lf 8412580088802280210486) (lf 16644513974) (lf 16644513974)) (node (lf 16711885001) (lf 675614713043927048) (lf 16711885001) (lf 16711885001)) (node (lf 3195149) (lf 738672809240461334) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 7379472334386467536924) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 107759119400992) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3285391) (lf 114361558171728) (lf 319495)) (node (lf 90068884478223274941366282) (lf 954863182198259752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 1117009263874359380) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718383) (lf 828755799320117260) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 126453166161960) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 105564659515436) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 101166076616740) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 8781397857995132813332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972959253) (lf 116557292945492) (lf 5972959253) (lf 5972959253)) (node (lf 1581245) (lf 136351656640566) (lf 1581245) (lf 1581245)) (node (lf 999920078253867162) (lf 6051225685288554807304) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408153) (lf 855766399552307222) (lf 3408153) (lf 3408153))) (node (node (lf 2617548835) (lf 7379562406379015110684) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 9150539933640156676168) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 101164197412872) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359043) (lf 7305703376888051138596) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 548875) (lf 3260753) (lf 828755801064947750) (lf 548875)) (node (lf 6778331173) (lf 125354795368476) (lf 6778331173) (lf 6778331173)) (node (lf 56630687883331) (lf 9372062992111659581512) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 8191327221019652587528) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 1144024264971190312) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 9371981937213971415130) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 7969669061156398088212) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 900819990092513334) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 11543593004) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 5534653800828964536328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902398014) (lf 8191246162823429537812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8043492070650799079562) (lf 1117012562409111563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117047) (lf 9371972910223507357750) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357382309134366) (lf 999873890375434248) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227941) (lf 891797393312579610) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3473755) (lf 7969930279830390702118) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1116978477548617756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 14630600794) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757367775272) (lf 7674512144379207122956) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 774698310208405636) (lf 10469212171) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 119852807929896) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 1103489669972656136) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 8781343814799604269076) (lf 2007269) (lf 2007269))) (node (node (lf 696341) (lf 13422911560) (lf 696341) (lf 696341)) (node (lf 105015642742935) (lf 981879283881033772) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 6272559592575707807752) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 101165136347158) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651873428) (lf 864776894657396764) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691421873) (lf 136352327729216) (lf 106115691421873) (lf 106115691421873)) (node (lf 14899937488) (lf 7010510420318724866056) (lf 14899937488) (lf 14899937488)) (node (lf 3440941) (lf 96764002959392) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 909831590682116158) (lf 11074084997)) (node (lf 57727649128487) (lf 11543085096) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852041) (lf 1117009263874195540) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 738667307118886924) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 94567328481320) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 139646433312808) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1103490770289606676) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 6493992585651732906004) (lf 17114783975) (lf 17114783975))) (node (node (lf 819742003734659206) (lf 1138774) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819341467) (lf 7822320307239519846454) (lf 12819341467) (lf 12819341467)) (node (lf 51133398278219) (lf 6493929528659879837704) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326221) (lf 7969741119849947774998) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 8043555121041219354652) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 116561655005256) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520101) (lf 828759097586614280) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424567) (lf 999907975236206624) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3359091) (lf 130854232637544) (lf 1368199)) (node (lf 783720904639398026) (lf 1116992771199516712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936859236700815496) (lf 1035947767908483158) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960209) (lf 101164465848332) (lf 16040960209) (lf 16040960209))) (node (node (lf 3288604689) (lf 136348770959400) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 8486367059599694495788) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076869) (lf 108864000188486) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 882806691967041556) (lf 1007707) (lf 1007707))) (node (node (lf 1261056275651919880) (lf 1035944471588290644) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559197) (lf 8412670160794827784246) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 7010456377123196321800) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 8191237156723686408214) (lf 3162395) (lf 3162395))) (node (node (lf 6644097059) (lf 8043645193033766928412) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853827) (lf 1035937872303800392) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074083391570215076) (lf 7305793433487435923464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 882806693040783396) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 792724800862027814) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 139648446742556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 126458065109076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 5534689831825006821388) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1400971) (lf 3539325) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 15301640232) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 9371981942711529554020) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 6051225691885624573972) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 100064618528822) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 8043735273822407524396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 6124949611188743929864) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310257855) (lf 909808495569223700) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15944730714125) (lf 125351439925259) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 109964048269376) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 6493992579054663139336) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 101165405372442) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3244383) (lf 891806191687614506) (lf 1089541)) (node (lf 100617059360931) (lf 9150566931048665137180) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729796874311) (lf 15301689444) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 8781316788803793485836) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385035) (lf 954848892238331932) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 1513254010252492816) (lf 1103463281961631756) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 792714901499150356) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 981894678989979720) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 1026915280154820652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 7231790284410349322248) (lf 8120901719) (lf 8120901719)) (node (lf 3547567) (lf 999881586956828694) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 85767678656540) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 8486457142587358347328) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778806339) (lf 7674593206973476683784) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 114361557975072) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 972885284000301124) (lf 13221601413)) (node (lf 57727112224777) (lf 1026915279751708712) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 981901274113589332) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324271) (lf 855760899175350284) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433759) (lf 109960491499560) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 7822239236948668891180) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151171) (lf 1103472078725873686) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 7453223277486374420500) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 15301959780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819259547) (lf 900819988146356278) (lf 12819259547) (lf 12819259547)) (node (lf 104576584825607806998102042) (lf 7305586267904576503816) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 909828289865531414) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 7084369465202851627036) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 126457259802696) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 792708308187611144) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 130849266532384) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4899086345) (lf 3252619) (lf 891820485338775620) (lf 4899086345)) (node (lf 24741897609229) (lf 954868679756480552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1035953265466703958) (lf 1663051) (lf 1663051)) (node (lf 15973843152) (lf 7674737324360576057356) (lf 15973843152) (lf 15973843152))) (node (node (lf 11879456909) (lf 900814492534374444) (lf 11879456909) (lf 11879456909)) (node (lf 450611) (lf 900814489246040108) (lf 450611) (lf 450611)) (node (lf 12544200349672429731908) (lf 1103489673596534846) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 208915397443676) (lf 972878684514615316) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10404098780955983101962) (lf 119856096297046) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356211743) (lf 9371900852629469298742) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810651) (lf 7969687068957837836296) (lf 1810651) (lf 1810651)) (node (lf 3293467) (lf 8191246163922941165590) (lf 3293467) (lf 3293467))) (node (node (lf 15235063971) (lf 109961632350236) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 8412697192288196706376) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 8191237149027105013768) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 999900283352629284) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 909828290939273254) (lf 1597573)) (node (lf 125355869642914) (lf 8486457122796149047324) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007486189767) (lf 14630469718) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 6124985642184786214924) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488486564) (lf 17046683688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 9372063008604333998182) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1116992772475125814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 9371900847131911159852) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 7453115184498247565320) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243140798) (lf 972858890352525332) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10477894764999764770828) (lf 126453166194790) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200551833775) (lf 8486403099391829803072) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144036915530023070) (lf 7453223270889304653832) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375401) (lf 882795691481792544) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 7305793455477668479024) (lf 1409392645)) (node (lf 1035923583015338118) (lf 9150620974244193681436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 136354877866086) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 6125012663782550487052) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590002182) (lf 1026906483658555403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1144034160575987752) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 1103464382010146836) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 891794094777696276) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 1117002667811340360) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 1144008871808679980) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 7969660047360073564168) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 828752501456273430) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 85769020833820) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1026926274868330560) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 8781397851398063046664) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 130854232637472) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 1071965575314260038) (lf 7231862348606289805445)) (node (lf 10920940888539839889416) (lf 1144008871808172072) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912455614601) (lf 9150611997831264501844) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718439) (lf 936825693675978764) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 119855827861544) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 819749697295401004) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 134701180551200) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 738671709728833556) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214780937) (lf 16643981319) (lf 2214780937) (lf 2214780937)) (node (lf 104466222563482) (lf 12214517814) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610245066907) (lf 8191029983444245594120) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 101165136936982) (lf 3227927) (lf 3227927))) (node (node (lf 35736342732817) (lf 8043600157037493141532) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 954873077937373256) (lf 1613893) (lf 1613893)) (node (lf 13134568224772871192612) (lf 909828288926007304) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440961) (lf 7969741127546529169444) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900799099506311300) (lf 3449251) (lf 909835983359918150) (lf 900799099506311300)) (node (lf 59926403915789) (lf 105560230330408) (lf 59926403915789) (lf 59926403915789)) (node (lf 981897982089117834) (lf 1117019159478976598) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15839396016) (lf 5682272796012252938260) (lf 15839396016) (lf 15839396016))) (node (node (lf 14027202705) (lf 94567060389932) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 900814490588217388) (lf 12282388643) (lf 12282388643)) (node (lf 12544200349672429617172) (lf 1103500669115629636) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1941725) (lf 855765300040679444) (lf 1941725) (lf 1941725))) (node (node (lf 87421711769747) (lf 7114244107) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732417495893667069982) (lf 100062672371766) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810589) (lf 747672307484590088) (lf 1810589) (lf 1810589)) (node (lf 3440925) (lf 972859989864153110) (lf 3440925) (lf 3440925))) (node (node (lf 12013887651) (lf 8412616103305648078876) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 1026930673317609544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 7969885227341442498568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 8191210142822503530532) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p35341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a23eac75f0fa91f5e41c87d68f3746843cd48078fb2201a3b7c8870edd462e00a918b0f3548060188402a3ff02540e891e6a3fb083c85051fb83e2088a8fcc1f1044147de06291f58192167a8b2c43722c947ce3608738a3e30b2c33651ef80d6013c0404757894619ea05fc757017d4546025806b22a147b602790dca3d7012c86e51e981fe128406e51e781fe479625180dca3c7147c60f407d804a007403e5169a2d20292043c051010d478606e802902a1477e25885aca3bb023c8ae473180c6024439891bca3b71dc43f851d9894a16b23f7c3c70fdd1eee3dd80bea28f0acc8a351d781fe1d428eac7f10fff22243ff4751812e0afc06e473b80c602fc3a888870e7601ec00391b6a3a70bbc06e51d181ee473a243c099090d473e03782c101b9473622284b4a3970e9c4f351c98946167a8e3c4b10b3d4716188915ca387173411051c1807202923acc0bf0eb220e4434865aa37b122c03183c7237946fe03191bd887210523aac0bf0eaa1cfc03d475b8eb602fa3f7c63508f902b606280cb01591c9639287eea3771d4405f51b988a212ea8dbc227046121c644788710d2946d602c8136a3670bb41dc51b1874e0b8a8d7c7090cb51eee3dd8232a2ab005405f91550e4d1ea641c87a8a35b04348d451ab858a19b20a9c06d02a546a603681d502a11fae43b87eaa34f07cc15151a5821a452a3fcc7d90ff1468e19e8346a34320e43bb5169a2d202fa8cfc1f304391d4e3a980bea2af02fc8ab8176a15b02fc25d90ad0ea146761628676a33746341d6515b83e2456a8ccc6d7068d053e03681d3029d465e36b834aa32b0d2c19b514180de4502132c08f04c9464e16b83aca1b701ac02690daa3230bb410e518f90261f643a7442180e212841e584208e9b1ea441c874ca31b21f43ef4a21825604bc510518b90721cb28c4c2c10479461e36d91858dee21ec447888c8f4721b43d1518380da04340a9518189a214f42b891328e6b1cd440f5141858245028bfc6b50db520ae447882aa2fb193433c487d90fe21f28bdc759017d45e626285b0a2ef14ac2d54819911e20628bac5b322e718648504899913622648975171894a03728a5c06d03a6452a3cbc8770f2d45be0e9832102a91cfe43b873e82ab01b40aa515d80ca02fc8ae814a89070264241516d860e451689586da815f024c057474791121d1a851d14505bd1ce634a86f7214621ba387c7390e1d45ae3ca87a791121e9a3ddc7bb0f2d45860339160a2d31d4444387448e631fe405f87310eb5459e3aa80bea2cb02fc20a87550fe721dc3f951638f3620e43fb516183d608c23dbc3c70a3e106a16ec0a105ba1d1c44487b6a2bf013403e475f90ee1d7a8aec75f0f7721dc3aa472f8e5e1eea8adc2cd22b301bc18f823c8eeb219c3ba514f812602b23c9d14f0f251dc64448770a2af1dc48aac8890ea5454e06282f2a2a303d403e4799821a053a3b0c76110ce1e628a7c8870e754536397879a90b7223c42d514b8642053a113c79b017e1cbc3ac421f843e0074113514988ce020a8a3c1eb045d451605f87b5110e1d428a1c06f059a45060f8823c810701ac041513f8a1204f289ec6b50e1a426c36c513b80e20f2c2125139803e44de019821c80ff014403f473991321ce4445c88b0ded427635a909c8fa3197c38e47378e6e1f4289ac1fb03fa1aaa371c6ad0a8a1b8a899c4f92263207c36e87358e6a220a897c6b50f8544b6184912b90f61f0644787c0a25321ec36e47258e4a449e40484b6a24b1b34356833f0dc9448e361840d0a45448636686ad067e1b9a88fd0bf006944760f9911b80aa088288cc6c10e1d1f2e44d87ca8f871bac38747338f860eac39987dea22f226444d87bea22b0c24860c6f721821f0a889c149062921ce4398694a2231dfc40dc87f103520a6414889b0ef5443e364871ca21b166487c510b8f8e05cc3b5c7350ed544261d8867ca20f226c41451058e020ee2881c6ad0dc5440639987cf0629208e44d8822a1ff0d7c1b0830304dd43de87b86aaa1fb1dfc87dc87f0f8543e617882e901b943de01780310b9543d610082cb04dd43ce0a48524a1e30dbc38250ef858e09ba876c69f0d32150c37150eb8d5e17a437f850ca1d31b041bc8312a1cf133c27b50e5803600c41fe50e380b61012870c35f06c6025c0f982c904dd437e1c5835ea1bb01ac86dc0fb00f943660888136a1af026425383d3090d43565488c1b0c4e3052869d0d31c1610dc6ff50d3a196383421d8dfca1a304dc0178222a19f0da41b147d3910e1f4a866c36d0e09432e22684351c05432603884208feb1fd4863c8670ec1431606780d50069430e37b8843218321fc44850bf83ea07dc35550bd80e2129c21050bb8cee19fc16290b98962037285bc11309c942d6035807c906b221c41a46e98a8e1ba2859c6ad0dd142c635686c90dcd42be03580fb010142b64438808a157168c382447f81320f3423f50a980d6128422f842280ff01ac07e846500fd11fe24f847ea14f128422f8420a14b1bdc1d4888d111e1f72851c89b1115428636d85db213f21ec420c88f1081131e14186f70f6221b444944bf897e131c06e509d8db61c3484dc8792133226c44c50978d7214dc36e5095823a063a849c6bb0db9424626e84df0069423e36e908d8d0e0c1a845c1f9058e091212ec22d04b9) (ReplayFast.packedGroup 6 0x18ea1e7c6a50bd617a402e83cf07f94b9642c87aca5c71a4c18451338a5e44ca970c37306bd4b7e2bd92c2a5bb1e0443a52db87be1432875c3f521d54b6604680912542134441692d7903613e296ac6b50db94b4e1f687e910154b3e9678308a5a317142e18034a59f1a1c36e52cd89b61592965c6a10ac9474e17391d2a5931abc963c3690e094b169608720a54315c495052c3830e159a960c6670cca4afe06e92bd899616b295dc66701b946368c683aaa57304c40d252b78f660a1a95ac52f25514ace37b86810db94ac68c286d8a55f0bb433d52ad83e609ba955c091011e4a8a954d1850db94a9e38b835ea54b128c26580dca54716d431d52a189a2155294fc0670fee1fcc8a69167001a08c294ec091092e1ff27ccc01b04393d961e5845921913ca602b914e9e4b3c940e08f649e4b3ca479281c91f313ca60e381c303963ca27b2c1c503863d9294dc0650a3e1edc3fa814a86ff0abc1d3837ea5331abc1115297807a03ac12c844b00f54a5615783a7252745ec3eb837ea52315fc0da528f8abe4252946c6ab217e00d42e18224a517015c057528988d20212943c6710e090ca622e8153065248ca942c1d302a14a0e30186090d554a063808676a4ff1604382527d8a8e0d2a194c31d065249ee1eb83d50d55455e04782b522ad1e4e3c98230a4f30f441fe52778942108a93ac13d0b0206c2939c6650e3549c624787fca4df01b40e980dca4db21cc935c02f026d49a61d98704a4cf204c25d526580a602ba931d14b24c3006c85a525587460dac92a525f858a0bca92ec6750e09496e2d985dea4b3152c0be525780a6453a926c0f700aa493292ac2fd06c5494e1b88649054949461c480dca49f0b0c0eb91e6a49b0a5c057524b83ae42e2924c05d07f9491e0a880312191491605187470f0d490e1188013082949062568428a47f0ab42fb8658a1730b4485c523d895a109a91dc1d3067548e61e59237895a432291ac4cf243548ce25090c885370c1c3e087dd07510a6614d82990e0948c61e590c8a45f0f2c1fe522d8d5a1c12915c7010cfd48a628f814aa44f0f2c214522587824552911c0250439488638c859ea43f01548a7521d8e7e01ea90dc72d0f7d486602790b4a42f17e490ac3c10829484e2508428a3d3012c8a751cd898a19fa150c2d1095e037214ec2a10e020a728e0c71905a20e8a8dfd0c30bbd46ee0e98154a36f01548d8c0f9229d46be07c80aea2d30f2c20051638dee1f8c1d543d187a20f3c355515f838a1ff289ec491096d4466183831321a31f2c3df50cb809a42d216ec2ad048e0394020827905b90cee086815086670ccc351833aa13b458c20a489b893a46ba16ec08b05b9225e0459168912b019c8db47bb80ce1eea387c6eb0e1d1cc62498730912703b48e64891891e12ea447c2af23611fbe04887ee8f6f12543db488d8dd64272444c05921a1221e03891e890ff12348df487781164702439c059043921be375913c90db1bac88c486b889e432a374c6ad0dd101ee031807a8c7b1bb431e463b8dda18ea31cc6ed0c7118de37686368aaf1bbc2ab4177811a05da117c067045d029604580a484cf023c1334179811a05e20bec08d02f9105e0348416882b01a420a40a18116028223dc09108f5104e0348412883701a420d441980d210620bdc08d02f508d603382348463019c118423380ce08ca0a5c065029511e604884788147022c05140a78116029a134c08f04d111f6048847c8e171bac38545558dde15522a9c6ef0aa51c36375870c8e231bac388486980da457a433c87f10e5213e43f884e904f21fc41347cf90fe1f3a3b4c87f0ed1210e43f884290a7223c437477d911e1df2394c8770e5120f643b88528f1f21dc3c747fd910e46ea3f2c8870ff91f8e3f287e28f931f943e447b38fca1eca3d2c7e50f491e0e3f287828edb1f943b64831907a20c240fc83d103d1e0641e878090bf21b442f485190da21423fdc86d0ff5211643688448e5b226c39643c991360f2242cc89b10b1212e44d884a8fb31f6443548578fb2215a41dc7d91075204e3ec88128fdb1f643f64839907221a242ac83910a91e4641c879089b3219c26c478b90ce1e2a393c8890e4d1fa644487e88def225c37b4875912a1bda437c88d0ded205644986f68fcf224437b469590ea1a52396c86f0d29136640a84d887931f9c1e440158e5a0052395c72b00291ca639480148e4f1c9c00a521183860ad41bf514780ce451a903c1b9240d46260379188a41f1b2c37150f5812e43d2877c09721dd483602c90d8a14f01c485340b3812602ca2f5c6af0bd508f6037823c89030264240448581321212122c06f048909060378240847f01bc11f424380de090a137c09704dd143e358850e884701c4211415780da055a042c06b010902c604980b082a301b40a845e98d5e17a22f8c6af0be117b635785ec8bdf1abc2f745158d621452288c6b10a211436358850c8a271ac4289408180d60202372c6ad0dc91b9e35686e6a12b025484a418f812a063a212c0710849109e0388426a4171b2c88150bd87a642f2857c04f215d422e037908aa41334ec0cb8d1e8f3301b43cc5207811a041c0c98176a40b1f143d8c86d0f6106b61b6829e835706b438181aa9cbb39740ca81931c59397672e81971d81480e12382dea343202425c442980e2)) (q (ReplayFast.packedGroup 6 0xdaca0e54518c8e17a2a27c36d05da0ef2a26c071289a10e42228f00a89b01c40358d39085a34daa15c06d00d650aaa18d43111b5512e21c844520a5512611194478c961c12a22c12f09fd510e3669102a88301bc036901382c605ac796429b85ee0a6a79dc51b1e753f767ee8253202550fe90d8306a87b091c1248dd2a8774e4c183543986e60cf2a1bcf451b46057c7d054359e9e057c7d4543380de01b403594331a9605a4742543380de01ac0b1815d1a5950c64b7822d1221245e4bd8917045a2372a17cde302c23542a15d429285634cc036806b285b05646a8542b80da50a40358d82a85350a40af81651d1150a675c815b1e5d509e11a8761029550966ad81591a79508e011801702793eee0af8fba9b1f01b40358d5f1b1e05646a0542186f221b4451c3a90fc6228aa0fc2471bad50762bd8187035d506e3e083089d1b057c0b28e8c9efb10fc7be5419849e365aa0bcd7f049e36027d2c25104b23e92a0ac38b28270d9c1dc49018416083c480541180de01ac7648eb304a234a2a07c06f00da0e6417e833ca81b01c4036806b1eaa37740af8fb2a81709341248fe4a81301c4037865f0c2d501e038806f280b170430a51018dfa4402a01d0b5003a08f21bfc1bd06fd50061568894a7ff09bc9fec2fd27f70da41af53f9839a05429fbc1e727eb0aec118521d8b02143216cd21d1019012e02582d8a29301448a453f3803e009c0168033212214429f8c4af08453ebe7d7824d1f554fbe06480c70e3219b29f6c107032e05e29f5c6d10e394fa689a823c82ef09d49f48177000a00449a253e98eee1dd43d4874b04ca001c05053e78aa205f29a2c2ab26894f960e0810b02954f8e03281c922f54f861ed86aaa7bf030c06083cd00b600d29eec56121ad4e3615982348f57016c1ff84030a1211ca16cc0f50101099e048863503d6099c118938d0f39099e16c82670f564e363ec865885b30b649c68658a7b7463436f53d989564f5e1ed8480a7ab205442f8636a7a7054419e532186ce4c829e8c12b025e2872459c12b025e22ca8f0c06d23c14f3e43d88410bb120a641481a2a79b1b2488153cb86ce1c129e4c65f0d9e1c6a909c6b70db111c6238921308e94f1e0268082a6070f9c98184fb0d1e1a4c2ef939306114c0e40e8821108a1f2498153c58b6a17629bec6850d0e4df29e1c57f0b594f06368838f0e3d4efe35a86d889db1a3c27685dea4cb1c0437f81b124ca06ba9dec5c10bd14eee1f883f70069480600d92008167015c05953b99b5a406c219901c8f271e4c03d53b7904614929dac575025a4dfa3e8c6cf0fa1399e13c8e66a767048427c53b185661ff29d7c6c90dc94eb636586e4a75705247ae53a9819a4e9e015823ca74b207c27b53a3812600a400c8095036704f40d953a19d723a740ca8e249ca715dc729539f825e4e7618487c9110a1b724a9c57312a54e6e0498019012e00ac9ccc22305494e5e2a0850ca72b176c9c9c8450f893e1e1b68093012e0bb47c3539185ee04ac184538f85ee0c223acc4970eb14e3641c917aa7173ac40ca8e1ca6174c2c37b53898416084c4724eb58b6a176a729c099012a16542b44e41812e39047298195032e3ad2729ce410126025c71081931ca52576321895ca70f0dbc93a538589a213e29bbc099012a15e49bb5383825604bc45b53818d8e444a9bfc4cf0a6213e29bec4f926f70c249bcc7c9104149d604980290032025493a81aaa6ef136c2b55375803200ac10e52f5819600a40ab5101a5320a927c3c64905453a6e40a88450bb139060498097012a39047c3819b1d353aee42f86389caf006401582229c8b39149ba8ebb032e395a7c5d101113d39167228f8a8e6b1cd427c4e4b8336064c72552d789a24b5c3f34e9fa5ea13da722ce9f033639129bac193032a389a9b9c1971cc14dc616381f9047d4dbe160936884ff1f04429827f061907fe0ff82010d554db6355820106c54dae04782ab22f54da60f8823ea6cf46bc1b8914e88fb124c1e3841b23aa11f29b2c497078e17ec20d536384b2409a9b0c0e501de344a9afc6bd0e194d7623f85a70acd4d6e2578426a6b30afc13751c384e2470a9abce6f007e3bea44cc89910f14d5684f86daa6a716d42ef5351a67e037404a8362a69f4614849534d86821b9a9a5c03901454d1613a9344a693113c2228f6ca68f016409e534581421d3413253438382042c0bb534185860bca99fc0970592037299ec2cd04790416082810b1c314cee32480aea6731c9c39e533780ba00d299ac1e904ee0992999c5c726631b4c355532f893617d420a532d81b6032411f801d01014cae0e6811502ad4c36253930ca65318e4993c37304c60d72992c7010dfe06ba991d0fb0fbd4c861c282fd06b9161e2c386550e154c7e1de924f0b614c762d985daa637212c41f53198afa1c1298bc57d0a19050636686e48277050400d813aa62b1a942f4531385920e8a988c59309014c3e2a192f2a61b0f4c211530b8f060692984c6ad08094c1e35692fea60b210c42e530386161a442ef53018c8e19fa97fc6470e094bf635692fb86e21016324870487f70fec00f8404a5f3440c34f85eaa5ef0bdc3e48306a5eb207c43a52f38af2136c28752f18c824aaa977c5850aad4bb626d8512a5d7081418352e987ea145218ac2f706f20c52973c81510be) (q (ReplayFast.packedGroup 6 0x10e47be426780c2056c283806112960564133496f8ae2134427b4507a8a651d4a35894b00c20484037806b293a056ca4f85071afe362c2fc85a512f6147c6c745078856519c0ad842b12de150c2838f6b004e005c38283ff280e1b4c1b3834492df009c00b840112de501c370854892df01bc035949f12de17e46bf496f825e25baa4fc06b1b2152760ac8060a9371c2c84d86dca8a701840ac94529f97079c7e55453929610e4a2954998ac2063aa4bc5a70e09525610e85ee86a70234045808f00d64d9c68883531a314d9e061801726cd260e32d83b11305524640c84f6a9071394355547580c2056ca3a4e4d8336064c726547580c20574035806102b23632a35c061024250aaa26c791042d488ea4884450896420a7b7c2951ee1252e0308f6f024251ac4a5513f84923f9a7b8c01724453dbe4a5816500c132960cd80e30145260e38383a2929701ac038806d1aae01840ac8d868a171a9428944058ce6184a030c50b130601c403580611b0e099e0358d8500d610c46c840618a16260c038806b00c2520c6ee4061a8ea142c4c1913f080a01c40358ca5289a252c6f78d391c0601ac03884431bfa06fc0308f6f0e090186069807100d6018401286750c9219bca328dd104de38146fd82ad1b8a12742fb8266929744fc4c1850b289a1014a3a858300e201bc7b885ad1296508c2fc851f12f619bc309494b8a1601b4035894b1ac1513601180170b4e15f42bf8139289951ee21b947a9ee3260c285913f194a3dc4382544d80d6513469e4ca580d6008c00b86b1027a32924a5c4050a3e252aa11c06d00d635542188d609ee3525403584311a6e3dbe7b88f6f284552560358d4306d63dc2a3ac50b130601c4037806b1b6636c42188dbc9ee3008c00b81369edf150ca3a450b9ede112c7b8850aa92709e40525491a0e6114483b4f6f80e2260c7b8806d1edd523e32393bc9f87220436f4f71887e10cc4c1806d1ee2057c7e34983a27e1014215806d004e005c7e183fd0a12260c21f8e9302be3b224c1c06b0856009c00b83fd0a1201b46928d430a3e150c4c1862b11b95236036806b037e07246a3548b8fc60ea27e1d13f1f8601c4035806d291334e4745815f1d7d52161b5818ea8db1f24186513fa27e10ac0138023002e15fc2be83fd290a04fca3654878d721b72a42c023002e04fc038806b290a34e42248f00a90b10f42178d36a8db01c40358d3f1e1a10cc782512da25a1b6aa07c43b088e37ba9c2cd3f0876350a8b0c43f087a3c7a89fc4052157160c2d54fcd9f9a41d422990769f9b112422590849baf10cc21f843d20f923fe0f58894880b23fc2028dd7087a10fc0368fd502be3dfa7bcc023002e0dc409b4f7385664cd2787c43d087e10e48444dd791fe1014038806d1bae3dd40af8fcc9c1f0acc8b04dd7880a114c285c07100da3f440af8f78880b23fc787842b00e201ac2028dd71bfe37f4220850b1bdd375e035842b1bae382c216850b1be9375e035842b086a10bc6f9850b8a1616c2202c8ff00da01ac2028d511bc605846c1440591fe383c038806d00d610146eb843b1aae05846c34dd7880a01b40358d6102c236426e4c02504dd102e701842f1bf1101603585a3196610146908e110b4642ac1b4806b0b4642ac3808d8d1966034c061840b1ee60bcc6eb440b80de01ac6dc80711bfe038c045806d1aba06ec0698025055a093c205827504de3722205c0610816428a855c06b196601c46ff842b0e0a3844a3384311be91016061801726ce10148d74fcb848e50026ebc07100d6375a7b9c07100d642ac1d98dd79bae374421d8dd29ed7009c00b86b10d5e1002285c027002e142c1fe4e0f80d601c47008e0f0876384a47fcf0f00e201ac7b588ff0b4a380470984311f8637da47fcf0f1ed63dcc7e588ff085a44fa8d0c7fd234144fe0118017227e01ac6fc48ff9e1e3dac7b98fcb00d63832205c40b11fd3f3e0c382fd06bd3f2e035843708623f0c6f94f739ed63c3c038806b1bfa3dcc2218fc31bdd3f16368940e9eef15c49c24f739ed601ac0388e029ed701c40368f6b088a10cc7bb8f7302be3f2a7bbc07100da16947bb815f1f9d3dae7b58f0e9f871424a114f6b8046005c89f807100da3dac21c8f6fa8da3da27b5cf6f1ed6057c7e14f6f8b4a3dbc0af8fc4a907379c2188ddaa9031a1c184547f90f61f049c75459a8b2113c2289084a8b3420422990829e1f01c403594591a723c3c78584511e213c3ea2c806b00e234e47878f1108a616947865459a8b210e421f843d1e3e3c742d28f20a8b301ac6a0806b00da349469481611a7e1694a2c8d3c83df07bc0f6872ca8fb1f143d1825ea8f710c46f954798b6a19042ed54778b8217aaa0fd41f1b7951d61b7834aa8e716cc2ec46178f820c32309c6170d3e184aa38c1bb1f093e3e21990549c9339247c781971cb539260cd81931c9151be34986870a4551b60af8fc0a5ff1abc97f546b80e201b4799815b1d7d51a635a870aa8cf009c00b864707fd50263679408a3ab475423c546581aa009c2405463878e11e2a30c87b28bf1f041834d659aca34a468681951a4d3596a2f8d13032e3592a2fc19b032634422f0c2130c8a1782a2ed44b1bb9516e4208824a8b301c403594579a8610dc69c545580e201b40358d61086e355aa29c07100d6364421b8d86a83b) (ReplayFast.packedGroup 6 0x3e433f473386f21ccaac2c69309f9560e3208c388d0b1bdc43a885325521f2440f887b0d0a1ad436f908f09ee175451e55818c82283aa73d20b0a56539aaafd55f0d5e55f2895d12b0db155fe240953b893e12ac33b4ecbaa761202757ceaf1d96065471b557d8aee4b1aa89c49f2a2555ee271818d0acd55e6107931caaef14f436e55758716545c38f855b21bf1a8c86f5573893e1202ab8c6190db555be3e387c9103e1bdc34584fcaadb0e64ab5c6d10e3d55a697184fcaabf098c23b955f182a539460c555f86d2557cab2c5772459557e131950908ee5594a72955f1882559e295852f0a7215dc2d484c517e1557ea728a13026231049be86dd10f61f04971955eaacb098ca8484770aee45dcab28131141d559661c937d0dba21ec61084cf2abd558e17e9332aac30f4c2538480aabf206427c81311426216c9518a0eaabb11ac0288472aa1315ec0c39508a97752ec38f555b89a2133c636555985fa0e5c1ae5399802e00949cc55578dda16d432090c30bb5518617b9460a7ab1bb42da864127a95556315861f1581554ea8e86dc8e1f1afc2c2870ea9ab026401a813729a9554606c83a2a5b714ac96d554f821e04da49fc061127d46361bc918caa9b00c400f813caa9704841845549825e0c228cdd19b0db94a8e32092a2aa8f189c567554586963392aa1c6c106f21c32aa0c6bb0db554fe1ed8486aa7b474c33d553b87b60f342f44201840207cc2f55505aa0a227aa9cc52f0a722fc2a9bc2f724364e3aa9ac3372a67073408a818eaa631b74a97c87b2a5b1f0440c94e6aa571a4c27c5529a8c21b7a399c733271d53ee37594faa903214c3f3887b21f6520436d55278b82548a96ed2dd034d549612385feaa471b2c30755218f7e0c1aa8fc22d062d547630b887a9e1f1b24939486b9e1e21aa51ac13114695456a8a9272aa370e74a8b51fd8c4e47f2899c4cf226546060969180aa33007c11153ab8b0a4eaaa8bc71f2a2b1a5c3825513895619ea44cc8990db9544620685fcaa1f16e4327863caa1b151c2d45133826244caa85c40d1e1954262b3869b258d44ce35c9132aa0f1f24184547fa8fe424a8c6d18d2125541643e917eaa071bdc97387c90d220c22a80d0fb061153fe17b886710b953f63f390fb271d53ee429887b22fd4b9e37692e6a9f31ad485050fda1fa0c32a7bc13129e553d603088aca9e713fca78d379061953be0308930a9db0b2c33c54eb8d921c7aa74c10f027d5396376864129c9539e97184f8a9cb16d4973530b82624c2aa71c6eb29c31ad49545185a30a1b7a9a2c6b9255105de1578176a2af070c8ab443d8c3210f2880c6f922013ebe07293449f4b3e947d754df81e60b8a94dc1c925351cc60768730a9471a9ca5154558966515285cc0932171524e0209492a8f70b04a014fcd887e51ea6ebcdd71f994f9e0e293e6a67703e499d54dd81ce028a977c4d525dd533615a8264912303c4448488f81de223a3f7c4930fdd1ede03487b6a72f15f49cb54a18af653329e7c579279d07ee0fd94a0a5f7122c97d54db83a25262652c03f19494d4e3209352a7f304549fc536181d64d8296cc37910d947060eb91c0a55715c496c487781c221da86fc36721bd4a3e0e8928e9153022c04788c511524aac45f54d9a986534c05754d78906120426d94d5879a144a961c48309020f6496154d3803a007ca68c26f01b61202a67c6ff0e361c8435083590acd53360c38568a9971c0437f94c9830e531e2b386a906c5531637f85aca987031c064826f00661202a60c4b105960372a5fc4ad1ec952f687e8308a9771a8c1ae54b984260a1a9e7c187279d52de37291030c22183c166831f095a3d942f692b783e208f247dc64711f62552955d2ab04264adc43148fb8c9218fc045808f11f6084c4ad828725ca4aaaa5ac2fd06694dfe097937ea967083c466494792a2251c9878960a963136c98b54af871e4faaa56c61d041a191498e54ab8582090aa54c61d041a191412f931d294f21043d054a5805e006c11154a386be0d941b490f4a9430c6c120549f83e20902a4ec6a70c2952361e08416a8eb03e4058538d83d64e327c9c5711f254dce831906f0c6a40d27c9c5751419393672693731f2551ae2be850e993f1b0c35c86bf193d516607f85aea8ab10e491150d38da617043074f0f9e1e434a870c36305164382435cf0f1c1a21ac7084f0f9e1e5162a29c3e7150142e603580f52171508e0f382b9045d47a607a91e8a7eb15dc9e7c4db0acd4d9e2e48034a5f70f0c23c513f87460d9c1b150ef83f243ba7eecfdd049a44fa7bec049088617541f649ab9356082c10789d0935726ac10989ba9ee319241794d8b8afe4bea654c6130c1e0cc40ab497b858208fa4a5c2af01e642b239cc08501060324283c01f219110f635b85b3279e1b6a1a9c2f70e71099e2fd93f480c301b4030826712960d4c21e843f1efd0d4e036806b1aba10ec6b0406184ce252c0308353087e01b40b28f3886a7141c036806b04ce252c654897b292e4d9c1a98d0f00da01ac13385071952252c4bd94970b4a357ca468d4701c635841b48d8a9ed715446ac4d8b80d6099c036806f1a96252c2fc84991ee2352412581e71f9622546a782bb0ce6358a4bdc42b28ce508a3c7c7490f1e085a283c2670a0e01b403594551ab5141e4a5826700da)))) (q (q (ReplayFast.packedGroup 6 0x1b24a7fc547220553269c78adca7af4e3c5b14fffa57e1bb409885750dee1f249c78ad525d654c42978b7a9ffb0d9caba4f4190be1c6c326863689db1adcab84201976e13b42b794c909da2edc10093d7183a2c1460c856f2ac2305410994ff18361ab491693cb174a4a4c2408033003e0f641ed82250ace30441a783510d561b345ae932b06f23d047ff851f1ff953fe60a82130b6a1bd436b86b521aa42829ebc56f27ae532635791772796540a9ebd4c90aea285c509856f0de61bd423b8a0f0b6a4f5c50a86ad245a4f2c949848107b20f6c2b38a0b06a2133c35f86ab0d9a1b2c4ec94ff29cd4f5e2ba8a0f0d6a316e2ba89c9042616d437a8cd310ba18dc850864d0c4a19dc26289f689db13b460c8bb72a2613b41008bb708ee5584aab92bf0dda307440a885f211e316c9908c1527aa193433b8679093e120401991890c26305a62dc477257e1bb440a885f211e214c44e8c5b27aa1934ab08c171836548c94993d698b7558462f8c5b176a1ab4949848107b20f6cab195232b0e2dbaaabcc1d2aae557aac2c64d25cd555e36b8c1504264354aab555fa57e1bb4429887b16321ad436d862714a14b9e169867c89db0804a6492e714262edca8984eca9cf285c8478a1089db2edc10094c925ce557c4e4958526421bb4ac087e71086283c50b94e713b216d410984ed23e70bdc8f955878c9a550aac2c6ed2b02205442f956108ee28545078a1725264f5484784810c9a28441ed9522aabf5324342955eaaff283c4ec957d842655de17b83068d0b1bb4ac087e710861bdc3e48a0f04264bac342956589e64d4aaafc9c9299315ec1b594c8a5cf2edca898bb725ce557a9f0c3d927c1557e0988b0f2a2e30dca8dcc4304261baca36d46d0ded4b9e5db92e72a2745dcabf550da8ee184c33e90d322814b9e5db92e6aa131314a86549586ce48b2973d2e7292a04c4a735503a5261202a73c6ed257e205442f8875103e1bdc3e4847725ee423c97594d99872539c61a52f78dda4afc37b87c925ed525637692bf102a217cab0847716162c4c58893d5211e193458695230cee0f6cab952e78aee4afc97386ed0dee1f24a4a94d18d6a1bdc3e4813125520c342958539042616a42628bd4a92b04c497bcc3b25d7084c18652e796261bb495f885310f621d440f86f70f9204c4585917f061a0c242ea9584a57f1904a8951778066007c8bb529381b60324a4a508f8b72193c31b4ccfa50219e416080ff05e5328e262867684032edc23b8263257e0804651856f2526333c84741b3a57e534ca6c81b2a11f1bd460c8b05182a306c2da92a30426217443188430f66176c141862505a64baa667cbb7194615bc9498575211e333c34d8a12a5271ab49e594d0a11f285434dc36b030e159c34d8704999f11dc1318bb729b2534c95f8201194615bc2ba8ccf25462174a6c94d3257e15bc0d98cd390fa43ec2ba89c90426423c278830c999f06cc5074ca399462edc95f82011832098c23b94e51829333697b86f6994754246678ca3176e4afc1008ccd1425333e2bd818727961a6c2b34ccd84c611dc2bb93cb0d36159c0c394e5141d328ea848bb7257e0804a698191027e328c66683672aca3102666c26308ee1bb409894e52a26540a651c47725ce545c09894d921de55842bb8ca299930d9c17e838506bd328e1d293cb0d36328c6678cc919a632dc2b386f700d21264045817506b21e0c3e481a1199a4e3c0df80e305724a4aa8bcc370c8a2c3a973c13104c61bb4a72951310ea4b9c40f868f0a7a13e2a89c643161506ce1b58187036554265db94d1a9865344240803329db09bc15f94eca9a3036ca4ac2f32a254c2e24f85aca57f00bc01894d08403534c100803322ef0f6c1e694948403120410090c4976f2edc2b7836922ee545ca8d839b257d45dea848369176e15bc916847722ee562cabb8c1918362e941b4856f245a1bd460e957d0d3a1abc1ae8c1506e616d4aaf930aaaef0da42b7922d0dea15d45098a17142a27a4abe86b50d3a1abc1ae8a0f06e616d4abb955f90f6221442d87e30c6e0ea432682d30cf60a7c8db82a2a2ef54245db847704c60da42b7922d22ee306460d83690ade48b460e957d0d5e3054951885d10fa4c2e86a917ea5d747345e7517786d215bc91685751426285c50a957d0d6a1abc50792a310ba21f4abb4bb786d20264a84955f2b1a2edc916855b06c20d8c353830305fa45dc9758f0f0902009c8e980dd2b0e0a8a975d58d2b160e8a8bbc0c501b2120400f83cd229e0a942f48222976f0da4a84955f2b1a4c2c5db4bbb85ee4baa5dbd177183254248bb83692abe562cab084772b1e2eecabe86970d321abc5da93d50c9a193c3078bb6ab1f0da423b957d0d3a1abc1ae83730dda305432093d5214a19349ccc2d30cf145de1b495092abe56348bb930ba9760e7495fc0990aee54542408027257d45deaaf950922ee284ca8483692b1a15dcabe94c70d3a062c1ae81312b2231028bbd50926161bb42bb957d0d5e560450a91770d094c2e37683692a12557cac680990aee55f4a63869d0d5e05d40c5835d02625644ac1930b01360a8c9cc958eab2354c4295852f0a7216a424f84c5099624cc9a85531a6fa54c2ac7c5ad093e474aa8fd51f13e5563606380db05ce1204151801f229d562e1769589853e0a8c02a914f2b0f) (ReplayFast.packedGroup 6 0xd72aeac20b2aed3ffe3778ffeaba71f741d655d18b8217b2ae7c35f06ba06040c190ef27a55736095830cab9709e418655c98f822092ae3c3cd09095716413882caa035404340868d2739517e8bf90a1a14221ec348945eab871a1ca1d55c1aa3a1b7aadfcb3f0c8a326aadec649258d56ee3bf878321f61bdc3468308ab73191c765c49f1d9556de32295b293ab28e432289d4a9b3185c44e47338256077439954d5858219e20d9c1b329aa15f4a6c55b5966255f45c555b38426333252ec213041e2972ad8d0ef06b956be1b1835f2b5b0b2413755ab82424452ad4c14904263cfaad3c62514e5569635a8c74950f189454355a38426295263ac6b918e941ce2268447087641caaced0fb10860c2cace85dea97b0bdc09594bd0349568602d83feab3f04849c7530b879a4c2c2405501a5521f9c343950095e316e45785567aace4d4aabdc6410c862742a6ac1b3279e136c2bc957b261612040198027003e5352acec3df0242144aacdd395061956660778fcaab2f15e426d805d00b2144a970d12f02ea4b82acac3792149564e3238676ab1b190460a52af8d5a0bf436686aaa2ef191c2418485093e12ac9579176ab171a8c30a557189aa2c52a9dc6771ee219f2a91c2fd06c90a6e1bc829aa6ab19049aa93c4aa3713546275509908a52b29d2d3c5274a211aa73c4cf18e55316a6286769497084c1078a4aa18715c46154563a1864f120d9c1b30ac61bfca6cd30b0905534641c87f6a99f0f9c5ec54cb825e13e2846c7c92119532642187dea7af15c461952f78c8621d28bac6b7255144a632786bd0e153ffe2688e9e9e1f0bdc438912898c708348504b73825e54c22b1c1b32a76120a100c6970d32183a0d9c2010c7e1be437f86490c8e158c0d993c92ada3c3c9618b7325ee272c50e8a1f13b6288c10985b51ffd2dce58d8c5d18c62dcc63382130d8a45d297bcc1b279230545828c1716ba1b149eb41b38ac6306410086490366158c97b8a08a8cb193433e52f7a8ca08042b18647182a4bdc10985b50c9218fc60d94c9174a56445ae82f72a122f3c09583090f8a21142ed8629152153262da8a91042618fc16b95711092176c3149509179d531e9e8938ea8f7082c55254658ac6080437f86470c7e4bdc60a8c1d0d6a4f5e10985b5214218945e784c50b5214ac9eac6dd26f721ec0958616a5ef19245824ae981f651ea2b1c2010dfe1be42b18f0f25862ba4509952318812ba6100856325861bfc37c8f0f15d24dec50a956d2792519431f809925ee16d410993d4a5871bfca6592c30956533a9eaca111ffe276297bc64725ee283a9bdd465013219244e492f78dfe2bbca6592c1299d3c3e36494eb1e1e1c6c24093d907b2159c1ab86aa95d315d437682010ac655b432386490e021bfc31f8477026221d43f3878121f62ba497593d695d304c42ba956d27925324a7293d504c61934a6394bb0e3605d41c586c9034207745744563840219240d985631426191c324863f0aea30dc098951b161d48d69bd84fe99a70bdc4d583068d0b21543fb45638ac6080432481b325ee191c50782130c7e11dc09794d10d0a2854905852b260654244fb468588ee191ca688a0f0426285c3428647141e16d4324863f08ee334ca8a885d13b218dc3269234a9a3191c507863f1422539c42e8843295a26ca97bc5630402191c37f863f25ee534410981310aea1bb4a3654d1826215d43768477102a21d43f3885f103e43ec84794d129b14bde3238649026215d497b4563ab16080432481b32b1a519438086ff0df218fc4e481310aea1bb4abd847729ca21d43f382630f0243eca6381750342564c2b1938f15a9564e0ee8ae6ab17562c100558d88ee5634ac5559185fa4c841c286cd067e43bc19a558f841e297aac6c649161a2c4c4e4864f0aea4f52ac5c6470c922c2aa69c01d2311158e369809919924c842b194d303fe558c01a41b38dfe06cca6555098dfe542291ad5610c92184c91a90ef264148d636995610c92183c30983db04761204064849f05e619f2578c40d0c3e14ccac54aef83160e742b386a10e3d2ba609886ed15e22bbc5688ae9271e1aec2dc82f72469562e36e888110a217f2ac3c52b279955fe17b86c50e5954462dc864f2a2155c63f187b30f920eb4ab88288aaeb083c528557183360c32ab3d393061946768ce867ea35746ac33f555f85fa555e3698338aa571f7c3b481729ffb3ff443a55158b6a1bb417b86c12aee1f143df88450e5a13a49a9546184264a4ea30909289eb1b7443d88410f824d4c27a830ca2e754ac1854ffd903e4dfa7a0d37b26fd331e0ba836498b714ac9544bb78d921c6a100cbb704023ff46638c5b18324afcab6847722e630542da8b0516ba3d0460d5173a57e4f2460a85b5160a305c5ae82131fff1b148b94cc7a2ee540a62dcbb704023ffc6638a1308ee55b47ff93c918b64afc50785b51392276450a8f4184260bdc3648f41060d316e507929318b61adc5085293a57e1bb43f390fb2afe27227ffc57b06d654549614cc784023ff4ab68bb71ffe04c42ba8c372a2e06445b28b0f271e084c94987c909021bdc0198031003e089409f8cc6aa4704c42ba95672a613ffe5db82012ada11dc7ff95229e833d043e25523a57e1bb409885750dee1f24a9193d50c9a1c6c364938f16cd548e09893d6aa27)) (q (ReplayFast.packedGroup 6 0x304c6178b61183e2c242da84cf24353a7e2da921a97170dac1ce818106bd2c6e1cd86670e392b5e5c596972b691c8e2cc872086a759bc1a986c916221a6c36496090d9e30fc40a8845295a2a721a9d51b06a62c44a8d835326a61bbcb37836b188216d437b87c92d525764aeb83990e450d4e377966f2c8e53fcab2936706a63a7c58d4353a6ce1bbc2da8ad7160e2b5436383532d3d2b5e56b969116295596b23966f0dde1bdc3e48213061a55f40978b5caa371a6c618869b185e591cb2854a187ce2f4a960c57f25821c6a9b3c4d12ae14d4e268951aa58757fc38e52258736580c1ae469b8afe1654a5092c30d351c3e2c2870ea3fb01e46d346398b7218e22c3c2f70b0e4d3a897c36b0716581438e81812ac92e265c49461165d2ca695987c9060e084cb4196be94a31ad48fe8a5095c743e41de45878a5656ac28742db965213545714285ab86176a023c58509aa084c35a85b50c821bb436e955310f621e443e8121108221c484c8823050a4d4c17c82fb0b0e44bc29182d505b6011c1be806924494bde2e39366904f190444e889f1082209c75a96bb26a51f6e35f84d506e60c7c19187c32d86227c3df87db104e0c34b4d83aa8e1f135443a870f10620dccaf8855290871f9c87d884325ed5b1610984f0ad87208c84c84d50b0a14943e196c1828650e2415c58510555afe9a78adea87f204c3c653458dde4b869a2934f15b120ae43d88791056426497085529e1f19041068f0e98c716d43208c6291331ad444c4fc39f86176a9dbcb1715b62c8426784f4a5b74edc43c45df84261914a1f84cd04261aec17b83070f8a1f2442288850bbe4b6c36e56bda8764d4ab45c84321f60c3418381210d225a2c289521b84260bdc90d559d913a227cace8870ad7710c429155b187321b44ad856b98c7e4f2ab5bc6b90d762de2571c4f515c556fe32095be98c7189c63156b58c4e297aa8ad51519995ace87781812bd9219e17b86c110cd5a8632286411679559633296a0a5ef191410992eb2aca581a445d18f09691c8e0ba826325ee222c41888590aa61c8c31c56b181e612dab57c6452d5b084cb0356ab8cbe4f2433c924f0ced5aa6abe8b669f8721147e156a78c4e299a391c5830c9a1c8a84fc0f30562428a787c627213d13d635d8f0e89e313d427784f12acd5a96322864116355a8e3d882630505427e36c909f1d69533e3638149299d5a8687c83b8a99f533c2a9569f85ee16d4267921aab930c24ae48524ad3b01e413055b185fa56c4a5a543f85ee50fab4dc1590a4958361b5802f2c1959261b59648a4371b1c90d9576ad331cb441f8eb4ad235a443f356978d8e0bdc90d569586824ebaaa4c2f72a91563e109958eab3b1334ace55a3841e568ab49c4d52d230bdc3638866acaf595cad7568fa656054c01783052b5d5a3610982d705055a2e1ef85dead134b6488bd1172aed444e3609112ad0f16d431c5685841e5a129b6d36d2b5d158e3768562ad0b55dc9c98eb4ad071bbc3768b2ead03084ca1d8eb4a94f529c130567f8dde1bb464453a58c524e92b3ec2cb221d3aee40a85b51d7559ee3e08766ab8b08b42ff54cfab8a149274fd4cf1d3d59e630d931cacef4e4c2ef5675961e55f45b2567382922c8ab38c6c926995946b3786ed2ca159be95f9516acdb19fc8f6846eacd749ec2145657803a00bcb2b5669835e06c4b33c0530279599616793e8acc717a4b30c05d04394bde37692f6acbf1b7484d870ca96f1704a5b565d8232054ab2dc01d005e04f2b2cc481003e595e09e81aeacab1bbc3768c2eaca71a4caf556518dee1f245848b612aee082c54a564f80ba44de89b83fcac9b43bcb25c31f06b9592698980c524c94c4e1b1931306bd3d060978f40ac8f0e64aed564585ae5082b21c853113a1c2ab02c38b2c0959061d190feac7f1bac3768ca0ac7b12a4240563b818e4992b1cc665098219dab1bc1f326b158d629e8b72a56b1ae495a56338c8e51dab18c6a30e3958be1ef962d8c8e17c2b15cc190c862c12b14c01d00660ff2998c6af0b824cc22e8c6ed0ba1581e95987c92c0e0c1ab13c58322515896b12861f0c422a0ab12cbe30c562a9ab11c6ef0dda315a5b8c6bb0d6e2dc2b10c2f70d760c4ab0fc2d70751578e06595e2ac3b0254010961084db582c1ae4203804a080c13680dcac37025401595aeac333d6c6f1815f1f71585e995815701ae43fa5c8c6b50d761adc5c8561582a20ccab09c0d304da583ab08c35f06c2025cb05560f86d6582c01a960d830656bab00c36b2bb2060c1b595d92c0206040a8560b86060c1401a560586c20d7c04b86a32c09437e86f95fcac131bbc3768c90a567221495956078d1a1a1c9545605871643fc1b0960385961c72b00c2fd07321b44ad8833cabff0d7487a86aaabfb0e2c38f55fb879a1202afcc6b5273957de35783030b8a1aaa9afcc430c862c4a994c5b90c9e4ca49af55f59882190c58855f38a561452aefc4cd0d26577aaf8c17506bd57be35085012205228e451870cabdb0e1417e93d2abd7082c18355e98472579e30a86112bcb12bc86455e381ae075c87f55e1aa860de445155dfaa96144aaeec20522d9576e36682fd2b9f0dacae7428586d61ebc3ef83a906e60d740da826301360a122e8c6eb0dde324a1a9ce9f0ba20d4aaecc2fd07320d7aaebc2fd0732) (q (ReplayFast.packedGroup 6 0x1ac42bf836b0e0a080c16e8fed0d462e2a7f6c57f0d620dac38282dd279a586cb0691f32c2e3fb4350850d068a16c403f96189fdb15fc5c5c71d0cde16c216ec6b10afe0dac3828399073a59c45c586a90d460c141aa93b305ba055c2cc91c109063fb25c5c39d073615fc358836b0e0a586c5c585ab0b6245e4a3392a49fdb0d147ad906b20c240cc31a8b930292320a7d7c57f06d606ba5c5c57f07320e741b5961b07361ac4382850d0d420b749a685b122f224fc95242dd8b5219bc38d42038afe0d4c1b585410a865804b47893f068a080c35486a306064ecc58d826f05ba1f4438f8361247a166404a84830d3606d4025911b1cd91a6e35386a9026a14241ee960a85bb080c2bf836b06ae06bc1018357073a0c0c3518b1b04de0d4c35885430afe58041a28541127e0dac38281350a12089416e85a5238249940d880f70cf90b760c893c925821c6c1228093121a19c41098fae84070d4c2a1857f2c020d142a0893f06d65a3c7f7835d040606d4025911d1cd9080e34d86b106d6586c5c5910d0b32120c2a087d1247a16941ae90ef06be5804b478543032204d4281850903524b0c34f83dd2c1e07cc10180df05ba03ec736ca5d1f390b7616e8a5d01223cfc7ed8fe51fda3fcc03281c7055a122c8d042dd9fe239b481d904f203e3ed41d382dca21b15fc9624fef97161a6c1b583530a82150c2bf9601127e5a3c1cd90f31fde06bc9e183590b3247042418543068a087c59e905594ba3fee7f18ffb0c6a3fc27f7c36b0a82150cb00893f17160e6c879869b2c1a586c35883452d1e04d428185092786166438b91c109064a349b68b3d06b241527d7cfdb1fca398c7f18fef03d6010c7d7505581064dcc7ce85d520aa376c2288bdaa1e7130c2659350967b2cf45c995a9190518de2da86369f3b366479f815f1f3937262bf81b500aa2ca62bf81b5235e02bc4a2d1f50b59210e26284728a9b16142a645cf8afe0dac2e7869d0d46251438245cfa70e0dac1c585cf06ba0ee434b82e91b9244ba2e7d3870afe0dac5c5838b06ba0ee4174925d04de4f0c012910c86a7210c2e782fd05ea0d4cad5951717122ca4649c5711831210e42186410dda173c17e83532b56324c1098b090ae24b82649d60725262b5e2b88b6094a305247ad48438b9e0bf487945cf86a6173c4218c192a2a294456b8c758ae230ba56bd66f29c52946adf8c9315ad210e2e783530c822944a8a884318ea15c4a718b1298eb190459986b529c6568c278484386a6294432086ed18ea15c44214c7586a6173c52895150c821bb463a86b52d8a538263ac6410426581c63a84f094a316d432085cf06a64d9c5288b1ea6cf16d432083530dae084c86a8fc2a68b160c9e145cf86a61a6c8f99367268a2e24377857109a25abc56f929309ea173c9a75345a3e61a6c32093b70ae24d142b886410dda210a9dbc5b50dda4edcb5782132d6e13c29b3d1f321e743cc58251f38da20e64ae750f386a6084c9498b5c9d3f0e643e84b3f842654a43488fc2963b0e649f54ad7ad5a2cfa416c6eb0dda31a2387c3790751153626a90f286a715fc1b583530d3a1a8c18282fd105a1c142a6894518362b5c2bf870f18892b5e2bf836b030e59a24a2c38b077219c438e454dad420bf435489452c7e56aca2d8ad7188216d461884d10a9a2d048f98ae08a9b16d45b38c450a9a2eba56bcb1d2b662dd24a2d3b32c12251462085b515ae2c4426885b516ce486c6134c67818e02ba56bcc73099e2b5a4a2d609189e2c746338b7518b2135474f482d8d460dac2bf922d29fe0fec31f82fd060a1a749b395c32cd2087c0ba8357030e52841dc85d124ba25149e1857109a2160c2a9882d1036532aae1c2fd0d4656d61a086e4a6cf0dac2bf922d26ce0bf4b4a55ab860a1aa42bf836b030e4b7c2b585932cb155d61099574a767165496f4fff913e550a34ad18f0971153610986c1199a55f4b4482f70f92153434a470f9862309c5b3858527650d4e1a9966f1ffe0dac3879515186258fc62295ab184d1c3eb1f836b189e31aca8a945b0e1e3162a8ac36b0afe061cb2b53d7898616c24a2cc19182213544a286bf160a2a445ae93d7179d251658f8be916ee2ab431486c7128952862e88c132942545455d8bf9041e578aa8acc1f18661afc2678b09152a2f4c5b093d78c5225129d2c54722f13ffeb37836b2b6a061c2e88fff185e306462195ab18493ffeada81870ba259bcae193a5182215c46148b0704263ffca8a83e716be576c5e853a5ab6a061c2e8836b274a56ac9eb55db8d9a53fa9ebc5850d7e13549eb86cd2bb653fc1b987c3160a2f3c1098826a7af13542da8b5d24362c129d2c4d50b6a56d40c385d1183a4f5c589921b16d21b3454f94ff17ba0f9c9d255c3983e16d42e88c132b861b3410f94ff07f6528454a8bd32b46578e3149004ab87133c584921b16c156d61b5857f2cad533e1b581812bc54ece2b884cf0d8e0524a67852502ea20940d78819276556ae2b8870eaae31afc3608b809927324c2b88c68aacb1ffc405551b8d9653fa4a2c5b504260bdcb4c43538d360d4c4a2945b986215c460d494597161a6c1b5961b12894d9e1c583b90ce2443a4a2c6c929fe591c37a93670ae230645828b5d128a30445e786c7258213542c18a9102920834314852528b63ad29b3d6470de6) (ReplayFast.packedGroup 6 0x1a942b55033859a08fa7fdc2d10cd90c5636083149feb0c0c32194fa9fe710c46ff4b0f869641a20c2c57b09c6061434d857b161e159c240818521893fc69a994e718b13fbe35194072c153fb6a6c870c9f5f1b4c64186aa9f3b30243108a8e96b72d6c6cc940b1fb53ad608c86aa9cdb10dc2288ddc9b932e449544c8385fe320a650c057235d2ece06380c90cd92d6e5d98b5a99070c0401a4c818cda19f2639c06111a9319e167823e989f1ad4b2f4be781ae19b25a5c6b529352b3e3108ace82ff05fc0d74b499696193c5a44bb384a6091c6d6454da20642cc36683408a0715342814b939bce2e2e81e824d204d2e2626a8585224504ce2c09091006a04cc2874b5ba022502c6e74b3f8f9e227a59ec57f24592cce08881130d552ca6180833494b7296c80882511b9d2c3e2bd85649607445caa14af5815606c2570c34b2c292b7e35b8c8094b7093c12c8dac928b15fc3824827aa0a51a23edc38724a11ebe590853515f11c463d7853b0e211ebe5d985351731140e2818bb88a9b14f42a647118a622e6a31dc4e10901177e109959a8b9f12b4239454d8a6e2eca101c2030a7614c45f945038a622f021eec6bb0bbd0d4e1a985390a5e2bda1a9cb150a662bd2181d53917ca14cc62642db973214cc5d94203989e14d45f340478afe0dac1a986b1008e5ae410185cf05b60bf49908cc9070a58341ee826321de06041dc863b2bda0b4c178925d0a821a8435986d3043e02149e185830e220c0c36e888110f21e8c84c850314b62bfc313820f2d39140e8948b0c8607563c52f8b032d6a47f216dc3030b9e18ec2a082db0d6a1b7443c88230a9a2e242818b5715be189416e45038d6a5184281454d8d6a1b7443d8841104e189459e42db8ba2310c5b485b528c20b6c59943038b9e15fc358836b0e0a136c0c393cf07ba1f6c0d792650b060bd4181830527be04d49cb8e6d06e622645898c432d0251843128b5a8a07153459242038afe0d4c358836b008e5ae42e7820305fa4c8466483852b220f74131818107720b4c174925d04de16c400e8b290a062c44388c2132d161ebc1414203808e15fc1a986b106d61c14b5c85cf040616c42659265030e18ea101c5cf0a86251417a8711186231141018b108e230dac2a185cf2c7e15fc3588705270e061c9e78ae124ca160c2d2813505e22e2c1b98b1104260c1c3df87cb0e222e4c650911319051c4662295710b6a084cace94650e2125161ee8c31188a2c4410182f716cd080eab88213060e1efc4118c270a9a2d9a023c3530afe080c02386a905fa2514287850d026a59bc58783ff079a1f6c6334b0f8afe45e44a2c04705fa1aa410183530d6215fc1b585410e0a59bc633836b030e4ddc9e793b3299e58ecb204047928a011c1a983dd0c752a1e239955d21692516023820323e61b5c1a290690afe18948bc8826808f0d4cb3782030a8225141ee8c67008e2a1c59f8b0e950f1b7c43c909910f6216c420836b1d6a084c58986b526522c3436995cf06e61f0c5848585160d011e3128bd90c4a1ac41ee857f06d61c145438bdd172e2bcc5e888fb008d2a1e3138a8698cf209c3128c66928b2514101835323e60f74b378c678dbe21ec42087c12cea2cf637685b51d6a084c5848b0715aa135427a4945840618948f983530a82080c413caf328c22d3216ec21328bd080e1a9857f05ba080c35486a306060bf42878135269a08941a28a5d1fe91f6e0c3856a8407080c1a983dd05ba18ee2bf85ab0b62533c8e443dd86d6136c0c395af00662cf216ec20306a615fc1b585432d420b7417e8c4114ba0f74ae786a10da65a2c42e889f188a4ca461f43dd86a60b7417e83dd1f5e0d641ca837306d6080c2a196a12c7e061c6208a5d0302586c2a0857f127e43cc0da8b291b9216b405485830b3e12a49258ffb175e311431d87db184d18ee6398bfb0d7e209a1eec2dd05fa0dacb0d83530406150cb5085410afe04d42818509128a060462085b514ba319c1ae95cf04c61a7c369893f2d161ebc42e96870c76193423b83dd0cfa0b4c1418b1087bb130c265842701ba0f74b094c6786d6080c1a985432d420b7417e8945030e060428185410afe0e5463348278f8616d4ace8693104e309a633c373127e43cc2d6859f09622974b4587df0cfa0b4c1d48bae928b140c1b582fd0afe1ac4382835f2b5e0e5c1ca8025006643cc59e857f128a499259ec57f279e1a6e988856a85bb15fc1a9854305ba1aa417a869b0a260f7c52e96bd18812b860c393248d37319c16e830306a6150c1a2836b2d1e150449f857f0d621c141018135044a2cf47369275171606041ad869b1f3a084c5708b308d37167c25484ad0d353e760d985ad0cde3fea736c18726ee2e2a633c2dd06a60dac2bf86b10e0a080c593835724c90b761a98543068a0dacb4782030a8215fc16e8faf0302061c52e81b51b92012c7ce42dd86a6150c1a282032d4215042bf836b026a140c16e835f06ba06040c38a5d2d16217462090ef04c60dacb4796a106a61ac463396870b3e193406d84ad0c2609bc36a81fe98cf15fc2d684cb0102087c73642dd86a6150c1a2836b0afe1ac438282032c9206040c383590746036c168848305ba31025c5c57f06d606c463390fe96830d2c1994b27818e03141d14ae1964e2d049d58ae085bb087c82a420386a6))))) (q (q (q (ReplayFast.packedGroup 6 0x330222bc457084135de2be8cc38d624f2a660c195032204dc0868ca7994e05ac0b08d44994f35dc0af8f2698b715f435893cb03b23304a3585a50a8214acb4d8c5b0c7e066c0ce8195194e538c5ee93c125521aec35c8b5099835a6c0cd8195032215f428085ab251e349c0b58ea898b7066c0ca81912d3615f45ed8543224216ac2879407251e39fa398c49f2bf507662be85b10a82150c0ec8bdb2d3615f42d885ad297e14240ca819b2d6a4fe42f18d391a7a10dc6a145e382be3a3421c8e8a83b315f435893cb2d5e15f42d885090a0215042d6819b033a06540c8969b01361ac46538c5b2936166c2cc81d9031e008cb4f41d99d3a0764a5f8ea31d4e349c73f91a9280e00bc0188117071e1b4419286ab2a7e391474c85e30b963a9415c85f30e61316e2be85b10a12150462d86b917ea2ad431580791a85316e31f857d18b616c2653cca71986057c9fc8cc0ad3f16642cd949b0e02063c1c596a9005e0c141ae809526b25a7ab5acea31d4e10e46934e9da58a4fe474e56af8afa16c429585ad0b06067435894e30c7e1c145a5864d25015aa60e880950c965abc1ff802700625aa2b57c1d1012a005c00d96a9831e164c175969f82021f6c1dc540783aa0552743ce87280e34c273fce7f02be349ab4dc57d00a25a6c07e85b10a82020ab4ec1591c495a6e2be805100fe020423385b08fdb1fb43a7528981fa4a22b4cc04f04460874b4bc64b0bd15a460fc82c704795a3e95b804f018e42d2b44c24301ae0552b43c04d02795a0e25383d308515a062fb93f70f3a215c3165675a53e1054b31c00f00262252b2fc2571a59596621a84b4acaf01940338316835b19240d6522ba4560ee2a82c5770b2a159aa0dc2cf04854286097941a850b42843418284a143428436d4ae7826215d4a9848f9960e2b9c58888f911fa293c31086270c562c345858af30d5e523c32383df07ea54145828b132b5615d482789c8aca3122c25b564f80ba0892573cb07149e593cb288ae72bb62b52573d64f2ca2151ca7f93cd15ce2c4ab28caf30c4618a458691fd16152b9eb278b05099e1a7c3658b0d0c3a08b4585864728a217ac1ef8205025e2b9a868d0d12aed2b9e17b830b0f7e1f1c3e5881f21d213f4573856f2929593e2a191030d962c34527862315e6151490586e3161a1a8434f861d21d62c2ab24c5c12c66523c89c964780ba579c11c821cac831adc327870a87b71a942b3856b07b658f2b1dd0910a19587642888a0ac371c0c2d651b386da46cab0cc649279556ae29795ab25a92e2e0398a5b1715585e0369611022a00d27c5c5fb0bee4172436c6c11f1621b23aac0630ea9479607e806b03ae4792b0ac097058e0372ad4c493078e104a91cc4572471041e08381b902f1536e08a94daa45307249144e8782ca057c74352df86e656a2953c64b27793cde99d81b49b1f01b46c78f371d8e057c7484f3782b6059479b4fbb8d461a840c392df06d64a9a7aecf5d1f763792b09c37315c1583e0c3960d86d60d7ab01c061126558061b98898abff59bc95455f182624e3aaf1c4cf0a454b6e96d9486aba704bc74755cf886641ea878c58121e1572e2ba84fe967f550c59f90e8ab87056c0ac8d90a6734ce403d55bf9d0a01b40358e9304a2349239ac7350db156ce32482ed0cf156ae43d881921cd56a6038806f00da1b4c9b386a70679142e28585eeab3b191c1fa93bc83ff0b2c0ff93fea8471834633518b83ce462ca1154df8562537a31bc6410c6d52de3209686a78b19049e250b983ae42e2a49c0e529250866325821891370af444d475981221d6294ac1bd2529427636594b684ff17ec84e826684fb5674378827d04fe574aacec8530fce1f7487d95cb07590bae17582e501b9526e2bb949aab23016c8728138aae3171c864555d8d921c6c16894eaaa73013404055298b5615f42bf813aaa2f0dc44a2466b8d9e19ac38e55158c8e5416b5587d0a9cf016c1fe54e18b3616b2a6ec71d059648941b0811b031d5366095939ca577199495d54cf8cca0372a65c59924e552861c9839101b9526e2ca85aca35746ac33b5465a6420e1414583b8a8c3015c02d81aaa8bf025404c856a9fe7375c6fa8ff31c2150b635086a3023d50a692e886aa5c30dac04a80970196033492a961c990b170c1f985e88a5b3214607852d18d52ea69708ba882ef03940bb506ba0d617c2a05cb9f0c9e2e82a03c16502b2353a9efc6a70d3e0cda9e7c5370a7e24d29dbc60b0d554eae1b79290a6db134427e53678da6185210cc5c5043217aa9a9c1b50362043c9a352c98c8e4b229a8c5c52341327e01a81832c212b7e64f8adea64b1a6c9fa53118c422e7a16dc2db0a5e14e45cd52e18ae22e92962d4291b0650b469952c38c8e413a818c3f309ba144a7f1c095012e0d8a733d0311cce3f8a946cbb30cf9444e04c9112a50b013c04152658182033417952518c56187c565512f81b644ba8fec647291e593ca3b51f580a2020a8a9c0d722a547ce5d9925ea343191c2f5512f81920bca88ec36f1289446e02194dc83eb1a9c0fa96629f3300bc7cc511780ba17a2889c3cd00693cd679a8ec51a7e057c747510d85da0a9a79acd8d1aba059479a4d8d82b2056c6c650ff868e513a862c67909863fea835c3fd0b8617aa830c339250a0cd282ac6470d5e413e1b58944a077) (ReplayFast.packedGroup 6 0x26404b8dc31bbe197c31a8de89b83025c04a8d6b1a9a372c6cac7b723b64f9a6b8c0931ae24d8468d4d7181ca038c6c04d198cbe033401591590c25235e68c8d9504f23702460c8d71182258a68ec0cf0196167a472c0cd0196025c04a831f227d230604a8d710126347406680c10032025c01588e5224a088c6ce8dc5053a3dc41528d8706e20654460820f114d37160498d1d012e371413b9265119e09546e848e58be60334015823d1b660064b4f80971b8a092c472916b1c1d239604b8dc501263dcc68e48d7ad5e239430e861b2d72235a472c0cd003200acb5488e4ad7300b400c84c508e65ade793846ead6b38142fb8db2ad5f239c066801900565aa611f8db304965a7e1118d9cad37025c6e280991bf6381431a89a52a4e267aa3ed47d06155a16313820f2a3a45fab27c5812c770dbc97f55c58c825a12a83d3c526aa21243439506aa9f1bd47adc6271eb550be1b8942eaa7f00d40c69610a8cf03dc8a7412585f6049418441ed83ce07b418351458d764514abb54578d220c1aa17c2eb07713e363228f8ca83f16ccabf45638c82158a8b4c6af0d6245a29f4c12f14454e9e264867ea70b198c33c535d8da60cf296dc6c52b89491632395931d4619e2906d0271ebe0c44828484b85ee1b1411695eb0bfe212c3df520781560a9a84ec6b106e249fa80bc20d28f13f8616693e89f470f642ae84869f1b084c1424f89865608f27b5c2cd063e4fa27adc20f05093d46887909d176d3d1e7a3941f1b4d3d1e7a3824d04923faa7a3cfe104a6405a793c4030a820ffa78bc2f906113aae019802b004a00741b5826c9d533e8c7a3815f1b4d0b7635a864505b93a8e5db924f221d3a862bb857f031d3a762c0963a9d23016c286478980b2483409b818d06bd1e1e74887870f113a6608781130acd3a460cd87889c7f066c0c98e3e9d0f41342fc90189cb3038403d4e558942109a723ce471ff240f412390269c8f391c12a824b2021391e7f2824f1fb53916a50871e9c8715d44294dd38a86440a6b3cd67032e064c72c4d679c8e066c7c647fb8ff638aa3c7c78f1c3d316e7118e1f1c32386c7158e2d00ce451c0dc80ef092645349b54a07803e02024fece311d52065476248359d42065475e47fb9d7e0654751478f9d320654759478d9c52387c715849b03ce0f04217827e8f1339540c98e428f0f065c7c44695841e082c56e45e3808209e43c794928b1f4e9c06e458ba85e05ac0af8f5a88ab11540b5815f1ea111566a781611ba50c9e121823f064e44d2083c1071aed081e2be93ca820f081c2be81070a1216c42d5805b0d621c0492e83b903ae0e1ca338647254a00b41ff4207820e14242be917883b30dbc0d84107ad3615f422a8167020e16c42d58ca71e69041e22a969b02b2162c08385a5297e1e340718d5b1aae123434a8ca4820f14042a0845501c65a6c0ec803f074a05642c5808b0afa1ac42d68421040e357c6ab92c5037e01a424c81e30f0e1e143b887470ffa02840838d450b1e35341ac8d53055e3914743458f856a09d46a983b11d0d041e6af8175020e4d747b542078a8215f42d684210a02115407181d9074a4fe49ae82070372078c3c38771240d081e071969b27f211542c5803f03b2022c1d2857d0d6235e46b88d73037e01a41e381e30f121e1c3a380a104e2048c39481e5040e359cb2785e72795162e0b28455ad3607642be84550b6215042a1858b0b1e16b42d894bf0bc61e369fc8cc9280d163e2be969b03b211542d885410a86162c2d68d3d297e515a2c5c5ad0b6252fc295858301364eac07183a513f628142c58d3d1a7212343c68d250376163a3c6d4bf1a72123407193f91a4e06e42c7c1e324ce1e322c5c0e30072057c3fd86b9037a2264503949b13fa135496d4455ad36026c9d581d908aa162c2c78835037206fc74893f91d5520d6071969b03b2026c9d584550b1600e41d287fba48a078a2c7c15f0b4a329c0b58e8e8b17162c2d28ca72709162e2be85ab1a821504280842113f634e428f8d2527f2349c9fa935d1e2e27f222ac4b301c65a6c04d93ab03b20e941ef8c5b27f23c9c29585430b4a3a7474881e32a7e1e243c28d251a821fcc41a84990a3e163c517858b0d6a152c36e847f110234ec3fd87b70c3e1152a9fce9d087e4fe49a5c15f1d253a769fc842b084234e4745c15f1d15316e215842101c65a6c0ec83a518b606e40f187870e8e3a749a58d389d3b0e9407181d92d36316c0dc81e30f0e1dc4a9f8e9ca70b34fc8b0c1611a493a76aa7810b02f2152c23f8e9d0b4a45849c2554fad3e3492a9fc3a501c60764b4d8c5b0372078c3c38771194e4fd423f817b1d3b3a7421f8d411e2f154469d4e9d9e42154478b4ca78afa16940ea850f09be054262dc42b0842553a0ecce9d03b2316c2158ca7084206540cd96a92a7d3a460df81bb1d215aa60cd93f9085610840af8e8b2d3f10fc7494e9d83b2316c653969b1d3a06540cd8d2700c2025426184cb0fb53c9e2be8f26994f3a74b4d819518b610ac0ec857d0d6214242d581d72d3e0d9c9e58387077a519c65380952549329e8d28ca6ad3f0ebc92e4e9d9d3a0d9c1db554f9a4e54fe751843f1d593c9e2d5928f0a1d3a76358857d03b23914a094e7f87fe00c409b4e4587664972660d17928cd316e62d850900b60644b4d954f00b6)) (q (ReplayFast.packedGroup 6 0x8947fd8678900317e470247e186e249d223cc097012a11e212dc0e5019a030404b809504b60bcc23cc2fd219d0ebe0cb8e5084b7039404a8cc882f7027400c802b2c66087404e9633040a03942e0936702f60b4c23c8229012e02547c383af11de24ac12d87a30fc20ea41b99522875f58cc14a90d30ce6523c2e093670da617cc04c8093011200a400c8097012a1b9418f831b266257bc93a813d270634d46868d2f1a7234ec6938d3d03860ad424983c71a4505eeb1988c926e9039604e80e5019e033406580210182163c46b880081cb039404e817b019a030400c80970056025417986471ee60ebc1b1821d0d4e17aa0bdc0e508f2025c04a817b1b8a0e2c86783b111821a8c37289a082f702743258479019e033436295b50d9205ec33688c12d351b160498097123e268447786c5045a0bdc6e2836906e60a94189820521a1039623c80e48ff739243fd40e5813a20dc46480e50716230a464c093012e192c40248c3803200ac10e88c92d2a2432072c907106e027406780cd0196024c04a83a31ff623041b3969b01ca239c93a824f1186346c6b681951b01241e41b809d019a00ac11e88d7819a032c04b8095280a200c367913e9193024c04b88d7119234541398d1a919309d413b8d96906f20dc04e89a50dda247c04b809506ca0d846e286a90d4e1c04381836b121a517c2f588c90c8626441028573199920de04e883729d64f3432389058b4a19fa41bc09d019e033441b866d11cb191c33c48c1819a033c336802b048a2304b5a4837819a191c41b48c18bf2039241bc5c10d96185495b9476900b0da415148038d465272400c613012e02541b294a32b151ede70e85d51c511c4e2bb856a813b027423cc0c1003242d2112c097012a0e64a91409d88f2027446080cd0032025c015809505fa433c11287130bf21edc4829389047e364a3dbc8c10bf200640158225013a1874066802b047e233c1098d928e2700640158097012a0bf48678225264203340608995120e084c11f88e705e61976a0c8d9288f3027446080cb00520064015847901ca17e448e815711ce088c3db814904963522072c0cd019e19b4066802b048a02646da809701c911e6066802b048a026404b84790cba36d4072c0e51b7e17d44cf465d8e0e032c04c8029012e17e44ca891d0f6e055c38981491a9a35646b182b309260f1c31a865d29a24cba3dbc5f912f911e623c85f9132a25f42fc891d019602640498029012e055c38981491a1e35346ac8493078e10543fb87f3229a2034707824f1a9e19cc6ad80e7096d11e6066802b048a032c0148479123a25f40ab81491a951c4e31488e688f300a406580cd0056091423c81571a9511e6066802b048a02646da84930126345c04a8d69012e36a43838069021611e46dd87191b5e1c4c28d8db90b4a36dc6bf80e7032a455a389c0971b5202546b48daf056a070404c8db50926024c68b806901121c4c21595a90fe6459c0718d7e8e2724d430d897888f302546b481c1013236d41e38493005a006428f85510b2220dc3f98413085610c41ff8db082f703340158245019600a40bd86c91342055c4c285f90bea352c6df851f0e2636ea0bdc6a3019a032c04b8095227e0d92072cda90c6a36fa04ec0cd0196025c04a8d19013a039435186d3227d03963db847901ca02741b98d190be6230406680cb0182006404b802b012a05ec353913f0ba2258c89286e50446495447290cf05e635c4400851f130225e449488bb12ee19040ee857322c5200604c8089012a381c6bc8da51b76375424981c11f9505ee04e80cd005618547c48615013a34640bd47b7813a346404c80950aee15ac35086a50d5218540bdc8e52d721b944cd88ef0c522502072c5f311820264016801901ca05ec6ac84790a964ddc3db8d552d7210023dbc3c7092610c48ea841488f3346468e417b813a346406780cb013200a404a81570b3e0cbc2bb903b26cd039607280cb00520542072c5f311820264049802d003202546a28d0f1abe35642a88499038a0f1c23c880110061fcc3ba841b082a4fb428b842b086234946ae8d550a12100204ecd19118201a404c80930112025c04a915922d64bd46a987b71e4a03946a28d0f1a9a357c6ac855109320f1c23c82b50aa2201440188070f521dd43ad93e702f6027400894cc9a4701a407391649a231fcc20a47b79a3a101604c8097012a15dc2b586a906c903968b592f51aa617cc0498029012e02540728d231af2372c15a84050fe21e9c3b89335268636940c88197236a3502202c0991c0e0f1c249802d00321054215843107fe37da072c6cb0be602640168019012e126428f80e51b8e0ad4202841b08320f042158df11ba61002202c095013235cc04b8dc70126347c3f887a70ee24cd49a18d9f0322222490440e58be6024c04a87b70fe21dc420280e51a22042c9f34405812e02546b5810b1b8103962f987b70fe612640e380690112025415a91db22ce03940738d6d1aea4ea42024d538be6026404a8deb1ade4d846a991db1bd94d86365802d0032546c6e99103080216947e6892ea3b7042c6ca5159a2b245ae04a80972a4545668ac8f730685456668c89a9012e0254a91891f22b23dcc495515986f237627b9c097012a370a68ccd190fa1371604b809506d20d826e1c36706c1346668c93af134a) (q (ReplayFast.packedGroup 6 0x10dc079848d107a1c9420a4c5b8e4a106241ec0f3086e123441e880d097520f61e08e290026002415880f317260b7c13885f5086e1cfc3cb883d00f608c43168d0d1c3e173402891f91c3a09cc5dcd0ef1c412e4e21b80f3091a499c3de4b8b89364f6471b4acd836e055252dce35143f092c8f68e1c93fb17ec1e0849b083527d61b880ab036926a6b0f93232bd51d5e06e92bb0eae49ca4d2c64516251e1e3c393a0933f3ee46c181631e5d266e0b1816902d63a02494c369125126565dc813113e925e6095812f13950b6607682d92ca11cf601981fd2342100a146c6ad05da0d2c1468ce0896f123425b428d8e7a0bb44c0828d0d625a1c176899512f233640ac8cca92f325e439e828d05da266c4c0497985de25e437d91790109266e37d91a9251216b24cac6ad069525e639e82ed130125c6246965892af007c211473d8d5a0bb41a5873c910f00748a7473d8e7a0a3435882ed2cce25e4670473d910e25c401d86ad0d620bb4138834b132a038467a82571cb21cf43a380a1032204ec4ab8952932b1ab41a58cba827f014c09f4991aca218d423dc80b0ffe11ea4bec6ad2a8925c61768971051a0bb435695450d6205949a3895292e31ab44b8497982ca254a44dc2bb04a21cea146c89b021e1bec34e86fd0d6204ec0d8828d219d24be0af8ce09137226c17686ad125d255e17686ad0696059467049538d5a0d2c665489b80360bbc176889a929312bc214493598fe189c55948e78a5e2fb244dd0b51301221e177842b12922644443889b1a1233f4683843f010e32c244dc991110e226c6818cf9087610fc67f9289195d226e2158934910f221c4c8894908561abc35883fb19f9221e4ca8957132210ac35786ad0ce6221c146829712a633b46748caf1a0a42f412b8cfb0c6a2b0c3128acc910f255c4c8842b110e10846574887894226442158421217a432465e8cfb1136221c4be489b932a0b9c01084a105de0bb49378978910f0a2c4ca845305ce19cc4c8842b110e108468248878d2e1c74070808b00c6008444381b70d5e1ac424b899b0eb61f641fd8cff19d233dc2d282571a02226c38488e693370af42108cf6932b264421586af0d620fec68149918d5a0bb41a58991089633d24c8c2ed12ae2606356834b195925f6019801f220125e63568979069633624bcc6ad02be25c61a58ce092af10ac45b4949885625242218445116e32d24a9c05722d1252621586af0d620fec2158d0308a222dc65749358d5e1ac41fd492f869633840b28cca925724ac7fc90270492379a495c92b04a2092c6cc492b9fb6095c6d64929a19e073c1ae491d825e287a48aca5b172524367d294171b21241e0fa821e91cf2b1c30d8a8e8cbb19747cd82511af9197612b824b1afd096e7a388e704b6197247ac0fd2a7123a65258a7a91cf3d1c12a8257049636aa46cc439085a37e246bc8b70cfd230607d80869177110c84048b781f60212458c01d00661002453c575182d20de2e0865f27921b3c41b860e8fc3133c29784f88c6739344fe4021812600a400c80950c6615bc01087e110ae06ac464813c90af254c45847e1812602549bb8857035622c42ba8948804324bc31980210052006431587e1117604da3f0c093012a06ac4538093012a06ac36b895326ee4e0c9e7854913f918ce00c80c10c66025401487e1032204dc45b8093025627f42a080810042032c0a892c52a02008436b88c11f0e0d2a45bc0210a5615f48bc93ce8fc300843f088b711770dac93a48b78a6e22ea3f0c093012a1f840d588b08fc300840148019024204dc3f088b6919315048bc48b79182540243ac53d2a6118ce46488d700420064014813d012602540d5938310ea18cc29e88b690eb14f44b8463391b2390432380cf019a024c04a86ed0c6a18cc43a8eaf222a1f9c40f869305ee43ec18682052c6617c433683df09fa089448a48d98132024c04a8e5d1d49235e0498095003200a409e81ab27062524a98802091a30fd498a9396919f15f42a092e8919300844ab862711b1230e049809724a523064ae88f890af4ddc0148019027920dea478647247219da318c02d0052139213ec45108963c0a010c021019e00b44b190c92a3610a20ccc6a30d4e183a0bdc0390c62396442b874281cb3ec40af8f52813b10fc9114021813a03940cc817b0d9a008413e86e48d8b4e2c74b458f9c9e3e0c0cb8eb084fb11e404b80950b1e0c7ca91419982f60c3c01080cd0182026404980290032025446886c502820c7c18c8fe306d6089423c88a7026e23d417988cf03ba04ac72086eb18b63a540cc827c9007525c33f46c5a2d605ee0bd80210681163e06680c1003200ac179821d04b505ee06580cd0042025c04a93af07461b9435183648043008406580cf01820334892858f012600a400c8097005602547b9838b06ce44fc35188030dca0ec43369275026e05ec10e825b11d223d447388a70c9e04ac757425b84a2096412b8fd882f7024c00c809700560a74464822281cb0274477825704b2094406680c10032025c015809501ca05eca91847905e608747ec831f1fc905ee04e88ef04a2095c07280cf019a032c01080c1003200ac2c7834317163f6c7b882f304461b1446b8dc481cb02546648f730716247c1b989a905ee1b0488c409d813a03940bd825b0c8e033c04b80952a46) (ReplayFast.packedGroup 6 0xe2ae8e1f0006343471a84171c46287c70d8d711c6211940b08e1688cb105c71180031a1a119471a855d1c3e03140e991ed1c4e387485a82b903ce007c6d882309ae3105c71180031a1a11a445b4465882e388c0018d0d0f3a1fe445b8e35000634342ae8e1f085611a422f84651c6238ac71485f9291a145c28d8d9f1c65105e71a80031a1a386c2ae8e1f036e093c15680ef1b5610ac234845f08ca38c47158e290bf20f04b3a8d7109321e7471987f903aa105c28d8e169b6317cc2fc90a91c5536ae2ae8e1f1c6a093c0018d0d018a01fc04091ef1c521edc00f962d151210c48538e2a9b3f075470b4d93818a0212001ce35000603a470d40039b3e157470f8251036e000c71585f9087e59d4194c2b91b26389a001c55d1c3e09446cf81b7196e36c471680911b56000c6cc8e371b26389c6dd8e172bca00c41948e249b770ae418887bb0be64d6a6c9c1d31b2536d67b28e289b6342f46d5c45d1b31367e06c8d9f1c66126424a8e2b1c5a0f4c2404d9f83aa364e6c98e169ae302f42ae8e1f0bf212641198e3303aa075c70b83111c4d33b692c84868fa75a0c71646858dfe19fa2aec55d01ae35c4712455d9b6a36c471b8d9f018a38d42ae8e2b0bea1a122aecdab1b62385c03280d719da08fc03e86d30c0e388c7128e370562386c077830f1b3e06dc65b831f0636389c35583a7111e1ed43e9929d070238b43848e330aba435a6dbc2e31c4d36d66d88e37000634326d8ce171b3e031406b8db1047e508c2f98e2b1b521a1671a8e17216a021470d804f00a210ac0b08e290f6e38c494483c11c5e12343424db1818a007485a8e1b1ab234326d7c0d9018a1184283c507010136ae06280d72805369626285ae9b3f369470b80c501ae367c68690b5003a23fc11e4d9f9b4a385c06b8e251b3e0c9495b4da59b4a36a66c98d0c9b4b03140a18e3500fa388c12a92191c39367e70e82571c693666718816b1c35365e2be8512800738d470d816b1c4a38c421080d70006387c6c98e171ae30c946b844218936124424b8e2b1c5e38b422e90bc8007094415d81b71c3603a4001842b087e112c2288e2b1c5210847174d9382be386a6c1c51f083136060078e21083617cc9b84d7d861e08f2150c0710042037499f82a9059a0b0c7108e1f1c4607ac15082310f3a1f6491f8d798c6a35d6ab08e2c9ae713048e74d45a16a34320fcc1f91c4200cc0158025056e38dc6a2924b1c66147c715860d129135161558d451c450fb62548e3280fb03ec85a8e171c6a00dc02780510f6e35cc7148e351c5e110c07d8085020a1184715848d078201f43f887e907d935ce70d928901e535c611e802f02a535be22f8a07215135b618891470f3a1fe428d948c8cb338743db9680854300842fc85f71c560a8471b40118be6004471782c71c420b0471182cf1c6e0194154936b1072196c3848e330b4a041670d80f382c238c2008c2c71c42023c1608e23059e38dc03282a901b6035c07984910eb61d4c3ec87710cb2196c31a87070e1238b4719859f0a96158470c810502f900360e380650622002c8b3915d0f2e004411a400b80160034a134d6b85520b041618e1f1c4e07ac1888d69846a1d849f24d5f837606f470b832f1c4d356e13982de9ab3057c70b4d53865e055c6a6c1171d69351670d80fb02be343269dce2d2d0638aa69ac3b1238134be16984b31a360402691c48f21593476389859e9a3703f407d84610cfe1bfc8bc4d19804238d268bc06b01f6037268ad4db06d64a42687c1bd055e1ff2684c08f056a459a683c2ad0566388c8eb8e209a0b0f4c8534d0187a24cda03ec415265e17cc2fc8e371c3e01f46334cfd81e610b4406965099f710b471480510856020a67cc41519ef17e471a4ced83e238740fe807c999b388470e8e23053a09cc67641fd83fa07e47108205019203ec711829d04e6333422d8e350bda1edc676c25514ad333601990c8996312646588e3281db03b403d46858d0a10522adc2cb0956120424180330ab656f41374bb984e6480a47fc3251c491a16342862c90cb534c040479389523e8a171c31f1c4909fe04788fe800f03f4003842b23dd001e6578e350576126c2fd8ce9199a219432d87b901fa01ac169967505c606dc1be8e271772001c719827f09460f1c99f87931c5933a61278e34999b17ec24d87f30f2e105400982668f27388c71082b303d617ec11887970f7238d43c98cbd9c4e223c70d479389361e4c7198e1b197703bc0df889a8f27127c3c98e1b037238642b084829963124c2468e2d1c5e02648f247938bf2093c047849b0f2632be0778e1a98ff0d647108e0f0f3a1f6432c863527ba38b25dcc49d11362e4e0df8e1a800f17dc1278021055a019c0f2800d000e07ac71082c904de09c41ac82df1c321ee439f807b1a1a2e4c719849d038a1e4a5c9c2c923ca38bc248909f129706e470d489b8bee093c3c9808f011a38841ac8e188f270ab40338895214607940f582712b5a3882001c5f71136000c0068792907b42f471647259c6a0b862468069086e2e4c39294df049e09547128e1f1c3a456c70d8e27037a0b84997800f12950b865c9872529be095470e8e251c36093c70f915b1c4e06f407982b105c209c424680690fe6459c0478bb88e4b1c9412782551c4a387c70e915b1c360e9c71347258bea)))) (q (q (ReplayFast.packedGroup 6 0x23405b8103006202fc3ba8cec8eb3071471b8d990052008c001832101ba037c3fa8e270172387c08a8e19016e17ec24d87ea8adb071471b8d990052008c001832101ba037c3fa8e270172387c08a8e19016e125c2b68e2b0bf61faa2b6c56d0e0e071471b80290046000c19080dd01be02e470f8067022a386405b8031085217cc4a587588adb071471b849708ee00a401180030642037406f80b91c3e045470c8119016e040c2b68d1d1c6507160e283210fea389c08c8117006232dc7fd85f3250638ac6da84811c5936d66cc80290046000c19080dd01be1fd471380b91c3e045470c80b709261fae4a5808d0f760c3c8dd456d80ce02343f541c58052008c001832101ba037c3fa8e270172387c03381151c32023405b810300621c6471981c5090238b424a856c9b3300a419080b91c3e2b366cf8e348fd707142b6c0bf0eea4f9a190c32101921fd471380b91c3e045408c87d31a7638bc251849f0ada1fac70c87d31c5e127c71684a31c6615442508e370c26387c3e98e2f094238ac2fd8ab88fd71fac68692631c490c863fa8e271b3238941908acc9b33366425481b29b33045470c808d016e122405c8e1f00ce02fc3ba8d991c6e459c3f980c90206006c71693e71c6612b42518e2b1c5e17ec1e391bd082a343421580809b33040c25884ab1b3238ca6d8c1c3016e040c018827f1b5f05f4249854b1b57121c7164d9f8006093c1288e231a2e34326ccd3e71c5935c64a48e2a9a77008c014800301be1f4c06e84a51c5d341e2fb8e3491ff126c24b8d3a8feb04541b98117005e0d949fd826e817323fc05c43318006055215ece2f03ff03f46d440bd805e08fa05cc02f047902de05b82a9005e08f405b80b91c6e0af46db40b9816e0aa4081802f0172129425784b1095638bc7158e331c5a02f4122830f19f207fc70b851f24521fd4ad441ff805e02dc15480bd048a32dc08a811906620cbc71381ff1ae133e621c8cfb1a1902f605c84af1c5612ac71683c7096238cc2528e2f016e02f408180310036008c0148cb70be638d421b84150fe21dc4b0593e70576047470c40b980520aa401180b70062006c0178cb72c1602e41a6c23f057718149db40b9806200a4011801b2c1602dc1548103005e000c08c84e3023a385c2438e191c5a02e42f9860d1c560acc6ca92211c650ace9fd90ef06c902e6122866d07324ffca9140b78552008c014802f0006387c15682b31c46388405b91d304dd02de70f82bb1c6e12ac71684af1c560f1c2588e330046341c71782b31c420ab471182b91c4e02f405c80b7020600c400d80292c160d641a68e1927ce1dcc3f990e11c3a079c394803b1a1a33ec67c4d07857638dc00184a51a0d1fa60a88e1688f7124471687e90c6a0f0c23d4d23837e348a6c9cd171b51196e1d187070cb535d60dd8e1a9ad30aec28f85fb1ad135c615a8e209ab338ac6ac85f51c69356671583c1091a10ac68cc4150fe620344484c5b9c5238ac1e0848d00d2026421587d3000612a462d8e371c36346403580fb1a2e473c3a882c31c3e388471385fb037a34446844d19896611ba62dc4a90966000c162883d9a2e11ba3f4c7d30e77594471644bd902612f22aec4af00060b1468c8d168a330ab407781e704621e548a687e90a3238cc24793e3012220f228cc4af297e432471483bf1efa38d2283c2d100d6000c07d83b11a32533c1d14465858a45c220bc0fd01090ca600182a90562345c71141b7a29a4e32079c8b71c45000e0018d0d01e610ac20b8e2b01b20314283400381e6000c71784171c56036422784451b6a38c2079c0031c5e03cc20b8e2b091635d2079c0031c5e1f4c2328e1b065234340798e2703a6385c28c80031c5e1f4c20b8e2b0aba387c0db80c502c238c423091ef116e38747e58e2281e7000c71787d308ca0ca468685191c36157470f8067036e0ae40798e1703aa348c71940f3882e38ac6d780f28a33000c71787d3082e38ac2ae8e1f01b2024404680b71c5a38641e981cd039e074470b8e271c66003428c90c908c238c2194ce1b0652023470c81cd1ab10ca60018e2f0fa611942ae8e1f036e38d412883290e751fae1288e348fa703c470d44658be6105c71587d31a1a316c22d8e351c52119420b8e2b2d06000c717855d1c3e019c0db80d71c5a0f0c25a880d10121fac3fe8f7d05660ab470e8e211c4607cc145826e98b7105c71580d9084d1f4e2f984171c56000c717855d1c3e019c0db8c5b0fa64c3471680912159316e2ae83291c3d1f4e2f98d99082e38ac2ae8e1f036e116471a8e2904a200f43aa846581221f4a20bc0031c5e157470f8067036e105c70b81d3039a07547138e191c66386c15c808d01e2119468684391a4511966c980031c5e105c70b81cd1c3202340db855d1c3e019c70d80f103a6389c15c81d51c6610ac6914417800638bc246855d1c3e019c0db84171c62386c07884650a3e38cc0eb81d11c4e386415c808d22ce1fcc0af8d0d1b26287e21584671c6a485c7144465800638bc70d80f1091a157470f8067036e03140af8d0d08ca389c0e78e19011a287c62d91670fe61064215808498b7287c0018e2f1c361234078855d1c3e0ab47118d710856316a6b8ce1b02be22dc6864a1f8aba33dc70f4465800638bc70d848d01e2157470f82b919ee003220bc1611c35) (q (ReplayFast.packedGroup 6 0xc842c18003061e38941d883a3176e0d22190c6591c5602e470b8103057e0b0c7108e27062218b491442bd838a0af470d41c5817a38640188091038a38b215ec1ef1c460b1469d80b91c2e072432c8e2b0a3e02dc081915d02be5a7418783111a1a141c71341ef8172385c0e486591c56019405b801b195e07bc6868e1b057a1d6c0b087f905c738c450f8082857b023c71080bd1c32196471580b91c2e040c1ac8e27062248a43ea837e83df32bc05c8e1703921964715851f016e093467b811e838b12ac0c68486823f4a7cb31841a817b196471580b91c2e019405b808d038202f470f83211c460af465785f3023e38cc28f84990eb61fe46c1841b0856004c1e088951c5209348fa8d0c823f0c8415e80bd017205d4a1686591c56047c2498e2d1716185208fc11f1c6e07bc713871900520c8471181c50046000c65782e301ba02e470b81c1011a019405b81030ea61dc40be854b23ed07be1908e23017a387c05c8e17062207ba190c11f1c6e02e470b802900060b1469d8d9305c7047c71b80b91c2e070404686591c56019405b8489095612c4252875b1c5a38cc71787f906410af608f8e370172385c0e0808d0cb238ac03280b71c4632bc171875b0ff20af425584b1094a38b47198e2f06430f1c28f8cf908250af632c8e2b0172385c001811f1c6e388c0e282bd017a387c1888e27064238cc28f80290046037465781c1016e023403282e30eb620ec0188bb30e0e16442a585511b550c86014802327de0372171c0b91c2e02f470f82bd0622389c71181c5023e38dc32c8e2b004600a40018489093203749f78e32857b388c0e286591c5602e470b81ef1c4e0af46588da8857b388c0f78e27195e047c71b80b91c2e070404686591c5602dc08180230052457428f8e3327de492a0f7c1c5195e1fac32c8e2b0172385c011802900060af20e2ccaf023e38dc05e8e1f0172385c0e086591c5602dc081803101b60b441658e271c420c440e28daf0fd5047e05e8e1f0172385c0e0808d0cb238ac05b85fb0936047c1718e23195e0c840f78d0d06221e6c71342e3823e196471580bd1c3e17ec05c8e17057e0b0c7108e2703d635ac1888d690a3607bc7198e3104cf1f4c2d28e2e823f196471580bd1c3e17ec05c8e170206008c0148003023e037c3e980dd1c5e128c24f8e331b2a38b208fc6591c56126c05e8e1f0bf602e470b81c1011a019405b917b0eb645343fc81ef023e388c67482670026052420d411f8172385c05e8e1f03de38941888e270cb238ac24d81c1016e0234032917b1072047c2fd8003130507be32c8e2b093602e470b81c1016e0234032875b0ff245ec8a680bd1c3e17ec3dd823519d2004c0f38e23082a38742158079215e343208fc6591c56126c05e8e1f0bf602e40ba8e170382023403280b70206008c014800319720c3c180811f099a08bc8bd875b22ba1eec8a687f90a3e148467482351c66388c00981e703de479c20a879f1c5e01e421b8260845f196471580b91c2e040c01180290006037c3e980dd1c5e128c24f8e33253638b205ec02f05c602f4657897b1c4502f61718331005e02f416682c11c4e388c11787ea817b0b8c05e43318cb238ac05c8e17004600a400184890936123471b8e2f059e07fe0ff80dc85c700bc19882cd05c608f23fac71923ed1fae05c8e17011a019494a8e1a8663389c0ba86591c5602e470b80230052000c3f582cf06620af6244848d057a0372198c0b90cb205d43f582cf1a76181470b81c1011a38ac03280b7020600c400d8023005200bc0018cb722f602fc3eb90c7066248a471984b107061c1c2cf84e31f5e08f23f5d42d0332183c352811e8f370b0c1648e231c4232bc126827e8ec3032486447598172385c01180290006493c07f8e27239e0c4470f46598172385c03280b70062196424484ad094e12847198e2d1c5e072404887d30eb6204c3ac8425085659423acc659095a38cc05c8e17091207242508e2f0fa602dc2538e2d012201943ad88130192006c20f80811a1a46e471a46598062432405c8e171b521184082462d8ec24e3224bc2c1066300bc6be42a1a2ba08be1878240838b1ddc3eb87a90ee61e5c0f58311299a08bc16b9210817300c40e28e37092e35c405c81c51c6e0b3c70f82a10596388400d80c7058a388c2b69147061e0cc22b6c24d1a890a8605c81c51c6e0b3c70f8067022a38641628e23195e0a8406d808d016e040c01887950f2e1dc46d79166892f02e40e28e37059e387c1658e2103d60b147118caf05a2389c06d81151c32046408b80b7196e17cc9418e2b1c6a093c6d8879b0461071605c81c51c46045416182bf022e0d920e2c1c51c3e38941928330838b33a415080b9022a386404680b7038a38cc24e8d071c36019c657917b0e5e09fc71082c9111e389a190ccaf0bf63f2c70e8725000e38ba0e2ccaf016e00c400d802f038a124424d849711fe38bc7158e2d0be648cc91c8d05085638a46868e35252e19643a0872f10aa0b7c8e1862c838b019c65782a10172045470c808d016e45ec397914d197a036c06382c91c4207ac13381c51c550a8608a894b1c31071600182a11c6902e670d87591c56071471b80290046000c19080dd006202e42488e2f099248ca05cc1151c3206e42b68e2d0052008c001832101ba037c05c8e1f00ce) (ReplayFast.packedGroup 6 0x2d4717807f1c5210c41e084150fe601a432680211c3601ac00580030c26040c02781f1006a171c3078ca90da6385c8a09691228606ec7118e211c4e32bc68441038c9a02ec30980f3016a38bc03f80fd00d6000cae8810309825852081ce35016a38bc03f87b701e603f401080031ae63332079c0b5082e38ba05ac0bb1c5638d41708e23116e02d471880bb1c5638d41708e23086e1f4c70d84671c5201f46ac87f31c66203462d873a816b03cc4ac80bb1c5638d421b87d3093601a40108971101a204c3f9841508320f1c28b851b1c5a38cc70b80b509520ca43ad40f3817638ac71a82e11c4603ec21b87d30936193401080030c26473c07981031c52119c7188971101a1fcc20a8419078e145c1f68e2c820702ec715864d0c2603cc71a802100060b8471180fb239e10dc3e98e1b00fa35643f98e33101a12a439d40f39c6a0b8407940bb8c9a02ec25684a1298902ee71a802100d6002c05d81031c46093c12a8e1f1c3a013c0f8803507960f5cb4c4103817638d4010800301f6473c52d8e1e817738d401080030176387c0818e2301f6473a081d58501fa117c04240bb9c6a00841948e1b017638cc0df811d1c4e040c7118caf0236223a08ec49d1c6a008470d80031976388c1618d16817738d401083291c36047405d81bd0372389c63f8e18823b38d401083291c36040c7118caf0236223c05e8e271c2e226c21081048237019c71a802100d6002c3dc87b50f2e4a7411893f71c5a079470e83d3009e00d2081ce3500420ca4035800301f61d447108e0f0f2a1e9c0f58d7904d102f670d800b111e389c8a58e2481730ab424684370bf25ac440687f30f2e490a05bc4ab058a345a05ace1b037e06e47198d151c3101f6246842d2429004e2468cfb2d6100467158e1f055a1f4c24487251c6e12c47198cf9172633dcb3a400d81fe1192005c0310cb238ac05e8e190016122424c8493023a38ca005ce1b001a004c71b81c5001638cc0e480111c3e196471580b91c2e019405b801b0376057c8b38d0d02c21fcc17140138172385c00d80131c46386c0af90dd1a19004e32c8e2b0022387c2fd800b1c6600340e480130172385c05b8ce91aea047a006c0130022387c32c8e2b0172385c05b807d016a046c71b85fb001a389c16182c91c46388467487251c1e38bc3ce87f926ca27f4716847f1c5102d606d80130022387c0058e330cb238ac05c8e17020602d43e98caf1c5e388c3ac82c5057e052c71b8e210ec617ec0db411b8026004470f80b91c2e02dc08182d10596389c71081c70622477203ec0130022387c0058e33017a386405c8e17016e040c2b08e2d012201f408d8e3705a2389c0e391c4823701f405e8e19001638cc2b08e2d0a96004c0088e1f0cb238ac05c8e17016e17ec006847d1c4e18d41648e2080fb036c009800b1c6602e470b8103016a1f4c6578e2f1c461d6416282bf029638dc710875d0ffe046a009c00b1c66196471580b91c2e146c71882670172385c6ba80111c3e1964715807d1c4e004c16182c905a2388c7108e37011e07ac2fd8ce92801004e11780b91c2e004470f80131c4a0c3c03e8e270cb238ac0058e3300ca02dc001875b0fb233dc0f78ce91c4634d41d8865b1c6d07be0088e1f017a386405b827f0489004e32c8e2b0022387c00580131c6501f632c8e2b0172385c0088e1f001638cc188801380fa004c71b81c5096233dc05b80111c3e00a456687ba802701f40088e1f001638cc05e8e190cb238ac05c8e1700ca02dc01185fb045e459c3dd87f30f2e33a411a8e230026079c8ff84151c3a38bc21c91ed1a1901f60058e33017a386401880db00fa024408ec1ff1c5901f603e8e23018e004470f80b91c2e019405b801b22ce1e5c08e8e37059638842b69146823b196471580b70bf633a4119407d8022387c32c8e2b0172385c03280b7058a0afc71b8e210bf6023c113938c802301f408e82c11c4632bc05c8e17059a389c0e38010823b002c719807d058e38841678e37011e02dc1608e23195e02e470b8065059a389c0e3875b100e046c8bd87d701b6040c01780031c360e9c15081c70b3e1c1c0a48380823702f470c86591c56152c2b087ef1c5901f60f780b91c2e046c71b807d1b51046e05e8e19023a046c0178cb7069901f632c8e2b017238d403e82e11c4508be0058e33017a386401880911c5a12a40ffc561090d07be0058e330172385c0118029000638bc25181fe8393008c014800301be1f4c06e84a31c5d002e017800b1c3e07bc1668d7d0016387c0f782cd0172385c0e486591c56147c05e8e19016e040c117915d011e09161ac8e20845f00bc11741ef8016387c0178e2703de09146578e23058208be11785f3047d091671382bd0cb238ac08180b91c2e07bc91487650ff21d7c0058e1f0392147c05e8e190236019405b802f22ba34240078e2108360b1c2f981c5048a38dc19b86d10e12261a15ec6591c56040c05c8e1703de48a43b287f90ebe002c70f81c90a3e019405b82bd22ba34246c042bd817a386408e8cb7195e388c16083270be608ba0f7c00b1c3e125c7118caf061e02e470b81c9005e0904008823c801702e470b800b06220cc4713400b83de388c32c8e2b057a38dc2fd83210172385c0e4851f016e040c117800b22b90cc60f78e230cb238ac15e8e370bf6))) (q (ReplayFast.packedGroup 6 0x11d623a922708e51d76a5694c923251d6e2a1850e8eb315fc1b7931f042d1d4e36895d905fa0e64a9a47518afe16aa0a2c147028a455239dc6af288d1cbe29b8a508e4b1c8433983b88cd315d4899465b8d624c6232cc59b0b3243e438c83ba8c7304c4ae5462d826215d40d040e581ca3762305cfbf1ec2057c6f445918b72193c2ff458b86d20a9a2b6c4c50a91157629f85370a7a2f7a290c149062d0b7e0a482de8a33016c28490e50279145e3668dd28a0f15fc2d8400f866e0ce4166800e89533e9c7a5815f1b59129e2a190b284bf1e8412f449b841e11fa24bc84f25b50fae02183eb0fda028a23fc8150dee21143e4847e8913191410988410f8211fea2b85da88fb0194031817088f7193c31c446586d606d222fd0f90171108610f82230c92469a20dc53712650fb60eb87190afe0fb42588419830e167a20ac15f02c234821f6c36b03610bfe353830105fe4eeca2843d9825604bc4f543d78d9e1664334871a86ff0dfc54b43c7813609d47334381a4f643221bfd45315210d36095891c866315d4a7b43298362014c0d743218fce1a242ec4311a3e23fec1ae42e3821e063a170c05323610b7e095816d2cf64e3a16cd27b08490b1e10786272b350af65478627180509a6107826906190ab63208eba855333249908385022a4dc419e42a18c920bb433f4233ab4a1ae435b897518de25dc119951518d908ce35c82331eb61904638427f83ba4f6a134d3930bb9099e877935c848b52141ae42358c9219fa119c6b9155d08be018801f026d089e097812b1435085e1b783b683ff4fe419b41fd8b16267a0fcc2f729b107be1409205060d07ae352945083cb135441541c9a18257520e2c0ef214506de2da84f4823f0dcc627411d815e06aa08dcbbb2c65041617b90a110f6425a081c07f23da19fa076c36b0d6249fa05ec6a70d3e0cd205dc13b258902e61b783b8807b15448f1400b81e249c2003c1f126de087cb30948e8007002c0018151000d004e01e8012816f5a448a082a4816b10e40764013888a0b62008c24903ce00ec07682170f221d02003ce17000e36a2007d135047d001e001806b1c6a00840038e37016e003c0088e23058a198406e4011801e02dc2f980b51c56001c71b8e35004201ac0058003002238bc252807f01ba38a416782cb05a210c470f8e211c4e4a241278e311ada1fa2008c00f016e17cc05a8e2b000e38dc71a802100d6000c246843700220b3c06e84ab002638b440683c71a21003e05b85f3016a38ac0038e371c6a0084035800b196e031c07d80fd1c4638bc24684370172387c305800f04aa3874712804f256e07c418d8035057634041df83d91c52105471687f319f9003e05b80071c6e02e470f860b0c0a38d407d8e2301fa38bc05a8e2b086e123470d8003196e003c70b96b110221cbc4478d531c4d003e05c8e1f1c6a03ec71180fd1c5e02d47158437091a037c05b85f300d2386c035800b03765ac4406881110121fcc397841500fa1064447800f078e38a471387fd1c5a01440fc9112817302d47158e3501fa38bc07d8e230192031c0108d9f017102de05a8e2b1c6a008405e8e1f016e031c06480fb01fa367c71180b91c5d02de05a8e2b1c6a02f470f85f9000e38dc0108e1b00d6000c0088e23001a0b1405b8e2f01ba38b4246843709620f1c68c8e328023387c05a80071c6e38d4010806b0006093c05d80dd094a004471740bb9c6a093c05a8e2b0bf2001c71b8e1b05960b447108e270176383a079c051216902f60038e371c360b3ca0d937118ce4da46af8e21003a387485a808f016a38ac0348e3501be03ec07e8e231c5e0aac1398255091a428a05ac0bd000e38dc05a84af1a36109a05ece35000e38dc2ae8e23016a03f47178caf004201ac00585f30c1a387c156824f017a1ee43de8797102608c40f281e71c3a013c01a83cb07a638a471684432ca102f60798e21000e38dc2ae8e231c6a183470f824f055a17cc05a80fd1c5e32bc70d80bd05be385c1388d2f0206387428c81048207013c8cf40f3800e38dc2ae8e231c6a183470f824f055a17cc05a8caf1c1e1e5c3dc8bb91c3a013c68d8082816b001c71b855d1c4612bc71a80211c3601ac00180dd05520b3c16582d11c3e3884713824f03d602d42f9823101771e5c3dc888e816b386c0038e3705a2389c0de82cb1c42023c2ae8e231c6a0b3c70f824f00ce0aa465780b51c5e223c3da87fd091638b41e98948800f38d4010806b0016001c2f985f70bea387c71593711c4202d471787d3092203cc70e804f03e24da401a80c7077e0f4c05d8e2d08562642079ce35000e17d471585f71c3e17cc07980c703fa08fa079ce35000e17cc2fa8e2b016a38bc24887d30bee387c9b88e21056e008400180bb0856116c71484bb08f62044253872f239e388c12a8d5a817702049968956816b03f46b740079c6a02ec05a8e2f00fe4a2471881031c3e001c70e824b0f19001e05a8e2f017638ac24d8e3500fe38a421883c1082a1fdc8a680f30206387c07e806b0006001c711811b1c42296c707411b89821d42081c10312b203cc05d8e2b093638d405a8e2f00fe38a421883c1082a1fe407e80690042386c00193711c420adc08d8d5f0eb632bc6b98e2282374dc47108e352956527c711829d1c3a09541398a58820702ec715849b1c6a) (q (ReplayFast.packedGroup 6 0x1bc03591a12c6624ac34f91ab07621c7a01ec0231ada13142be84730b4215fc2bb80d11d42005c01380250442008c09c80d5090e01c403688b312023a0c76a8ed71d2e00f476e499f80de01ac4cf8d711a5a091c6984d718492094c7704d6f898a01c40358027002e5adc4214d6d898a034c038806f00d6009c00b8025043a23c4421892b08de0ecc97f8f269ad3034c1b68017004a4a64a244d59825644b24cfc06f00d63b34695824d1d9d030e06980c3002e4eac6c580ae92cf052417b95c8924704f4a154911a862259c4918910927701bca198ee4924701bc03681491e9e01bc036806b029251046a5490d871e0cf2478c06b00e213142378843004e005c9808f268cbb15e4976441b84923d22069c025002e197420d806f00d6030c06982f3043a096a456cdd30a861a84a35465d8cba22b41468649128a1974324865b11e2106c0118017027222cca08465d91e222b420d806f00da01ac7bc8f6f282219744cf48f19ab2248c0ee88f10e060dc4a7a93a5069523c649181dd115a0a343248d59128a53d493e8842915b192420d8061124601bc0358017004a096c94c91cd121a0774a8b88ac91ab0dac7e7410b8216152c0bc441b80c223546b4841b0a8e23aa20dcd6d00c2106ca048d6e883735b46b888f11ada0184421893f1276106c03780710c2619340308923197a313c96f890e9ae301849058d6f908624ea6b6cd6d279a23c406980d11ada4f3488186cd07460184491807100de01b4421890f12660de40a48f4d1ec617e47b34d6d9ad223aa6b5c2f71e8135a68cb8d5888e701c403584729abf03a4075919a908701c403588429ab33564036806b1ab615040fe4d5b80da01ac0118017027a4b126accd59127e50ac090806100de01b403581fd0952503429589330d724e7417b890f0666557c7e283731276250c2fd8c4e9ab3050437480d301a24ebc1d18923275e01c40378061121e250c1bc8d590dca1b2c743893a9ab301bc036920c992b094c6dc48c98afa232208ac11526560734af64ac986b61aaa546ca8d159232543148c069593188c30e8c00951b2a34562861b1591236646c8e0d2b9e420a0ccc6a70d461aa430a966503312366a2a88d91c0507860f0919b01d605ca6a9d371296935163268b029a771bd4a79425d8c3a097269ac5810a29151634f86a10a8a43aa362c5c503e217aa2c7c58f0d89065e69a8197032a3b0a69ac0030326397a697c6f90ced163e2c7819b032638f20bbc19502ed34862bb857d09c93476060808084e709cc73147618796116c3b048bb886222ea68cd07d210a10b4844430b8c7204c418544b99a3212e2517ca47146e16145174bcd86d20d725e0cbc1179a16145e3494b8d72252a68dc48b096a34668c780a49a2b023c04580911cd1342632491cc89c715f428a44e18d56138c27080348447013c85a80c726d234240f882230c0a5a62111cd152d1e013c85a80c704464da268ac04f216a031c9b48d0903e2181cb4c4d099a12179c0814d118e3a167a686ca09142a282c7c992b4844707c486982229a13013c8fd4d079fae3f442fd8faa9a0b132c33d4d018a1204ea0dccd01037207047964d01a8e23c8a0b1c1631f5133f62ba813128d90916122836499f712ac2404cf9812e530267bc08d22bd33b65eb8c1707ce30d25c9c5b3041e2e4a674c38b199b0d9c1ae4cbda126426caa14cbba3520cf2569c1b311250b7e57b8ad305be271a65cd06f1f16409a65bcc1b0aea2852658ccb10a6214f45c04cb196d614dc5ba4caf83a60edc8a94ca9aade0c22070c0e901c2396a64fc38b01712b363258acd04324eea191c3bd064602e263fc6a30d4e1842637d6a11672190c64c4c5b845e535a5ddc59527912ee63809633052a19fa335c39f0cd52e4e30e85dc97170d2c75c4b83940218844d84a8f81ce2a3a2c5c88f0b152d0e049829c959b2b342f44aef825e04ac5124adf95be189c3158b9c95bf569c53d4acda5a2086c2f84a8f8916225a52dc17300f22af2528c3ab0fba1f7c3e0887d259d18b62ba81312b7618b250fc12b27d127f67648d2904b23ada4f5cec9133f570c79c49918d4e003a4c1cba515ce27a24bdcae7168525de15c82b5201d25d61a5800e92e34f642b2430ba6f20c2a0a7c117029d255e35386a30c220cac38e494b8d761ad45c145918d7a1642154c30105512476078897091b310dc46c449189225ac20c2c02f0309011e2e6804690cf1bac433481190221f420e1c575257105de0e1817691ff09349b144938926518a3adc57d0eb50b6634c82d890cb03ec432489b812647420d6c2ed0359225601c8e588ff300b43fc47f78dae1fda3f7c6490fdd224e2bc92cc911f03e4794439b8736537241cc36b193d061600d818490570db4a3248158c8a52e2408d4092d55201e0ae8d8c8ff3006497047f78d6a2b7a3f7c36d22191fb62ae82028fd70d9cb02459d8b3a2bba3f4c6252aa91f661b396108fab016488f47d3826e04ec02d94b08f9f125497d956511251ef626086470cc2107ca8647bba8ba416a3dcc57d0a8616a216cc69f0d4e0b623dbc2cd04851ed6554862718b91e9e324909c86271f3c189479f86e64e023cec23f26de17142f5479b8cf219dc8a084570c251e5e17887918c8e4e9a3c6c65f295d1d9632482ed084244323b1c6cb2a4e5014a3b82cf256d) (ReplayFast.packedGroup 6 0x2fbe1c583670b361c8494383b897d7192432d4b59871e46ca57cc6b121e11cde39b8bd495cb18845fe49ff93fe1d34572857315f22c045fd4af98e9a1ac42be95bd13fe2b942b98b0117ee2be41198beb04264f52580c59515a52b963a6857d13fe1ac458095bd17b62d645cd8ae50a6e1ae4109812b061a1f2444286d90c4e29ca5acc37516b120a6414855496b301ac0ee885322c621ec1b9909709da1f445f74b018e9a15f44ff86b100d62e746008cf917da077435c90972552466c43d87c102560c34ade827b15f527fe5808b59140a35bc4ff4b598e9a1ac45ea88b319de2f6a1eec5b507b92c065ac89f70e9a1ac45ea88b30d62362c03582f71ae214dc580957d0f7e1f2c9c0837319d21f445f58d69180d35c603595b715ed2d664fb874d0d622f541b588b30a562d6436882252bb22c6c0c08d7096b32d6429b8b509ae3156c48885069adf553c4d84d6d87be0484af94d6989aa507a6afce990fa5356e2b98bd29a9b166c38f4d31a35e16c267ccc010a6e2fb2679c3df2bbe13d2677c53717a12fae5fd853717d533a626d93b2949b084c526445588aa3eb266dc5432ce1259e36389669983166c1dc872385e21c8a641c0610da233249e082a90b36063a391c8eb127a1c8a639c6a319d130363a885070b3623c2030c59500c1301607b80b08e9b1d345e7425d841a52b416b88490f4a09725ffc61d2af1005e00b8cf889c3005c27047d5802e1f52566c01715991f6600b87d88eb3005c3ac4659802e196217fc01705fd2fe600b92f688bf005c22f400d802e00323abc0170ead2fce00b942e97bf005c7d74b57802e54fa571c01725a12a2e00b8e449407005ca8a49c7802e3a8a4cfc0172489250e00b8e9c84db005c13642eb802e0baa49fc017294124f600b92ba9073005c41c47db802e1f6a099c017026524ee00b90f29273005c6414937802e2b8a499c0172c2124c600b93ba9247005c99f4917802e474a488c0172549243e00b924a9203005c92748f7802e47fa478c01723cd23ae00b90f891bf005c85d40dd802e037225fc017097d00d600b803491bb005c848474d8e9a04c42ba8bd517a221d446dc20f15011d365ea874d11b61cd44fd812f10ea083c4d848db8d5a2f54ac388b39b16011a3b6c6450ed91d36459857f06d64e8c2ce8bdb0e9a58d22cec0170afe16547dd859d258122ce5ed89f70cd22f42452c5952ad921d6a78937e908707741d6476d842633f23a6c57117a518ee2ca95050c7615a239bc64117b11cd62ba89f68d174b2c061455b802e1b4438f83a1258111ce10785b306ef0bdcabf952086eb191457941e9802e532c952953c82e3189c30c8a8a8253005c36893eb249e1c6a035c6eb0dda01ac60640d5879e1592036c52f17e901ae03586ed17ca1bcc3468f4117e101ae03580d50dda11cc0368c0b0d9207a2036c4730dda01b45d0893d00d60354979852b0de61a3434586810de24acc36e876d0e6e21e40f488230da21b3c7dd8b5717e23014501814927020ddc0ee816d0a4a0c5c293817106ea04a424c822d1abe1d52239c06b01aa4bcc2a1847285bf2b9416f81dd138d121e2c18ad288e71bb45ff8c0b00d615e406a92f30a561ac437986f12b7a5ab457f41e9802e136c2bc851326ee1ac481883f92bee582c01a86ab031a0f6a06ac06b03d20352191c18d0fa507a62bc854300790356090806b0af2136c03686f30de2035485e85952a0a55b49fc85ab0a560d146778cf319b6147ca808bf281ab01ac2ca889281a72d444fd95f117bd030e2ca871a80db1bb4377806d0b2a2fe2037c38b0fa101b6030806b8dda1bbc5fc4061abfa1a5c350838b0e420d9ca5d90df0aee156c2b2403d8b2a16aa012c04104ee07a4050874d2999008e6a68150802f01840698025007a0cfc011801722061b2c036813d122201ac48b812f127501b6012806101a6440c3508023002e15f498b946b026e0dbc6608b3c80d70184036806b0046005c273853108e5018601e806101a6009419f806f00da008c00b85470a8624c46399603121e04f409781492b7d00f66ad80250a8642cc012c03d004a030c46d85411085030e0618023002e139c09e40c3a85600944758c7301aa034c037806d07620c8c39a88db090e030c34e91a28e6b01b4035854111ba14dc79a4487804a23ac27384868647034c06a802511d631cc34b86b30186229419192690c8e35ba191c57d0aee236c8c088de82731a04345873481ab0094036806b007a04e406a81fd01a615040138486827300f401288eb068e210c2a0848701a60dbc1918138890f22cc45288db0aea21d206ac02511d500f60128c72804f0dbc1de4025807a24fc01280270046005c1a38922804b15f4013806f00d60d1c012892a804f3f1401340d186da1cea013c03d090e01844a18933212e21ec3e080d501a201bc036857d11e20ccc013859f11aa009403080d30046005ca7a813702560c34b42899f041624e41d9873b11ed009e2be86b100c2008c00b8027126e161448081371b1d2406069836f27861c1433a80b8804f03540138481112523c61c280d2890f53bc29e854900da01ac011801708e704f479a42218b061d4209cc0d300de01b417e8385067901c633a8914804b005c0128d69043900f606984c50542131400b80251ada1bfc23985a1007a23c410e80d301aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc12d8ab31b8d36ee02f8dbb2c59389e02f905523fa387c6f58e2707be38b427f4e1f8e6a18ac30f88a7137913fe37587f72552387c27f962b099e04c44e686431459389e02f86d720aa47f42128deb2c5a08148578e2d0a92389a716cab31b8e38ae3108bd6956718ac30f85331565389e7f9873529c6389c714c12f2c550cde32385c51c461a7c3538337067a38a486293009c530ec416182f3225e132c8d54e1d8066007c10e906a89ff13fc43d86dd25aa1a1c9af91149ae74fe46b94a879c3a2a1a713c6b52aa513fe40c885309fe58aa712c4af150d388e11f8c6729a924c632380210be24d444984e218b8a08fc05e46118c220c2e34984d1099e0c2c5134611a26213da11dc6d30cc608ec308445b88b6088ca024e1fa5aa538c43d94912c5538764a486769c37191ca2892490bd53866086813700b238120d9d63d0365385e90f82a29c1f4c445394e0786e60ec48be8c4e86731a9c19c4e05804217c42f583f915c5378e6f18ef702ca3ee26fbd28523ea17c26ddcf9902a10ce634f8337867236ec19b4ded85820c9a6f5d2511f3936ee36290329b6f1b44aeb90ef1b0136c6624857118d9325e36883a11a99312eb378c35265230da3aac5370a7a3122291c53d0a6e312a207c6ed22e90df632693ea83c3077484b88850fc60eac1be837b11061dac43c882310f61f0429b86b702565364092817303c2554c78b869300764ce43aa840f0b12148a5e4c5770e092b96295850695972f243108a7a80bf017c63f8aca926b24d45724c7f8c32189c54c4c7b9562188463b4ae5958e188464b4acb986a188454b49358c32189c56547e98dae186449a41718fd205c43f48ae515112fc657b8bf1150a3c3c5f6405f80be1b4c17e838519924c8463d8cc926420e1417e86d3054231fa6b4c02111d64e1406e4c7b8996130c63d8c7fa1de35d263dc0212b66198c06e838d23653186ad9864d1ad2313a5f0d61b076d28f66da85ac92af3324990818d21de33240c595ec8ecb0db43b2426785fa0e1466493212a66099a44dc3a1073e12fa3d5c6b109b61aaa159c021122e08d202fc2b31192017a34dc6b111ba2f7a303caad0c4e3182302c39f01b917263808678872b0e541cb80dc8abf1be433f441d883a4a0c08c8d2080bf0acc02f86630cc21b4c36b834b0c0e08e430285c900420bf40ff832f03ae243c3fa855f1a2e226c1f680ba8abf1314684867f04de1be438086ab0abe0d8a307c4c51b562a1a2e4c02100be198433182b3098a4f0c303860504721b5c1a5865f0c9a1b4c17e81ff0b920e5c37f87030df615dc06e91cd0d560bbc84a95ae8b930dcc26285c90b5107fe17e81fe8c0f0bf436b834b00be198c330865f0c9a0acc3698021066a0ce49fc81d324de054401881190c0e1fd42bb869a8c0f0dcc2628dab278617262958c4f0b8f2ad451e8627153d017e1598ca30c92131433e912f22a61b4c36b80210696172411d8d1700be183c23785c724021eac0a892c480bf0acc65186ff098a34bc324867d22a6172411d85ad22f214ac010912f1a2e226c11c821f25021b4c20e860708b22f8417a89571272017c09095f9273a1ae455acc7b0c4e2ad25f0d15300461b5c1a586ab066e0e6489791530b3e157cad745c98566328c32486d70696131494086d318fe184419c85c927f256ba26ec6ff0b4619da1ffc3cb2bc90ace36b83ff0696137417e865f057a14ac3268c4f06e61b4c19a83370cbe0af4295864d189e0dcc9fc82b28d3304ac0ee8eb889bb0bf41ff84dd0b4a1b4c34c86770c924a0487785830a562f82667cf5902be37825f0d5d706ba580415e44dd8da61a6411d84dd0192130ca9d44dd9b6215f435886d30d3208ecade90ef1b6e333caac43ff9b620ffc6dd84dd0cbe0af226ecdb107fe13746dd86610c9a2f842c1857d00421c1ca34889d0f8237ac35482f52a96143a6f5c6b10da60aec26d91f70b3e243c5fe44dd8da6579c26e93669b771b4c34c823b0c1e36ec26ec4dd07964c5a1ffc57d0d4a171c6d783ff262d37a617e94b503ff07fc1594dd581ba3a8495e4dcb8c261844256957091cf36a46e3862711cd371e542852f1505371626180dc9b7748cc6dd90c88d33184c63f86110d32171c1c0923301b636ee064953a9b631b5c3f685491b61333e3808cce857b0af43158dba9b830a348a94dbb8c4a2b1a6dbc021257a03726dac6ff0b4e19da3dad58d0f6936c61fd86d70696415c1bf86270c562f526d7ce910a1d36aea2c84cb0d0a16aa6d4c62b0c4a14e455245138faa144a6cfc53f17e936662bf91789b2b15d4b1a4a3d98c219a451e4d938cc2107c3094b9b977e18945cd44a189420e026c7c1d701b9363625f85b08cd719ac6bc45d38d724aa42e995aa9b074f0425894ae9b030bf41cc956d067a166c9fc815106ca00bc9ff4d7d8aea15c45184b338aee1ac42a092f30fa6043c1ed8b329af315fc28385ab0b3612fa6bad3f90679326e37586ed193535ce08686329ae3043419c4d5b9ab627da39ac735179d35be17b95dc9ad30dcc8d94be18afa16aa473c8e717c133a637f867880db01b45f44c5b8b5a15b42d54c07a616224a3acd3870eb21d42600cc5b2c792ff617e81d503a20acc19e49ffaa660cf23a6c74d13fe2fde3648dd293ff1d344ff8bef87163dcc1b386b10afa1c145f787232209) (ReplayFast.packedGroup 6 0x298c324894b0dba21ec3e080d3036e32f43268d8b051a19e20dbc62500d62e6c5d084cf036d034e312805f00d6034c39a85d2867302f4154d44f00be466205ec05f055202f45a98afb15120bfe105929283c3078456f40bd80be252c05e42a98c4a189c1ba804700be252c0358a8317e226c42ba92b4847332f432693990e1d071684988850fc632f424e918d0e1e06fc0e241f58d760bdc097853d2739078696a887921324b6465e849d06f222143f187cb10f61f044719577062a58848c683a903765662094c05f14d618ac5a940bd8c5618946d480bd154a0bdc9cf40bd80be298c3128a6a80bf13fc05e805f03c20fd40108647140604a417f962d190a2524b36889b0c41078627f80bd0da2017c35786d700420aa40fa864b0432086c64281e1127200d446e86ab1c46179422d810d1b2d07862e08021190a17a4af3823903c107d615480bd073e4ab405e805f0c8e13fc3688f9903ea144c64b839904890aa602f84ff0672468405e86471c0a0e7c36886d707320aa42c545138af21eac2f285128d371a942ca897101850e369b8838c85d70bac1b683b880ab015402c81b48ccb1704a0283cb2bcd18860108a030da21abc32381290cca59ac1cf871f0d8a1e1c0ea91e1097e20f43c844ff817a017c32381290cca008436886af09fe18842f2869b05fe0fc435587870742226c1598f99293613923c3c6af0da2179401082ff0d560e7c501871f0d8a04648d446c5a6d20cf234dc4ff0c42017402f80bd0c8e04a433280210da258a410e869b0e3e0e8449e84cb05651a6e27f862100ba008405e805f2c52087432381290cca0e7c64b89110565188605e805f0c8e04a4332839f0042280c36886af0dae514435385c52cd6388c34d86210d8a0e8444d883d0cfd1b162c594508d37017c05e84ff0c8e04a434d87870e321b12094c0210cee04a433c4787817a13fc010805f0d361b141d086d10dae1c6c49e85491b551b1601080bd00be280ca28839f0dae162a34dc0211406191c36886af071e4f041e790bf1c461a6c70d91b322711a6e3538cbb23663e6227fc0bd0dae017c368802114060e7c8d086470b8a388c27f86a72c7218842c5889b0cee1c6433f83a101ba03ec07b86a50d5e16b42ad897506964fe42b7813b12561e1cb1a89b48c430e7c3688797071e4f0406e81d50679162e1a58e2089ff017c05e962d2342325c8728151017a0084368805f0c8e280c2e28e230d4e0e6419e440faa020d342078a2088b71b444868974873f0e7c33393ea83c30fcc0f0441d85fa4ca21fbc6eb0dda3272007c69f0d4e1a94357800f021a054406b81d31c410e3611f82c1053d0ce62e086d3004257441fc83f32bd21a6a0f0c5c107f21a6a05ec05f0c8e02f41c684c52356017c32380bd11a207843578021159a006c8e682ef0dae1314150834b1b16328c018838d150e14ac3fb919d0f3a086432684b10b5a1c0c2bb8339189e0dccb0b8332871b017c32380bd03c213141508021159a234435786d7277a1b4cb1987bd08b60acc0a6834b1b1602ea19cc339071a1884647918118c90e365569181157d0ce64e186211481078602f8647017a328c262919d239a008417f81e105e62ecc2628647277a1b4cb1983f707e23e6410e86c5280a4cc422c8d210b6107860f0805f0c8e02f4262919d255a4c820f0c05f017a191c0f085eb12621a7c15443358aee36ea0f0c7970c8e328c8e6802105fe1abc36996330f7a35a41c68007280a4d7419a841d24d102f602f86470dae008405e857d190a2acc49c84ff043223740f082a10cfe19dc1a58dc70cb64cc4633833883c3017c05e84ff0c8e15f455986d720aa132c8a78e070d5e321426190cd0042086446e8deb1c4602043fb80350696196c19c8679122a162c102828f17ce0374168957306663454086946b0a56387430f8b83150a234c0f08e0e9c3b4f544de43398c8e008448b8295067217aa703c6470afa2acc010821911ba321449c93309b8f15f48ef4dbb8b2e16b2559c01b07f2144c702473b8ae630b227fc05f017a1cec27f88059c562a02289cc850d5e00842f486a50d3e144a39dc647190a1b4ca4796330b82591a19bc6ed066d184618e9278866f214c32188f8817b017c82a8647066e2acc6f596251c3e1ad4402867f1b8e081414a80bd07be1cec2bb861086170c2c27b40bd866e017c32388050cfe0bbc6e391ef043619dc16986d7156637acb128dbb0432388c70e84af069638b402f85e90dae02f41b985491c0d371e02f8647100a19dc32683370dae2acc6f596251b76086471185f121ca46ac06c8e2d2c26313a402c33700be415455986470996130c6e386790b16487c8f888048c2338b43084e1d8c8e00842f4869f15c63fec1a58b288b17162c2f84dc78986132c19b86d700be41545598deb2c4a36ec32382191c461abc01082d3122e371c10d91ef052a525c2138e2d1c3a56441a58de29c3b017c01085e90d4e1a7c571814d2872381e62792d51fe62214a45940a9b8f130c0108337122e1b5c02f8ab31bd658946dd86470432388c2f5834b067302f40e983389b77017c323944f0a7a381c8d94ab380be191c1e786af0b82558c70d433780be191c70e833689ff18ac30f8a98866f017c323905523fa386c2e28e23066e389c9808679098619b406b8e1f1bd636ec1ef85e500fe)) (q (ReplayFast.packedGroup 6 0x2b9c3c8459d8c92008448b893d0cf1066634e819885e713148d5406f85e601ba207c7e918f5047e37786ed2cfe1864646406f80de191c357904f00be02f408f806f0c8e473420791532c72131430381550dae148e1a480ba881f02f408f806f0c8e58e42d443af8f1e38fc1d78f8480df047c0378021081e167429186270cb3430c60a462780de103c08f85230042167402f81c92cfe1d54aff45238c32148c023462183924aa2307c7bd1829103eb37806f081e0fde1fb8754881f11bc2074607804219fc8ce91531a2d16a602f86d7068e131401085a90dfe1c041de867111d645e42cd8a3c8b531314010867f19460bc432c893f17c1161e38c8cc083931adc2c3411f80de02f408f81c90c8e131465191ab09624f0a0e4c1c905e7232405e41c980de24d408f806f017a017c262857f03920cdc179852b07ee16a42c1853d0b162c64b228aa485e7011c3878b628393047c05e84c500be4f0c28385830a561b5c1a39601042d047e05e81c90c8e2344037811f1136131465191ab095e12c4307852b05e5047e05e806f0392017c26293010c8e328c8d584af0962193436b834723e6183c29585ad0e06047c1db41c980de072449a446f8dae20b21fbc6190c4e14f455341c9817a01bcb3786eb00be1b5c10f88c9068e31fc34d880503921bdc4d587c927210cde56586190c4e29f2179d35f00be2e446e48337159e0fda11cc07f2c5901be05e88c900de02f401082f30ade11bc50186cf0cbe1f441b984c50472030c33e8ba905a60ea42d887df0a56011c43e94871b6111be03780bd00be11bc3239633040a13146518d990a56181c9498b6888df0bcc2b780bd0f0e11ba303c64d268a2d2a237c46f0c0e2ad4082862088df017c05e806f043e1b5c1a3846f098a4b5443d87c1008e2d8c387866394ea575457643b5868e0ed2179c06f017a017c36b8021098a15fc3318a030d9e204432f87d1279208e42cd83d7018618fc37c87010cfa0d24161917905e6345c295804701ee087cb3f92912a9a42dc7f0892b269e29aa331c06f20aa01bc05e84c515ca198a310c05f0c41198e2e9866288df131401080270e7a107c6c9918915d20074237473d842e0bc43ed4663acde198a237c73d08dd226e50b8575183920f65d2857513d120b62788627100b43543dec575141d1c3e84988850fc632f4ac2870e8f3755ec4ea479180be26b431389e085ff5a9458c864318b901be05e802100de5674501948f2c660f7c10282ff00be1b142b792930f0f14ac8bc46c596ba15d44ec44f1952215d44d942ff91f20bfc27882f72baa4a4c3e490fb0f2214bc3c386c514591e46b15882d0ded1e1e098852f1952190c61244f180be27645ae8131061a55bc3218b6485ff017c53295770f9243ec27882ff137e1b1637686430fcd13c6b158aa90dda1bda17fc1312ade190c54d406f80de0bfc527862716150bfe2b780bd09e2189c36291790a560bfa362c05f16c513c63628a9715361aec2b786f304260f742788a908d8b017c532406facde23e436b805f00de0d0c10f869b0d8a575410587c919ce1bda362c69b0d8a26ec56182f70dda04ac88a46c580be01bc36b83430d36087cadb821319cd198e02f94e325521aec3318a7083934f4409d8ed080df1a6c362806f03911b1603787e72b6e43ec9c889ba80df01bc2e9469b80be29943138b628cc7017c34a96068c4329c43138b8e8ba71bac37695471935162e02f96a716dd161e35c86bb16f902f62c380bd1009161e30f862b017a2a6219bc6dd066e21ea24ec5770939144e70b829e89ff15d40989234893b1a7c34d43398c960ce2094c6d721fd02f609480bd06eb192419cc3690cb504a609480bd06ea0e44b198205291e0fe4323802120aa017c19c857d0f36198c10e81f10cca1a8424e8d5b15a6165c48885b10a564a4a24ec06b0b0d116e3238d7687232bcc3218bd886eb04a45ea862715010ce602f8b4c838b32f41bc81c511310b6e2ca82da861747dc2d642db86ae1c7a094c0bd0d6204a42be95bc813b02747e68def088637f215ece6d1bc210fc82d4129817a017c0948647291e58cc15e879b0cc2198cafd92ad0c8e321402f948f2c661e6c32683f90042280c3158fef05b614cc54942db8afa0814315805f0dae3e641a183751696313c2c1837311260d94122932b018a021c2d5850925890af605e857d0252191c66142a99f32063a14dc5731855093e2b58593180108e601086cf2996197c3e893c907260e4447589110cf9078609d8002836f141c65093aa817b02f402f8021140658cc10282a9036e0af40f08b9917d22d3c541823905ee093c14d41e18c56078215ec05f06720af496a862b10f61f0411c41b7817a0aa4b198205291e0084501864700be06dc29c852f0f360b6c5a88d4517e9093e12787bf0f9643a20dbc0bd036e58cc102948f07be008450190550d5e017c4a586dd10f62064ade856f0aee0c2a1bad29314e10ce69498b76857b4a4c53342a9855206da11cd577169d07862998aa0836f47f405ec0bd0e9a04a6312862b152d02f647380bc81a70da43248929053e0a8c34e8d8b243d02f602f894b017a1924069812918062d4c6308b9d0dba22143f1823882530af405e80d3036e17cc094862b03c1071632b81c4836f318415e40d38c4e189454182bd017a0ce402f86250c4e) (q (ReplayFast.packedGroup 6 0x443d38c5d02462aa20cec7c10247083cabb4109833a082c144401180de086400881230212299436f88850fc6220c3b5887b0f82079c4e281dd1086071609581c5061908660848123002201bc4eb8a6115a204ac10595c08213048c008810883cf1b7c44287e311021e8c16b9193041609840b295c0829f079c8c9410980de415408486df10f6220444288410f821e8c3f1814f0d2a51e456e82d723260c340f3c16504c1053e5358f8d149104265308109168d048e1ba806f029e1b7c44287e311061dac091801104321bd4b1a89db14ce0774421812b03cd0866037812300221bb4362918483cf57040e2c25302e5053e091801100de275c4bd8a6102120ce45a34123817a00440378a6516c604262da8641041e3f0a082c4cd272d03b602593c70369004608280ed00de004408481230d761b64440885110f61f0443c9577040a58cc0e295d505be4e444e9814f139907163e09577040a58cc3769391038a26f42dc957f05e626dc26a89c3160226e20a7c5b9029d048e32386bb0db221e43e5888110a221ec3e086ed05ee55dc9c782052c66079c091834d0b7208b4abf83170c0214749c895491431079e3e08123038b4e44aa489b482471abc08dc57d258d042635d86d910f221ec3e0810902361f2c09185d8829f08b4206860082470bdc9c881492a3d04269c889ae8023041407686470dae0d2403784c511a247348ce813b1df64e0c0089153225e055468b80ba802313148338647239a10ac1388011052a0a5c56692ff26ae39bc018857701ce346c2429062820b41540764011ac6609c40088219048100462e6842b20d258b47fc90272292118c6f3801120cd03b635d806f0db221ec3e0810501da531c35d86d910f61f04abb8375272226aa076c06f01da0414084806f0d761b6443d87c1271e048437692bf2552507432c41098dae0d2467a8d8a81db0414076806f0d761b6443c87cb10f61f0417b87a7021257ac591967327020c5418b8373167608b43e88b34821303b4082806f0f4e1aec36c887b0f824e3cabb88790dae0d244718ab10246162c0f3814f081a149a082c06f0212041403786bb0db221ec3e0884128f2083c132939113690426076806f056e1aec36c887b108251e49e2885b25e216d432088790f961f0437682f72552083cabe84f504ca0424b2b81c5099a135455693b3154503b603786bb0db221ec3e080ed0c4e01bc35d86d910f61f0407682b707b24e3a15bc06f020b04142b78532820b01bc32086ed230903b603786bb0db221ec42087c101da198c525947881db192435d82b701da041215bc06f0db221ec4209479041e29d2082c105177d04e609685750272390a132c641212621e437686bb05ee11bc954410980924bc42da86ed0d760bdc9c7820909ea595c1e28109002a1cac3d484d90a9e18dc95182b704c9194647a84331bcd189e9c889f08c430f9c27d4619962a4e447c68a1925863122303cf1f1c2205947ea411d82aa4cac8c180c5023904160828bb48bb34e444f645d3a72228a2208c5b90ca210442fe414f90f21f2c02385d305ee053c1bc93808a4f21ec3e0836b271e04840a485268ba730842c0806f0a65048e09192928a4f160443c882310f61f0429395df22763d540bfc15302fe0552091c12328fd171e0fc8a128b7f0e5c5fe45a986da2bd20b8c17115190cb607885a885b71a8c16d4185806206120a7c74d18050516196814e80cb01940a2406780ce462a1cdc0d7073516de3cd88a885830b043ce42ad8dda0ab20fcc6bb03f10f1e16983c681df03bc687400b837e002a202c40516ad16a60df81e28b3b1914b46458b85ee1f2c2f981492702048c18a83730fa22672091c0450f960bdcb2b86ed02450f8e1f185b70bb114ce36f887b0f82210437685b519e64f12291d05920ba10b483344c198f2079464444af80de461409c962285b71aa416d95048807016c201446f8b6a4d54274872c881f056c7bf406d80da14cc29c8c50857328642b98c46846314ac2d841e78a820acc397412382461f2c0a49381062e079c15c82310f2a1c9c2df84d70e590fde29b8c10866f061c98942f38c9e32f2159c1532306137ca35429b8536283a0c4cf93031208d62b98c128393229c50841ad942615d460c41898de6343208fc2f709fd02de1fa962c80df01bc1b48beb016d02f63578d8a816f01bc05b8649017a0a3482740bd80de08d426280bc816f01bc05e80b7018a032426482b2816f02f40378021016e2b3400d805f023e036426082a1216a055436b805f0a4502de02f806f0c9202f408f9639016e130415085d308de24d419b81890a56342465182d3095e11ac1ef840f2b56162c3da9594831301bc32480bd023e58e402f80b7126a1304150833700de192405e8ca30c9a32f42d440b78982036c32486611b2619f4940823d110e02da094c36d0c92385c0d6411f80de02f401081290b3a047c566839d0311047e02f806f0c9200840948811039202f42078d09051a0fdc36e887b258e20642b78577023e188463f87b527a21f82136c2ed1a1104a60378649017a00840948acd060a3424179826b2c6504a60378649017a017c36b81290b8e342465182d30c9a09b428195e1196109b6627898306f216a2135c917051624a2094c05f025201ba0c4c3690062006c136893304d6062406e45a98b16) (ReplayFast.packedGroup 6 0x12be25791850dde1bb451a96228e471cd41c891868bdf10347ee87171b3917b62a08d8c8b171a944c842658e460bb413284f70c8e468465190f52641099682a872305da1c8c13285ed180a01bc2c545ed87661e5a132c72305da1c8c27b932126b258a42f74115a1de04549ae400f8bda003c13247978c8e196a199cb2923520cca391c4f706ce0e141dc455d8a7e33ba27bc4f70aba0dbc00846c5868e3fe22aec6470d5e251227bc8e709ee2d742ae86c50a561c8c008455d8d8a239c2ae46c591ce13dc9a880110d8a1fbc8f488f52c6600443cb89b491eb01bcb1988e709ee2dc436c887b0f824e423cbc2ed04821b5c47c46c580de239c27b8a9111ea2c1227bc4f70a5e14e4295890d00221c8c5a844f791ce2434362963326a20904008806f0dae13dc17687ef23d218e447c89ac8c7304c431c44f791ce2434362963300de58bc27b4639a6fa54bc36c44f789ee21ec36c86870d6e13fc4f144f78f82206431c84f7135a594c4e2470f89861c3a391d6330c8e13148e691a10f2e467433b869f11fa19b41c58f730e452436b1993510482004403786bb0db621ec3e082f7225a04c44d995d513920bb43f791e904b523f62628e248e47353439148f9868e2d6a47ac6bb225657522c5d62d0b1639ba473c57d0022237632388d98d5e4f2a25cc0e70971234e38182a691a3082c8a248c393fe4fea45dd3712c9522a69df887921321ad4a7d80b5035a0724b138564914f133c4db48878c8a2b52438c92b21ba391a2e5c02b005a172a302c64723990e861d0860490d745448f682a28e2f3f746d982471ba107a632487170e3207a2144c6490511144eac18c408593192406382e70592144a421ca150ae630c2328d1bb23650f761ee85730aea2a8a2e7d1112769148e82e90590ca2148a23ac5cf08e9120e2068482906b359c41a8002905b3a34a1248058006344c0ad8e3885c30b842d84429a4ae0b840648428846b05646aa40b5a5623e4c11a403b807602d2400c3d129051fa664b893c8fc3269461d47bd8dae14fc67c47bb8ede05f2392c1dd034111565d98d0484df035c137835d039e0d8a20ac415286e09e422a444f889e1c946a147b5a6b6395433b47a9a3de42bc3d0c4cb0cfd1e762b88575144d1b068348fbd02c23d7a2edc0db2aa1120e2d985fd2636176a04cc01f00660264270848286271b043868313113d1e6e3759642885f1e6c839842f20f610d483b479b9a3222ec83c843720e910be220842f2105142e2858c590ae6288a236c95d11f910a6214846c8a7b14f41fb47958dde4b5a3c8cde71f7a057c7af478f80f22a523c3c433200d1cf692e85b0881f3c7c2078e108e771424ac8458f8b1e3592397c195004918eea1b82492869113e4f5816526951136435922f088f113c31d8453088e11346f9440b9fe6375ca07840a889f18ec227844908823832227cdf9089e41ea200c03108011cae7bd93491ab9105671d84151cc118ee31d872b08861114708472b9c16112c8444725ab8635822f7c6470b8a17ba387c93f0e49163e2c78249075d1a6e6138c450b0a30c2347c57d219919c633885f70bf2417a338d01d0bea40a2313c6271b6617d46df4663a05a40ac216902e8c7741f483c84511be918de8c4933d077118d631a943d1b4609347f44635a02a32547ef460d8c1a4d6a313c5f71001186614596368bb336746d0842d1b35027604e88d88ba738246e686351c29102e6eb840a8b8f421c83f8635206d162e0838fbc857b0af42c545038f76140c7c78de08b17379c833843920b9153e91e935b176d14ce03c816e8a4f299c0a48aa08a3b15dc31d450b8aea15c451b4503a89610b46ed44fd8f420982237cd5b08de140c23184fd2a2215cc50b446388c6307a281c73b142113f66198bd32a2230b211ac235141113d629b8c2089b327242b98b0888df1ae411984638ae6282a1eec9b90ae226d21e6c6d10185042637a919305ae04221e2cc490aea28a2190c4db017a0f342b54317a6662fe45ef42f38d722bc216fcad716b90b6e36d887b10fa2104190403d8aee00f215bc68f09f90ace04b809305490a5e324939a8513230c48b920701b9062637a818884cb1c0c380850a84331354abf41eb85b61aaa05ec4db2649004600880bd03d614dc5bf41eb802214f429b80bd0d7614ac03786d7189a0acc36d887b0f820d149c7815d1ebd02f600880bd0a6e2d7a082d2f3296204841ef9506817b07ac3578105017a0044037853d0a6e1aec36d887b0f8218620f5c0110d76041405e85370a7a2c543aa8c63154102f600885370a7e02f403786bb0db621ec3e081eb20aa0a5a0f5c011017a14ac1fa81eb262d02f62be80110a7e14dc08286ed017a2bdc1ee8bec817b01bc008853718421aec17b80bc820b0414008806f04ca14dc29e86bb04322862132c0110a7e14dc08286bb0a5601bc36d887b0f8209941448297a72227ea144c64b11a10996037857d0d761b6c43d87c10ba64d541ef959f0a29086617b8d58820b01bc00881050f4e14f429b86bb0db622143f188790f9621ec3e082f72aee4e3c0ae8167062e0eb41238aa0820b004436b87a70a0502f636d887b0dda16d49aa887107be0412008c01116ca02f400885c6817b415405e806f0d761b6443d87c10022011c56195d5166d02f605e806f0d761b6443d87c12a92)))) (q (q (ReplayFast.packedGroup 6 0xcdc2cf441b9252146c79e841b1a9d252e7e0843f1b0924e633989c6881f48f472a85ae82d3103c0ae81691ac124deb4894ab0539100600d8400910f221c53d4935810a03f42d8426f84de063cad74933ab2647cc98049318586443a494c7171fcd243621384250192281a373c6cd0dcd1a665d18699140923f61178137127235c238dd23d26b61c6a180c30121ed1cbe074872e91f315f42d64835a03a12648124197906a1fec21681971f22065c7258ea691eb454c897859e91cf191c16045ed8afa17b2468c6d32c9122a635f91292c3a5442452c6eb0dde322a341c6d30d0522664e0861d147d072674f81c8910f29dc1f38a72890b4f8424244838c36120a3f2c3fb01391f868009003087217623e1c0ff1b891a0eaab810d20c119b634e89448cd3035c06c866c8bc3025c5a1436383060d8a2c5d0c9246612b49e142e5993e0b942f044d980665462013c6d709b20bb401381ea89b31734243c21f03e90a6e3f2912684ff568c14242098d7635bc03d41eb80de01ec10282850c8245145b2407b80f6003c13f860f05361a0c0f5807b001e09fc307829b0d06017c0fa86d70d6a45fc43c9099041230da13fc00f00f6283c243805f04fe04ac3cb427f801e01ec02f8a0f04fe30543aa8638890f003c03d82db941e2d8c3f08c2084ff1ac42be858a8413121c89487c3186a0dcc369834b1bd107ae61d86d103d506261b4865b18b903ae2bb95bc80f706242be86b10d06017c0fa800f01d6162c7c6807b0da207acb2a82092b7a136203dcf5b00be3e3417e8bb1142e2c4c61486b9212e14dc6ac887b1106221417d88410efa1dac3f1807a8413461416d8d6d0f2d03ae0c4857d0d621a0c02f800f0b163e341ba866880f70a1410482151f1a0774095827f08fa0eb40b9837301d64fec0ba819f011621dc3a4873f0e520f8c03d466980be53ecaa78a4e8b1756f4b3741898d061b5c2c586690312226a334c58b0d06017c36b8669142e284c45286ed0c823432334c6691eb61e5c0988a908cd3190460c86691849162e341805f110e1bd42c54887a2fe21ec40c87c129f6190460c85d7142521be3a68bdc8baf04c418685d72ad10a1e1068286905308cc9aa41eb8d62136c24e81ea8d0707d400842db85b61a0c3408e9a8fc314dc0fc4797a9021a04346912c8b9317241c583b88dc7143c6d78e7f0a1915e60978874864315e419040bd8af202f2208c6c3082115162a286e28eb302546ea42eb81820baa069c0c501a51c3e70c813a8de715cc41446c581e2348a094c2ed025117869c38c0c8b230644113445f8af2357c97943b59bda0cf20fac1f50b224e1c1da838f1b06325c22f43b583ea164436b83b5270e0dbc2c385e0876b4e1c1da839306de17842cc8637868e24da2f0d38706de4f0c265870e876b1c842cc859b11d617241da45918dae07d41b3838b0fa2320c1a383b68ad315fcb0c41f58ad207d22c5cf5b09e253ea2b4c6d709ef513c1a384af870a46ca013c347004d0fe61aa893a83eb003c0fa83f9095e1f8402f8f8d1eb6297a257c3f903ea003c02f82dd149e59bc7ad43f9801e30ec0fa800f07f21b4c25786d300be1ad4375966f230e255c14d44afa64233240c196b287f3003c0fa8b0b00be45fc43c909910f6216c3e08a972bd60bd41b38c4a83eb01bc0fa800f07f22a7a23bd3930bc10fe654b82dd149d07d636b81f5041e1b120fac1f5001e2e3c4688b3a842f007431b41f583ea1b5c1fc83470eb2085c013852b095d0fe61fc800f05ba11da257c3731132160c57c867527850fe68bf887b0f82003c1fc8b0a83eb003c0fa82dd22fe21ec3e084ae83eb45fc43d87c107f22c640fa8adc895f57545b143f987f23d6a23bd17f10f61f045b1846fa722334a22ad43f11210fe6091888686734f44109897885cf084c52c4265a6ee136c5ef422986d656c2007d633001d07fe17e8d7506bd039e0738d1a801f4154007413982b63cca007c4f704ca003c36b80b7873e1b441cc8d81069607fa007c00f027202dc2ae400f827215f4114806f0fee1b644408851016e191c13284f70d5e1b5cade865b26be003c17385d1188611bc95442e782720fe42be937707522b8c8d0400f8696003a152c579075108a609c833909ee09940378139016e468434f86af0dae15f415283db27f208a2152c7f70db221e4411888110a20a9422a94fa854b0e4417382a488ab11bc1528d5a8753063419042e78c862c1ca888b0c854b30f46178b89184908a61a5858a83cb14dc6cf41c98da20da41cc8d532bad0626452818882731abc27b813903924d441cf823f0da20bf41b483992bb255b4ade85591185072609c864b09ee01bc35781c90fee1b6c17e83692b7a2f242b781e483930724297962d0272192c1b4822905de3ca415282e705a64d441c686af179213dc3fb826500de1b5c36d88850fc62e9c1d4837327fe54cc5a041c982720da4b16806f09ee1fdc36c887b0d5e04e43258bc90dae062440c83df03920bf40f2cc13183a07946084229854e115479441c992de439c31c8a26827314f427b806f0dae1e5c09c86f30ade06b40e481890dbe229443d888110f2226c42d885121320bf43278591211e5904437822908ee160c1b988a90ad21a846ba413980de1e5c27b94fb230a12bc36f86ed114a21ec522813918d11e5e37a8b732c55) (ReplayFast.packedGroup 6 0x3d402890111cca022c01d9023297e119c80e8069091a01f407380ef1dc606ac01f800901421d1404d87fd20320ac41f6902881df119c9e340e79f4e298c6d6805101ea399401d902300fa119ca5f80fb000a1a9c351843501ce409c30a8a0127de19c2073d0111f4e40641dd91ca80fb06440ca819b1f2a3b8c28494e8808706f40dd9019028a3d2a01dcfa7000a1a9c35180c519d605840118f4a8013001435386a30d5233ac13a8ac9201d00167d380091b5a00140b59022801300ec21a84cb2042037c06280f51cca3e9c004901b008606440cd81951dc63e5452682e3203e152c245829b25f5010e07a8e6509964084004901b086a037c88d84bd0e9d00260048761203900262659021091a3e9c07a8e65000a408c01d8435018a2474406880b0fe61ffc3a38ca51dc6010c00484130a362912021c0f51cca3e9c6528ee301be031405180ef032206542a5801385c63e52002c03b0996408406f8013203a01a424680e71cca04047d380052036010c0bc9019204e106c406880b0fe61ffc3a3807d01de19c42a587f482f33e9c07d9011011610d4265902101be0abc0de90ac800b040407d901101ce3994265902100264074246843501be00147ed888b29250016080846701f6039c7328013203a00ec21a84cb000a1d342f3867e800b3e9c2659021091a10d406f80c523ee152c25a880b0ee21ffc3a380ef09263294002901f1dc6158452691ad1f2a06e40bc41019f4e292c6d640ef81be031465280a309262972073c03b01ea026204dc373074e03bc1dd892081333e9c5208dac802700ec21a84cb204252fc80d90270132399407a80f71b5a245480892970e82004c42a901f2d0617cc037862e813310d4265902101be026480880fb1b5a026c89e902902025a0c07341018996408401d843501be33ac941879301cf594480f409b9f4e202c3a388951469026601d84cb013633ac06482d3013211840804099a47a0e04304867c80774094073901d007639947d3808b00d2132c81084350d8a132c810848f149636b407d9011055e0aac80c900f14c2202c3a380df018e524c7ed92ad04e20d6447f80a68077039c80e90250132409480f80911f4e03dc80880690996408421a803b140e403a01dc0f701ea132c81080c7052600ec148c291255900ee6d68b5b00763f6a149c74310260a4a04cc4cb2042123c21a80df013212ea149c435099640842478a5e813303d403484cb2042123c06f880d10121fcc22080f7202203d46d684cb2042032467582af05620aac80c9029201e1204a6193d9077e0264149887f0e2a17cc18840e7a04a039c39f901f07a6298c6d680fb147e4042531cfa7149722540b28ee2947f0ac452548ff832a3e5244ac073018a23fa39fc4cb2042123c0628a61101a202c39f87ff0e8e225480880f701f639947d38ca5147d23fe19d84a8912b10d42659021055e0aac80c900f14c6399447f901b112a1d846d648ffa5f615441ac8f94912b23fc44a4a6381ea36b47d38165095248ec7714a61886a132c8108a5f81be12d2073c4cb2042409424780e71cca03d407b901114be36b403184cb2042123c06f8809088333dc22084a894bf10d426596b12041039e0738fa694b333dc220d3f91f29039e04584cb204240942478435018e11040058063000236b407d901114b2407c073827104f209d47ed92ad201d29660318dad099642f423085ae888310d4265902101be449a21ac4cb204203242158a592046110421a901b2462407252ecee3149a407a52cc4cb2042032452c902708863d9480d4a598996408480e8437204d29360c881951f2a043ca4c4a4b99f640a2522c33b1e9529062548165235a3b8a51ec4a902ca28f251fc4a9147b0cec7714a35994a3b8a3cccfa71b5a12a40b287991dc528b666a87048f4b082c43d88850f820c3416b814f8fc61e940a74a238d96152250cc12b1369285e49180171a21284626881312a6d282e29588b2856f207c15b4a0785561b12501c12f1a764c0a4ffce6f20ce379c8368039091e12e24fdc12f025627e231ac9e502622dd2123c2470c6927ae54e820b162127a629a91228947128c6c7472b8856243489d84251caa00c40a9872a93c7007493549e18dae017c013834493b342e41f64093921e024c1f649d5801a477a4e9ca5d158a082c59c49c583ae248a4e1c6f7211a461a436c58517a10b3e0a490ab10d9036e2e086cb2bce4adc06d82cf2192549a2ebc8190f82390c2ba85d6937f0bf445d81fe85bb017c16e44c7a64e131a4dbc06f29f526c603794f88e3b0e6438e49a5803234724c8c4cb02011a661a086cd06950af615e8698876b1a7c35383b527bd12ae32395b90cee4f6425595fb28a11b56357802f217e2b8436a4983920e0d921e1d65d0acd0c9eb2883c325a50666167832705760c6c0cc497b836a06c4087968691d3292c474820b15d925d606380c901fa25c688186c9190125bea3d8b1892bb01bc3d385cd2cde3e347ad8a4e92af009c008494b841e2932494d3f124ee19da223c44724ee102a38bc94b0862112c6c3452da5ca52da25bc21324b501b6036852c883710b425b4253811e4ec2126c15302aa006c06290b4848f106c1268253048e1c5c28d8d4a84a7367428d8d48849b3f74129824d1e75201e79a899b1252201c0b38d469253266c8b08d28866f)) (q (ReplayFast.packedGroup 6 0x2540408599122e19e433f84cb12790256014864701b207440eb859b012a025c8d5963317720a2c1b0409783ae00a48d98274812b1abc01486470cfe168cade40298026191c04a8029012e204490588f51209025e04a86470026025c47a80810cd219e204bc029012a004c323899f279a1b2433385a52b6a19fc4738d80805302540148583012e2ebc0608719186220dc61f8c270d8657d4b0486470d5e135454e8c41162227ac2dc82d7209e210c50a95cd0f8a1efc3d891070e5a0a0c2a982f504c6331a060c029184e07940888029012e20dc61f80c10b722f6c54e8b110c46212c58e8b668183025c41b81e5247a04440148095187e302c206834b20bd025e8fb809511ea004c32386790102243c0e886692c66058c4c14095812e079404a80130c8e1abc26e8679010219dc0ea85a524d237dc0fe4097812a471c0e8801323ee243c32386692c66058c6e140958026191c2cd81e10cfe172433389108053003c01485a30e06191c0b1867f012a0044aeb88f4812b191c01485a30cfe1374258800f02c6004c17888eb121e07446e1402991ba00a2040d1f72392237a014c647001e1b5c0098011010220dc2cd81d3073e19dc9b4871900510206323800f02c6004c8fb88f50cfe19e48e4890f03a2260a014cf9915c1004e06780cb0182025c04a859f00264e1c09487ea8027004c0f280cf0196167c0dc8837003200ac0149265043a0202014c01306d21abc32381e28027033c065859f037203340158837047e03040148019032a1c6410e91b315c2004a0dcc0cf0196167c06080190c8e1abc9e693af0b4216942a185470e0a564c33f906b076606e2088c64d0376032c067859f0222564c0ecc5a5279904460dd80cd0056033c065859f106e08fc3268097012a0444112838b0686004448f8001134208b44774081819a00ac11f802d019e432406080190102003c4d0898511de17bc4a041bb8c9a191c33b864d03b206ec11b82450986132c13a91cf098607942cf883703a630fc91e834302fd09d62d186af24ba0da48a942458c8e1abcac9899f09ba169492e91c925f20a548a942378d5e191c11b85a3279508de326959283cb191c65141bb801e191c35781bb052a078e26e87048377078c8a9800f0c8e19dc48090550375078e174806f0c8e1abc33b84dd11e2169493481d50d8107862cc859b11d5076632688e483a7166c1cf8910839715f40dec56f03ca3fd41a941bb82c60aa44c141b9852a497a0cdc6bd1145065649e800f12c5035676580d483230e24a094177a0a23e5c7de9035207a05dc737417f8ce232e20bcc3952a45058e0f994ec828b1a54524821314d504feac78ac704162cea089ca4314762794ae289c0822358c41b2410d93a63392085c2371c4504062ba863881eb460c0bf40ef86de0a8c1ac81d881d3287c0f040e79d2617e474240a7888634da051c1b106524cea050c1d70831026e025897a813301bc9aa407d87320bf41224053a77a51dc3b1805d245d010e36595b48083058c6bf403fa656501c1e1403b8afe01ea011c59501860b4438f40138022258a005d0fd033d00060008fa6801304ec09b81130a1900163b38172800300040028dad00123d2c0ac90cb1dc500269fc80051b5a00040048ee302ce408c930914920363e5477181932352002c215846908c2408441a80f100fa4544732400b80020212004c0051b5a0004434400580e605940b584a91dc6408c0868099204a0014004815302a24fe434180d91f2a489cb4184272036407c22e85510f9e4082004c00500e605ac81181651dc612a408680e9203a00247ca800b002604ec273850920364ee41e0813700a639940ca83ea8027074cb06400b80e628f2004c07327f212a2002c07302ca3b8c25482fd2305000606080c5000a1a8c7d380011cca03d46d6803b032205943cc8ee300a623f2000c009204a3e9c2659021091e10d406f808b096a202c404880f0e8e1e2c009832d01460004020803900163f6c6d691ed20220b540534013807e3b8c7d38023018a06440ca8012807f132c8108009204a3e9c247843501be00fc0cd888b0145008e01d80231f2a010c73281951f4d010e004800500464fd47ca803b03223e9c0c98ee3022204fa011c005018a0bf40118e6501ea1e62011c023202203ec0804023800a00ec0c8835b201e0d5c80c8977001240940e58275008636b40118fa68087132c8108009204a123c06f80630072225a01dcfa7007639942659021001240942478005086a037c0219019028a3d2c03e901b02b23b8c254816101de408a03ec88b2235010e00490250996408400280c500860cb41d3901101f612a408b81508087002481284cb204210d422a403b899640840049025091e001406f80f501ee36b48088fa700c600ec0a29019074e0abc1968a590f0900ee07a84a88013040401d8fa7000a03d473280090047066c771804d21b10026004901b0996408407a8e6501f640440028fa7008610d488d87450e9e1dbc40984912052008c0a283570fea3d2c0858f94804703ec808803b000a3e9c35386a3018a33ac80c83bb074e27b401183331e9605244eb403b8012406c0028fa7008610d4265902101be064408080fb01ea4044732911b0e961d3c3c58813092240a44ec9019074e078a004c0051f4e010c21a84cb2042037c5318dad01f6) (q (ReplayFast.packedGroup 6 0x95c0bd40b58c8e00e402880950b8a170405890ed0b86539c22780b50bf217d406081591c4635fa060cd6318ce352a05ac09521da1abc2e08647209e0d32058c6470d5e02542f4869f0162440c2d393cb0c8e1abc04a85e90d3e02c488185a72b7a191c2f88f990c8e1abc04a85f1291e17a434f86e50162132c8819497016a19e426185c50d4e191c71195b5043a00643f48ffb0cd24f4a05ac69f0d4a0a541d98f9922a64d04ada8151076902c604a80390c8e17a4876948f0f6a17c41028051002616b49e1809d0ade025e4fd8bd110ea2f3a04ac0510072191c04a809717b602c4a4785e9013a170c49440b1812a004c04b93c3142a16b42be85af0a561c0c01c86470cfe01441ef90e52c52306c19884ff040a0bd4137963305da0e3454e834b1255025e32386af209e025450a812b007202545ed84cb0162191c05a857d1566453c0098c85246616ac02880c1012e34a46808716812f02c405a80390026191c6429233099615f4559914f018216ac04a8a1503ba2ebc066873b012d033601c809517b6004c05a8c27099602c43238c85246600842618051291e17a461f869f081a2a2c34d8e00818300e404a8bdb002615f42d580510c8e03043878519089610fc38b815f1ed1030604a8a1500a200e432386af0b9a000c0608baf03ba2e2a060c57d01823ae475f9269087e27f40bd40c197b6041c225843f1e0102d604a80b5142a014401c80130276287c06080cd0a923b146f1880703ba54cc8b78baf0c6646cca3a40cd813e266c0b595331d8e154474a40c1812a287c09d80b5142a014401c80131a5235040ee8baf018234fc403809f2a66154469340c18c8e1abc2d393ca816b191c7658095007202d450f87ed018102d602886471d9602d46c48ddf0162132c04a80390afa32145599233229e37ec68f8bdb086237c4083834a816b02c43238ecb012a00e400980b5019a3f4c0718c8524663f2421f8bfb10da303a071c13b143e3b02066c0130072025405886471d9605940b580cd140a07745d186470d5e081c06040cd889610fc060857d190a16ac91990710e763c22060c13b0a923c4a05ac0b10c8e3b2c05a8fb502ca057c779870f1ead02d600980c1069502c606686470d5e038c0288013016a384c6c880950c8e1abc50a81dd175e03c46a1813b0afa1a3c2d580b10d3503c66c881210326113ca998d7a816b025406680b501e204ac50a40b5819a03c405a8ec9012a00e40098647027615f42d58d01291e3f1c3da8bdb08663f4205ac095019a05ac07880b50afa169c09d8f1e816b28540ee88dd175d02c6066834b012a132c058864712c6130c01c801315161a7c2a485e90e7602d2078c6470d5e038e88e834a819b014432380950072004c3578de71f7a059477d904f045e04ec2be85ab0a3248cc2918bda812b014400986470d5e003c037809504e2362c10d84f70696379c03180cd0956414483180e3236e03a477d813b026e196c0878295051e05da074c1651f79038e8368fbd037e191c2d6867f20ce15f430c924d027640d47379357056a2a3a066c0950c8e1abc0378d8b09ee0d2c066801306e6038c2d686770afa193409d888d15de3bea071c00f012a191c357806f09ee0d2c01c8ecb01c6186414a86730cb6525c9b9830320d1038e00786af012a362c8db84c30c8e13dc00880cd043600e400986791ff6523c36980e30e0616ac33285490a020cac15d40e38c8e1abc32d82a306aa49e2066c09500260334a2780c1a7820d1a04ac013012a0304066d56d002103060078647012a004c0b1838b18e61c7a05acec9012f041c0014095801e415404b80c1019a2e4404a803900a201bc009845b016a16ac0de8606816b415400785d1040a01bc29586d910f61f0405a830c819b025432386af040e191c2e08081291e003c01c913681830254323800f02c64c8205ace290169025682a800f012a025e02c926c812b004401c88d1007241540088647001e058c028806f040a004c06080970b5a130c265844f2a6605e442b8094812f1c0c04b8b0e818301bc29581cb0b55025e32386af0e0a025c401409f98b214ec5fd4097a3e636d204ac46d2c0e258a040d1170bd5014601c80130c8e1ea42f5962d0b86014403f88f907f900e60098605098a16bc01c91ed229258b201cc01308561814262864719460b1404093c3119216bc2a38039012a16b438186af012e027c6f28a9d04ae09447ae8ff7000232bc0a8811702320aec9b7409f8026232426293c30c8e16bc2a380810c0a10ac65182c5012a025c04f813b143e34ca04fc01308561814262864719460b1404085af0a8e025454e869b04a220dc1608000812f379c7de816502763bea04ac00f00de18648f690671bce40d47de906d01e22244031808f091e06fc40487fd04a60ad400090510f220cbc95b403984e20bbc01c800f00de49348f689fe807304ec1388a1f1df23bd477d848f00422b3400d914f216a03a469980390971020600984c50b5e151c04082a10695020600984c50b5a15bc2d785470a564f0c30288c9085630142e6813b068e0d2c8bb93c107620204001808b012a1a6c7638f1b1e2a038c58889eb142a306c04f832729e50256007806f0c3247b47648d431e423c747758eff00c60ad4362408192f2288450f8aef0c8626da014c2fd1185004e01480130c8e) (ReplayFast.packedGroup 6 0x1cc432e40618b2a1c841e6806101861a845db83450aee1594b4187b702fe004461f40b58b2a15dc24f84a50d15008e05a85770b2a3a64a4d80bd01861294011851c817b526c2ca85770d42159411795728047165438f8023017902d67dd949b0186129401185950e3e15dc74c80b5017b073c3ac40b5a936030c252851c812b53c427d405d943e07ac9e840599fa23f1c2198d9080a706dc69a4051a9fe1a64374403986d21072004c3f50afa233c2a08059001100ae8dd83b8804b0f5c36494ff1ba64ebc35685c11ea2009401595d10cca439418d880080573e6489c84e521920664af340259ea20f5c36494ff1ba64ebc88186ad0c964ef47b28665079e0662009c6c71421001e357864700262f242bb80250c0a13148bc949b012a58cc2e0948f1772116401586a1000e1852015c0130aee00949d284c50d5e526c04a948f07e241544649633027618148f6805d0b8216b42c983350956517c3898bdf11d64cac1a492c4804b12ac00985770c8e00ac2b285950026191c2bb86af004a007c642906b2b7a44e2012c0130aee1abcade8013095615dc323802b0aca00e401285a5099602d42c990c90e264cac82a805300a2102ca73880680a32f441c8864700561abc5ee86bf00a102d68f78238816304ec40340518aca160c9e58bdd0e6a014416986790c9a1e6a029c02520aa004c2bb8647005612ac2b285a50e260c8c2874051972e2f74a108b4c804b004c2bb8647005612ac2b28593219200e42cb945f20aa00942d8919d0cfe46ac4758d172c66523c02e805307fa14241a382bc8073191c00980390aee236201cc0130aee1abcade8647002600ac01c9633120e4cc201cc647002600ac0128577012a3b2c2b2858300721b3461f8a9d18822f6c6228c270c4622a201cc647002615dc015945f012a3b2c2b285971222042c2d2803900a24c5c1d482fd0696418204ac0130aee191c2d685932355014601c8647002615dc015945f0986132c76580d50e26165c488810b072a06345704039802615dc32391031ba624cc2d280d48057136c1e74025a0aa004c2bb86af0c8e4f2c00780130aee191c01585e9093a4b242e186a5291e00e401286ed00de540c2b287f70b2646ac26284cb0b4a47bc2238722805700e4037800f0dae191c09d802b09ee040c1a58efb01d2379a015c00f00ba00e436b80130aee191c89c821d1f320ff401581f11946181426285ad29360cd446f91a90b2623ac5d980110696557a01cc00f0026565c26d80391b2e08bc09b818d017900e636b80390026003cacb84db26ee1abc3238bc906420fcc028859706ce0d440c6834f002200d418b81f10da901460098577180d00e65808012804b00e401280130c8e321405e8011001e565c9bb86d70d5e2f240c5818d069e00d40f88ae08073004c2bb88dc804b004c2bb8039098a08c401240398606009600782050d5e004c2bb81ad00de56f4b03962b0c72284a009c0390026191c04a80b1004a020402980510afa150c2d540518c8e025401280b1007258a471180c10d5e02040718111016a014400980cd0232039c094843f17ad04a66a0851f1a49039e2fc80e71d66057c696411997a210fc69685f91845030601c80950162191c01280812c52014c7118039012a02c432380250102014435780e30252014c08880b517a210fcb1481190bf217d406081591afd04a605a8129081a046601c80950162191c012808100a658a48d08119069904a601c80950162191c01280812c5246844fd81198afe4bf410e41118c8e009404080b1012a014401c86af019a22b422780e3a1ca054c0a086cd0c21038618e8152816b191c0128081016202540288039016a014c3da80cd1fa2380c0b28f1080a7191c35793ad24161b2c2a1866524f20c6c02940b58c8e00940408095016200e43578021016a4eb490586cb0a8619941e7805321ca0c6c18b40b58042025401291a10c8e02c401c8013019a22b48729629016a16bc2d593cd2206130c381857f0d4609bc188826b0cf102d604a80390c8e1ed406680b5115a03841e780250d5e1b8435580e30cda27ec1a6862301e3286409689b281c7009401c8647012a033445683cf255e191c01c80950f6a033405a80e10dc20d9cada40e180a23ecc0b28ddc819b02c401c80130a3254a205ac051012a191c01c87b5004a02c44568d391d7e3bc41e790e5016a054c74540b59d7e1abc36686ab063a3a2a012c0b12b8e025436b80510072004c35786a70d3e170c2e285c10bca43b416c92790dca539c8728057016a05449fc914b02a6035ca3093ff29d60c9433480cd0ff6038c07880031a723b5477e8ee901c20092078c9fb069a188c4d940e38b8e288407140cd819a038c1a68a211a0e05942e940e38006350c7648edf1d5a3bfc3978eea819b191c07185f9069a000c0668d2b1aca03c44de40e3875e038c1a68a01087e34b2071c5f50c4e3b9c21f89fa816b02c404a90ed0d5e1a9c01c869f24f2015c2e194e70b820b642f285c50dae01440098647089e02d40019489019a3504692851f184617e407140f18496038e7118d2c819b191c2e6843f02f6095c1288e231d9902d602885c100720b6405a80cd1b0e05646ab40cd82ca04e205ac5cd0072014404a86d70162179487685c329ce1abc353869f24f2015c22780b502ca056c21f88051e56))))) (q (q (q (ReplayFast.packedGroup 6 0x5149e39436826b04849058545150229940d68a9881ff1f4c15294b0807b014c056857d01fe26e422f803d09b6093a07fc0ad0afa03fc0908053224226b402084d5026742ac4b340ff915a02b6020912100a603fc05684f126fe20843e480f1271e2992015d12102a600ac6b940ad81e204ec4da85271d1e054c0aa8d73003602b207fc0410a622a42029c04100a614d46cc8a8081c344841b7857f01ea4eac8a8880680a7014cb2780e081cf3dfc8c18f1e81c301048908a6515220bdc3638149099e428441282210a49014e1b790b32242038407f81350266014c3d380e6826b2a5c10f8a4f04263d12073c13d2ba62a42029d20b153204cc07f80e70082448400f8053152204bc74781ad2d0e100c2388a8080a71e9c09a805282d306b40a1c2e7158104ce890811d241603fc1b79275005e006c018813324023db41bf91030d9211c40f190b4823b054c328811c81cf03fc89080e7028503868b7932b01c20d7a0a1c21f028a3d140a9811d8036047207fc36f24ea03fc10f8143018a03245f9857f0ea20b9405085a8828703fca52821f0286486440387a7268d03fe02091210afe4f5c07f816923660dbc93a87da81ff15fc9eb85070ea201040a4814306de448407f80f901fa0ee420a81b114920b9405041698292050c0a294371f42432c0ac80d482c724f488740d5843e3a3c76d8149028902d623b957c808301045494057a72651ca020d20b2242058c003804100ae52940a98889100d015e05a821e8083308c8908b5f00ae010486590db12e9010611690b32242058c02b89e30482035402081691b7205846a54169a02605e202bd1212166058c00380d500ae28ac63b812b041e05a202bd1212166058c02b800701aa201c039818b03f604ac1168a2929521fbc4e6418b82d200d4107818b16f608b47598ee502c23a1206ad16f2656054c00d80310fb1015e0b180d5111e015c7949467018e03244b840d5a2a203540b19121046e08e4238402b82a600ac00d9466847300c40a98806846f08bc2144235841e08c61058b0a82d734ac76d816b1d61086e095812f13b505a67588edb02c23a0a0aec42522764fca06acbd11846188c0b1912100f203540fd822d02d247d4042890d049a105c06382430cc6059c0ae8f2c82d30484890821b048200bc0a98168843736e40b38d7e83f704ac4ee40d597a203548fa890d082e10ba06acbd100f2308c0b190b32242086c09d8d3f0a762dac11680d51a5a422c0fd8ccc84372f4461186232242086c1188ad904160c3400387c52a122dea118c57d22422dfc11a830d0f8a2114a3c8230846b15f4890820f046303445bd421b8afa308c08282f717a2188c03c822d28fa001c01a4207a3ea4f1c28a4163a416058c6114035841e00d20b1c57f02c5078e06380c909920bc46404163a74a17cc0f1820703c6007c04185f3006600b45e8913b1caa250c0b14207803e020c890803304822f441b786ad040e58ec26c942904b5081e00f80830b02102c0fbc00707f5078e2f98bd1084a15fc1b7963b01da4bf420583fb2b42014a0d6c149081a14d43958f7523063c3209bd4a5268d04161b69308816b454402787648133001c39b403584162c8a007c00f000e13d2007c537184a190429e800f0a5601bc2b183df03c6138a007c53d001e14ac05a8034801f003c4ab81050a5600d437a855d0a6e253c61285b5026e0f7c21e809918461ad43358c28826f34d409082c71525003e2ae81050a5600d42b7806f09ea003c97482050242451418687c9110a45fc36d86b90d6e2d7c4a78c290cd6308a082c105000e1962082c105192631c42978c56820b01bc1fb84ef0ae220a201ac0350a6e118a036c79d057100d601a806d0a7e2f62036c0350dea04dc2da806d018226c2036c0230a5601bc36b810500d904de01a80070f7900d6011856f0a5601bc01a86b9035a1ac49bb92f309b652c4090805b07be0fbc1fa807b07521f5434f813703ee026403d8205228a2d8ca8e80e883ef01ec102806f186e1bd414241378dea30ec0f58099026e10f464e41ad835a001c30741ad804606b201ac0230a5600d400383c5035b1bd403d81ad113608142da89b0806b1ac49bb92f309b652c402d83df07de0fd403d82a5006a1f540fb86b318421bd40f58099026e10f463e41fd858a24c2020c0411e5907c64168451088608d469b415b9e6236140ad8ebc83d30f9c50141e58dee46fc3e4945683c704843cb41e180de1b6a091c5b30246083c30e939483a71734107821f2015072e098820f061a09a415b87c6816b061c05a41bf825628220dec3b30e7906ee00386e30d42374a0dcc39f269906de3778cfc832b1ab482740598e2e01620c9c645096d062ea4f893682ff1ac434740e1822e03820bdc57126d905e6039863a82ef166c0f441638856113209cc6d11b0104de3588264825b0dc41444129863622ea08cc0c505d50446003821e8217001c5ea4103800e1d32074c05f22fd039e32483691679038e39b8e4281b7523cb1987630796036a06ac7b71afe36e40b381611a5a46946a540cdac9a07fa061cf1d088a3c1a060c20500f502f610782d7091213f205ac3212961018621b8ebe807b4c3c2a1832280472eec7298595293602d403080230d9253acaae866f0ce6132c3ab81cf0a39008ea4d8023007a165426285491126) (ReplayFast.packedGroup 6 0x184a029c6c90d5a132ca6580dd0c62014a083c707236603fe1c58c3281e7000c9a6400d801a271a077c53b03d103ae2a1800281d30c3437a87c5108a2ffa073cc3301ce001c3a695131861039e07386d7000e1d3426280e906de4e1c2bf93c30b0e53842cc94af0c6d03a603d8205000e01bc00b8027228a2e12073c0e70206001c00886d100be0e64112839f0fa255acb3785bf01d259fc64386b7230e17b432c40e980be09fa073c0110dae0d2c0e440e19ba61a6425340b3845a188c0ce820f04bd02c6097952c8143399c1e382771fc9024eb34813a8123287c02f805c811f36f470185fb1c29005e64b94af071e4f046c186d106ce4c8417e9225002e04646db408d800e080c0238c388117001c289408986d215ec0c3818517d659a2040c64308f5002e4ad8081001601bc04492f08103020400389968103002c03780810113217443e809281030284058895912aa002c04683a500221b4c03780910116023c35785c12c6608ec17e8081090a40e41488e7a8103191c2e08081291e58cc357800b011a0e9400886d300de0224048808f05fa0f4427081b303e640e2058c091011e543c4b240a1800e02c44ac80a110f6216c005808d074a0044048808f132e16e41cc837d0c7902c6005808d074a3a7c008408d801602c4003806f011a02ccaa0891a811b002c03780e701622494013808d01d203844d340e7800e002c49280e7004e246c35d80b103c1039e07380b281c31e3407040b3801602c4074805f000e2494059899c81cf083c109800b016203a449288f316b22332070c4ed12b1035602f809281671e34007921312b102c6492800710f6002c4aa8027001601bc058885b25e212244158908816307d400540a1801601bc049c00f0dbd0236a3c930525e1002e070800b0126001c48180a1011a022c0ee812b033e1dfc87d94b30619002e003800b0426082c471400b8142023404581dd0256002a050c0a10126001c2db409392c2024c2b786ad2b79024e4b086ad11f6046c046809101261dfc3bd90fb220e039c4b080d50d9202cc35680a1117a25ac098938f06d224641cd87532bb20e64ab682fd02724a3c38e80b125060662049c0b301420234045809301d622f40e1896a81270284049808d011622ac0e1892681d70284046808b01d607740d140eb916a04bc95585311171039e950855509aa25a206ac0d50142232c049892d0166264c04680910116261c26a81dd0de5035607380b30122023c06a8861106203bc00380eb0ae653944aa40eb8166254206ac961016603ac077800701a903be0468091131a4bbc4bf40d5811a024404792f12a1e26244ac92a10d960352075c0b312c2028404680910116023c4198783000e256c978950f131225642b986cb034a374c9e840e78142039c417885f118a4bc400388be81cf02cc05088bd011a024497788b881c3024c49240d7abb21564ab640d59ba625b2059c9610d5a03aa050c0a112c102c636689be81430dac0504093812602c4059808d011622bc4a685cf038502ce04980030a8604ec046808b116a449448994bd0ae6251a058c36f014323ec59e4093816623ec4d192f110c20284485809302fe25ca050d2f110c61ecc32088ed0116023c14340938126231c046808b0f02070a049c0b1014215fc1b78389070e586432482ed0d3a03bc49d80ab2786024c33d40b19216268c05880b3800e2662058c08b011e4bc49728814814346cc05c82d306de022404680910116023c48588ed04160a040f787ad0d260bd4883835f199a583c0c082bf131e1f0c9a2855680a7172c35540418fc217642228786805f332c3824003805e000c2be80b3037500be001857d0d5a0dbc283802f01462512017c0030afa42cc35681bd193e0dbc35690b3000615f43a881bd07724f5c0504003805e15fc89090b30082014c1b780b301da141c00186ad01c2553488e81bd0b16028c0879347027a085c123402f8166000c8599121027602c48b7932b02a605541268053005e006c01890e501ae031406c8703047a453c86483b9000e19448c8858f081626ac4fd816a81a32f8c6b58b54816302cc0688417016103462d8813b100e15dc38180b3010a22dc2d783b9071647da059d3cd22f202cc2bb951b1b4a168c8fb80f3216a007c920846a816745e46d2951b0b4611d2056c24b2cbd014ea0385aa807b04ec015d15112f5000e02080ad000614d4540920f0a8a014c015803d01660104001853504da2a02059c46f0f7e2a6454b85b3152a1bbc10c403d815a014c07f92f2805744845324003815a01048908003024200ac266850502662992015c053000602b40158545111202cc2be82e10fdd00ae05680b300a615f406886e2800702cc1b6803d00a600ac01e80ad0256201c76291510006041c27140b3807a02b402980412242039c059813502560354905854514da2a040ae950a826b44840208053015a00f407380b3029204ac74740b3acba054c6b980b30a21039e056805300824484090918313c621cc09a817902923d140738a81241605a2073c9e310e6460c0a48f45026a483c0a191830292278c90782411e9e08bc09080e70bf217dc7ba89491f0105e68908041015a014c1178135024229245358145061a1f144228179241e29b40c983df279a11c40f190ca82f344840298041015a460c4f18873026a)) (q (ReplayFast.packedGroup 6 0x6c51690dd02ca32d2017c6b101261ab437d8dc1005e0d1c02f8ce3012e075462d409781323372017c6b10df61abc37e8cf5076e017c0e7802f02d659a2049c0db0d5a1bec35786fd0d620a3410f809713a6024c65591eb007a25ec50f8cc48127337c35683470df61bf4358816501a233140e6814d0125036e35686af01b60a344e940e38df6107c4ea820081b70a3437d86af043e25f417484bf11d62754697406b85e203ec06286ad069633844c0816500d60cec4a940d18d5e1ac40b2815f197e04dc66b406b80d6336204cc6fb0dfa1be40af8159196a436c51640978d5e1ab410f810c805f1bec35786fd0d5a1ac437c813b005d01ae4978cac80bb274c662402f80ba00ba012c0ff004a000c06d854317a2041435693cb0ade04b489280d11502038c04b402580d6009407f86cb1ba602645e88a8101c615e439a80db81fe04140ca4099820a03fc0ca89f880d72a0401280e32b9a01ac01287c7103e03fc3658dd3174a4ed45e8406b804a01ac540812b01c60c3406d809928d9038e0828205041e51dc5ea40db8f8a1f043d887dd02120612012c02501fe04b40828b9f01b62f8c071837306f22d540ca8a0103ba042c57e93fd02ea0264316410b825a036c5f180ff020a0654500806b0eda042a071c12d173e041407f80e3032a2802071c12d01b62f8c03581dd0756001c07187dc82070bdc18487c10339036e01280ff025a150c2be80db0d9a2f445aa82f706f20b3a06dcdd301fd00960968103004a041407f80db10dd009609680250207040c604402597a221bc07f86cd020a51dc9de920b040a374c1ef852b004a2fa409784cf012900960118024833b0de43e69380825b001c5ea8a810c3a04b403587370935066637b87c910a61f349c78379062a05648b141938dea2ffc107943a825b04b40c2c56f01fe1ab4ade8af2825b2a0407f800717aa52b442487c9041a0c343d987e30c3a15bc0829495245a0dac09689e7017a05943ae412d8ade041407f949502122e5a082c7010dfe03fc0828184819b1b2438095b105fa0e6406641058b9a21bc0828b97032603fc579821317b218fc356806b0332193c5eb920b0a5622cc4fb812d025651b20ccc70117b2064c579821316062d3417e8a8105ae066434388a306e60d74131852d0b39066616b87010c7e26a418383730f8a5a8c1ae410581fe000c29586ff0d5a001c0828bd5129622cc04bc12d01fe150c04b41938e0203fc37f9308830b4c1c5ea412d81fe150c39a40ff97b6001c5ea80ff12ad044600780468157000c35682ed0c920db440140298052062c06a887b02220e7c64b81132996001c2bf8371025a362c14b828d01ba015405584208223044402f8841000e008cb3781852caa214a0c2cc7521860614a3c411180be001c01182ff0222588c42941118cb2122458240158b7a16eca268014805301ec088818b044a19240c5839f0226532c64b8023122e0374682865f00f64da41cc8028830b19642b895a28227067436486d10316001c0898b8d0332083c53741138d2e362c36486d10316008c3678c3f000e0614b048ff1032655fc3df95f114762264089419d8d921b440c586cf187e001c0c280232c123fc44e9837703331b24368818b0046516c0c985791701064e00380230d921b443678193187e3fc45ba8c5f02fe2aaa0c9c6d1031705a400841858b6616e464c417f88e61bc409140a19cce02841398e6a82f314e40804169800e05a20b5d4a503e905a6243836d05420a5cad984a52366132c49f408f8c4e023a0b1c0030a990576aed834080cb017c03241558ade48b465b41438426014a09ed285201104e617b938f12ce1efc2c187cb0f3e1c7a09ac6b90a5104563698cc9070a04549904133843e01ea032c9c30d021a348b6400b80160192033c00b00cd04660058726817f002c05f401580160052087c00b0e5103fe46d805f01fe21ec06a40ff908251e4244861715fe04bc1b48beb17c9032e5e081dd145d01f62cc8a1680a7191423f40418b9a1c1c073842b00a6032c10f807d2b46010203ec7d1275a043c18f9694808304d455c8053026a295432280cb02661c1c932893922a644bc073811905a610ac36485cd0d5a16cc07f931d14d221241cf87b31a2e0a0c131854f00fa010420084df060104d609987070196014c93280e7023204d449c842b0272074a09ac70701ce10ac2a741338d92440c295870701ce04f430d81330196014cad1813510921f240a18047061a04ac4f7414380a6568c38380e7027a186c09985cd043e3fac215854f2016103455782d7164104f6099813d0196014c2e68bc5165a084c10f8ab905ae3faa09ec70701ce0464099c6c922064f2432f85a50cf903fe3228213272a55da065c0530e0e039c21586c90b9a000c10f95a30266046407f80cb018a03641c98a8b03aa48f409e922b25123aa209ec42b1272402c09cd00d116e10e46d34135a8f2323459794ad157503fe383813509960bc407f922a826b0e2c7b9816282671c1c07f87d0823318a430d8ab8820f073c0e894ea80a7014c3838107275e0464073411b992e0d0208cc42b0b9a0d0408c87d1063e043a08cc64908561b242a7842b0cfe374c45b87e4821f1b249e4865f1b95014e0ec87070b9a039c5fb94eb275e041c1a08c9706320c7c1cf842b0d921ab402984a10cbe) (q (ReplayFast.packedGroup 6 0xb7a035cc55295a2a8a031c00b061a04bca218b6c80c3002441f8849213221643e48307061a0bd40978c5506d64ca462b4051801600242bf802f0426191401e85430082145c0058543241600240798b870d4216cc3ad921d02420f7cb3b830c80830144abe402f80c22c8401e8061005e2b6c1bc82f7001600242bf82cf2702150c3e690a1162d00be0038061007a1c1c00586cd165653fc10f802514aa01e4ad1800b001215fc3d7802f01b6368c2a18b16807b002c6198041001e025c003803d001630cc020800f074a336c005403d801630cc02086c901ce314c097853b18da556c09c402f882e0c2c042400f800e00ac004800f1b162caa007c00b000e2adc13886cd0012003c452836b05fa00f40178dd30cb100be10582d7098e4292007c02b001609c400480cd209d002e0048c3100d630cc0738029000e1e9c01780630d6e187c03a898b170a2cac06a839f10f6220443c87c110a2208c64485b9192e003c2ad859918da160c06e840d05e627a420884d701be1804a3781350ca607b41838211001501d6031806b01ce30c430f8009186600a43d38f8d1611018e004806b186630c4014895d005e01ac6198007170a3a7c643402f9862018c017406b80c630c40088c3100d60b74618806b00be018c0038bc3001e079c55b406b80d60186015806080d730c40038b2b01aa21ec420805f0b9a568ca3c810480c7001c01580090afe56f42438c3080c3362c00440518f7e426485592d8802f0f9c012400980c2009400b805100c601ec102800901f628c49bd80d480c7014403580510136005a028ca0d002e07ac06a887b0f8204ac060830c802f01840128c31002e0142030c0611862018c09582330a7e026406881dd2aa629448cd86dd03f25364157887b10f2220c17c82fb0efa1f04411876b038a11f40b9816d0bc601d403b81c7033e05f43b987770eea1d7c08787d7017e052c20383830b1251ba068c01700d90266015853f00c604ac04c857d002e07ac31280d510f6220c420877d0f82122430b876b024a3c5c10a80a503ba56f457540a588fa05cc0b6807701a2043c1f186f5034e068405281c10f761d12068c7490ee621dc0cf81c102f9027e01595bc8137001c04d409980c61644030842b002e02645e3809f0a1631640ee80b10ece296a04cc02b00c61644119853f005230cc37592d52aa621ec102803b013218942eb84892b7a2c5a04cc53f00c607e404c409b9b2a314a04cc0d100be040404d406380c228dc119853f0dba21ec40c8099044e286c9ce869300c613ea04cc9b9005615f40308a37002e27bc29f862b03ce56f44e7406387ce01aa030c06300d601840318a270a6a10ac04c840f1466103430d89b900f2083c09e8e0281330184905406380c6005c0704063827604ac030842b013201e4031853b18250266003813b025601842158aa3156e14ec1f383fb1e09018e69f804b0106021449a8633003603147504061802e14ac2a1806100c607745d28a790103036c036c0071785018e2a1852b1372286c06d806a80c3150c113852b00c2311c03680b10ece05cc03c8aae80c3150c295806100c601e403a8077044e005c53c89b907ba2a8c9bf8f4101624df4267881710421a4417c82fb0ece1f74412878302da1c940a3817d0ee61de43ba810f1076101c1f083c92bc612542c680bf06f60eaa030c5430276089c694842b082e1ce476480611d85005e040809901fe005c06a887b0f8201ec102830705ea0d9c99081f31f3209ba082cb2f05ba322207fd1250131005e00b8081895e026200bca3701322cc407f8c3f2642005c648826318662af4040820b10ba43ecae640ff84ce0266003809901f707ac5c2806f0411026604c8c3081c7232401240d193be2b9c5b640998006150c02e80250a5602645bc8a27188e0bdc00384ff07ce31b204cc09900060174012852b01a2001c5c28a6901b7083c0f440d1800e034204cc0030a860174012852b14362db42c8814927221f1c04c8aa281a304bc26795491ad61f1c6be881f0c41026e0038c5281331dac2994097800e2e12035c007146101762a38002809f001c63640398c8200e201ecc2b0c8a2c22017c30f002100ae084806b0d5e1bf437c802b009e087c94c81f310d500ae01781210056036c35686b1143e01ac356915127560d2a017c06b0df61bf4358803d0df200bc37e80e3054e00ac35786ad00b900ae35880290c9a025c2c180990136209c0158aee8137036c356805f068d026604c806b0df61bf43589285013601ea04cc0d101b600ac07f8cd10d5e1ac404c802b01fe1bec37e86f914590346035846901a100ae358806b0df61bf401540e3a2a201aa04bc06b0df616b494485aa80d703ec08280e30d5e1ac41fd8025012e01aa084c02f0df219e2082c4c501a103fe358813a81b7034406d80d10d5a1ac42b68cf081f7034435686b10ad9038e06886ad0d62036c2b68cb281b71ab435884c50fd90346017855e813327843aa409389b24322017c093005e1abc35688b7196a01bc146821f13a632aa049c6b1005e1abc1fd8092812f114c2248d02812700bc01286ad0d621fb42a4806b99fe112c685402f805e1bf434e8fe2805f024c017806f19e900be017809300d61ab434b869d0dfa0d2c1a383b100be338c04b833d239e038c4df40978df61bf437c81510676) (ReplayFast.packedGroup 6 0x41e107806e820b01ac23f41018c920db40168f8705da0a84ad995890986132c165819101b90196032800881130224004400f801e30e2020c00f00810236007808c81ff003c0aa40cb801e032a07dc00f0c6903e60078c3e81ef003c4e940ef801e210a073c00f196d038e0078c6e81b7003c50f40d7801e265206ac00f2c7d03460078962819f003c60d40c7801e2d9a060c00f162102ae0078c26814f003c5d7409d801e257a049c00f1429022e0078c448103003c5ca407d801e31aa03dc00f148d01be0078a9c80d7003c04540658aee027a02fc61b004900ae36883992ad616fc3e882fd06d24fec003809f251e035c015818e80a3003c620403b89b60022019c2fd00a100a6b4882410f6e3aaa007c007001e017c099400f8052003c0198c3a801f192402f8033007628e4037917f00ca31742ba8369001e0bf405f84c080cb017c01d80e30c9200cc51c806f02f2062201dc06f22fe21ec3e0805f06d2027c5f5856f007608140078065061a5604098958c80bf01bc035917f0afe027c02f8033090e2eac3d28b0a80d700cc61d802982d200a403587a703161b5c1a5822880d7001c0c586d1073e325ca65807b043e395c32480dd122e1e8202fc007152e00ce02f83750065017e4ab806b00be035443d884100fa0814a3c8c1880d701ac03ec033013201ea035c20501aa21ec097861680c34fd4004403382221734099402d8afe0302010d41d0011006626d87ab296236bc1d48bf8801b4f342a3802500c201f4010809d0032008403e93cd00d616642cd80610a8e150c006923d246e491c019801f07aa55349d786c9043a5744016860d0102443a016c025089e096c1bf81f102b50066010807d00d601849e68547004a027400c802d246d00660fe806b0b36166406e80f7004201f49e680610a8e00942a1800d013a48f491b80330062007caa680190356024c10e95d0804301ac2cc859b279a151c4d2802103fa345a010d3cd0a8e012c03e8061004a003494280a70042020c9e3801b003206ac0cb89c8814f4f342a387388043029c0108443085a39e48058279208d00860638021086e39d413c9004814f029c05584312082400c13c8e728157412480682791cf9029e73b904504f2401a049c21f0276029c9e880f1067218a48068da7088a4012035c06b0d921c7c03093af2b6a0ec4049406b976e1b2438f8061279a151c012806b00fa027445b80938d0a16b203ed3cd0a8e150c0fb406b8d9257949d7831900d501869e686c90b4a2edc33994152ada56d2010d00104f239c200cc023020e3a84232818e801b4f340068547250a001c2a1800d0032169c030807d0a8e0fec010407d86e24d4a010c0190b4a151c2a1802500424f4403e861b27920d3203ec54302761b242d2871f275e45bc22740218a8604ec00685470032169403e80250042350c78384331e21008600c85a50d921c7c5db84a5004202ac26580e680fb2edc2a784572466180cb4b84d88033151c00c854f07ae48c4953800d0a8e00642a783d7012500662a18547004a001c3f2400d80fa0bbc9e6807d0d9200342d0871f29961bfc38182b303fa0e7406e400d8032033c06c8599001a16b200cc547004a150c0688019005a269486483fd013a16943398bb681a307f406e893929c1030e04e802480fb1b24061829d01a2036c03e8bb723b2178406186c9053a036c03e871f073a03e203ec0230b3601f206dd3cd01b6030c4c840db8186034403a80230a8e020c06180d1278e03144fa801b031e1b2438094152bb256d2063d043086e40fa061c0ef2162000c06d86ff0e060a7c2f080c30236031c07c85990b5d031e2f080db0dfe1c0c14f80ef2416000c85880c3018e03ec9b886c903fe0d0207dc1770b5d03e606e89232cf9030e36480f90b461c7c5db84a507420d02053c0c304fa029c69e40c38186350a079c547004a007c91b809c81b7036c077c547004a012c2a185e10d92001c05594cb0c920fec408871b013a169407c871f01cf0e84ada40df82321fc206dc5e10b5616642cd85b101f2037400186c90371034637f88d2819b2354004402b80560c02060c02b2c3102fe0158bc8816700ac18b409b805622ca04cc02b1b15025e0158380810300ac7b540778056413a03ac02b258d01b6015949680d700ac93d406380564972030c02b0531014601586aa808304ec50f83491df100f63638520804f0bf408a4011aaea25ba007c011090e00ac2b4802705b5002e00381708013001c020800f1786003c0208a79001e010401e802500f200245a2800b068202cc9d68bc48083002c001852b0012150c5b08c13183e0bdc097814921421d9c020816e809f140c0124009801644940044041807a1e3c0124009801e29e401e802500f201045e2800b001215fc0278543040e2ef429a840d1bfe48f472a87b8809f003c53c803d004a2e9429d80808083003c036803d001e0094005920b14f214ac06d80e1174900f600585472166002c2a3800302b900be3758198801f00bc0078097001201042c0802f007a002c17b83790a860b3c0274041805e003c01e8007012e314c097810318d900be015800b001200bc505920a805f0144005802f0426191401e80610082151c01280ef2cf23152020c03d005e191410980090afe002c02880610dd6010403187c90dee01ac07780252bb6)))) (q (q (ReplayFast.packedGroup 6 0xb6024801d02760204695807b1b4d0046004801d00c60cfc001852b028a004408f89aa803b00240408063067e01241b7805d005a15fc07a80ed00f2001c1fd821f00d6355400e8145029200d2035c00900c600b4003821f00ba020403c806b06de15fc076833f01ea005c11a8b63184205246a4406b801200b4003801100c6087c024805d07f60dbc2bf80ed067e03d403f808100f201ac695954d0b1502060048063000e020454b836f067e012402e81010afe047407683fb06fe087c5278213003902060048063067e01245488a6509e235ac549401180920042031c00900ce0174031407da3ea4a2404280831dde3bd4064801f021a108c778406380c6012403f813b010d018e0048007009201f41fd93ad06de0edc1de9275116e0b0c17880810afe018c9e14081a47a128c027407d80ba0022015c0ad005501ee069800727a101be89d804680d701ac754406da01a368405f900280d7007405f80cb1b3901260758008808f01246ee8049008e4172002c12f01620012033d3ad0011014633a806c808f03e482d402f82c6002200cd20b0013001c004400f80f20982004c051001e01ac03780090032004c033802f01c6003c0a180470dd6046a035c01300ce00bc060405191920144033c101002601ac003807f01ee002404586eb0229018617d806680a301842bf836b00a10186030800701ee006406d806b00f651b2030c013005d014697f800880930124077810b1bc101260898de6808301046ed810720a5010608681051bb900be0328041005e0bf45e6826300c205d4003800f00a2190406a809900320da4138808b014e1bdc3f382ad0f06206c32a865717d60274049801901b6033c0bd81a1034a51b402481db03be225a017c007001e014432080d5013200641ba802f0b6a190437b87e700fa1f2497180a880c301440208007001e026400c93fd015d00be00c80fb01ae00bc030407da9fa020203dc01301a9018603d807c80a7412c084904c808f084c02986890bbd00fe69e8f19014a3c7201ecd3d1e3a03bc785403b80264a3200ecf9f1b36057c7a140098012004c04540098afe003c04c836b008e14ac01e8037007600743548009007e58f4aa681ae803b00dc2bf836b2b5e007469881b0807b031c04c800f008e1bac3228213015600f4067857128da13cc0f2403d8132011c46480a2807700ec030803f262e00f4afd40c78132030205cd3870ff102be2da86410dda1f9c0639693015502a643380c680df034c03740879df602a4777913b1de203bc0858d331dea03f404340a981a2032c77a8e551de101ee098807a80ff02a403f80af020202a403f80f1000e4f440698339043e4f441fd9005002e06fa057c05d01b502a60909387024a03cc05c80a90996130c3ed40a986de04849d5812501e60ef405c9387015e02a44879108815f0dbc09093ab005a15fc0d78125015e03240e88013083103ce174857f06de06bc47b85070a560bc4003802d2756454494580af013603cc00741258afe0dbc2d680630afe16b426184cb270e1f6c05c407f824203ac003800f024a01fc295809a80ff15f428a85b10b5601fc6538806824b04ac0758092823704ac03d41199eb205647db4115803251b2005c4c5001603ac0704113820e419a088c54914461b92087c42b082500962048024821b10b4012410b886e0092084c4330049041e21c8024820b111401240f988a20092077c43f0049039e21d802480f301e401240dd8c460092069c629004903462218024819710c401240bf88960092059c53b004902962298024814714d40124091881a0092026c54b0b3d00262b38008807f15ac004403d8b26002201bc187001100ce2bb800880471c04011402786d60242011c6ff0145006637a856f01ce02fc077854b26ee136c04980230da60bf4019933107b6003c5998019031a4fe4012852b016600dc01e8027014e00fc1b99194804f02fc011856f013e009a01fc12b03ba0eac3ee87df10821df43e087692d164bac0928f170baa029201ec0bf01ce008c07784db012604ac02882fd2662003c0839566804701bc04980c705ee02ac01180ef0ade00fc1a393910e6604ac0a487bf014e3a243e58367045e278c9c0803d06e61e242028f3f009a09246a840bf800e039c46480f9001e008c05f864f00a102fe01280f900461af405f86f5018202ac241820d00dd02fe2b7809e804703bc011808a816f1b349449102811b001c5d5405980b20092015cd2b04a23b32009c0230012003405584d500260304003800f00a216d4377802b243602dc063402b97de0034003800f00260304109802b0126044c00680d10026001c0078b1b013602342958d788057003401180cf00a219040db800880270034003800f00a216d401180090dde026404980ab06ea033c009802b018d0246182836280830104048864900ee0da4164958907f219fa048c041000e003c04f8101073a0e5c069826300a233a432694b710be228405380c72a86022a020c64906d202fc5f58077000e040408480dd072e075c1a1800901de003c0828091008204ec0658eb881bb0424177864906d201dc1648101074611e417e80dd127619241b480bf001201dc0778007001e0414003800f0cee198407c861d00dd041637781048213001c1b4839d02120a5c48b4109a9962fac0894105820a) (q (ReplayFast.packedGroup 6 0x9401986eb007e187401c82ff17fe126c41f81932132216417a802706d64ca460c40398056009401c8641183100e60158025006600fc5ff883f2132216400d8039183100fe0158025152100ce0158025007e187401980c50b9a026400982ff163e048c05e8b77019e010e06d8078807f00ac0098aac8067004c0194025825e00940218029002601fc01f4043841e03a201fc03f0c3a083c30b85b300862e4c1f283e926fa0c343e3881f26fe13e42698c29113a2134017870b0bfa17fc24c80690456037c0874043908e212440f87c922e500fe30e85b3002e09a2012c029003604bc03f80250dea024c02f801728e6211c40f803f0d2613ea012c02900262a7c01a80db025e00bc35e85b300be005c0599445103a205c4228851213217742fe85ff042a009491a80610e19010601788671ffd00fe00b84fb007e48d201dc02f045a0de4aa18313113e1a4424b40098012235a019c02b001a2892002c57503ba0012013c02b0016009a018c0bf1d9100be3278a9b0036024c03c864d0c9e00bc00d85f3012600ec06e80070086380c0478091006200cc9b88c79017a2f34592403b810a22dc20b803a805f00bc32780a8805f0104039809101ba17cc3268079005e010c7019289116e19f2021ce55084e1ed433e864901cd010604980350be6038201fc6f509d613a402b8308806b0c3c00d400182520002019c31f000100c618d80008053033c00d4027801a272a00ec0970185006e00e800080170004009801b001609c409d80f5000e036c10f802701022a7c05986eb006215d40ee80291d6209ec13c92dc806326ec4d58017114e0252014c57503ba0eb405887dc804f00041388007043e03d406d801b001604ec16b8079004626ac106896f03ba02cca95919280473b3c45b8d2a803f00fc000401b8002002c0628271003a006c0578575012602cc00380eb01e653ca00dc001001600741058093061a1f1c40f80c5016601cc26793b5012a005c00380ac801703bc0058a2101e20b5c138800701ae4f4419c807900f6529c80b400b869a001c07882d704e24f4419c861d295a053c4244001809200cc06880070002054ca5281170036019cb4491bb23060934011932b003e004c0438871153e002cb06812b135a0de4057400b80ce001c828805300161002011c00100ce007c000824d008d007e2128427006203640ab400180ce008c0198043003e009c10d834d01a200a4000822d01e100a6025908b04462194050829d12f1009e0198043003e04ec068807d004700cc02180bb003f15fc01980d100d600cc02180d1004601dc00f8111008200a4038401f8066034400f8035009e009c1b5857f00264f0c01081af095a0744026401f86d601dc01180330afe010c06885a50cea007c028805300aa1924b2d8873267a2d6a02ac01306d601dc2bf81af036a0604055933b059a0154495405380a6376200fd233003e553479b40518066034402c80791aa237946e78ddd074e147c03940418066010c068811100dd009e019804301a25534013803301a21462011c023008200d2011c0230066004c54f85a501ca3d7438480770cde182a020c023002600cc02180d101724b14b2d954d1072016c013c04100ce1092011c0130066010c031801306d601dc0198043004e2a7c02886491eba008c9628183006e06a41ac93470b0a0284529403d811601d401e8043027615fc9e38519000e03b409b806d046a2a5c1098a4e80eb00d407a8074811b031400b80b48007000c0464009816e002207ac0030d3103ce001888681df000c1ec40eda5fa0022075c00311d1039e001912e81c7000c38840e180062d2206dd4ff0011035ea8d800881ab000c41e40d18a8e0022067c6cd0011032e36580088193000c4f940c7800629ea062c003174903060018bac816b000c5d540af800626ba056c00313e102ae00183a28153000c53f40a780062d1a052c00314f9028e0018aec813b000c5e54093abb6002201ec03d011700d401fc00302ba002201ecf1d007a022c776803f1e0602fc45b8d3c807f00f40458eed000e230401f804307f500f6785803d01ce032c78c91491e05022e0458f03017e1ce469e408b87fe4b9a041c00d1439020600689b480ff14ac03ad103001101ce0018ba680d70dac07640638afe16b4013c00306d6176c593857f03ae2714031802706ae59a2031c0030bb60dac19b405d80262a7a021c543001100d600480351bc205040214035801200d42a393c70106021477a801b018a054408c404982820022021cfb700e6059466791831de900d600490650dce00d477a91831eb205847db403582ce3eda019d0b3001100ae00180e1001100760018340801b0024006802b155a0024001801d001a00ac5bb8c11174a001c0218c1518ca048c0bf825d0c7e135458f803300e900b60018043001100ae01580030e662e92015cb5d003b2a440038c1500060024aed8ba503ba3044095820f014601e4885830c8023001c5524003801201740808007010208d40048011043e012400e813b0102000c015807b01a202fc69592891db100ae10f8049003a04ec03f8ede80230024031821f0092007409d833f0006004401a9149116200ac76f821b27a202d44bc402b801200b40318049003a04ec040833f00f600ac12c91891d9d00d6024801d02760204769807b2009) (ReplayFast.packedGroup 4 0x192400180cb005a19dc17e80090cc20072001c02b018a005c00080a50192034c0e540018006026401a802b001603140008025000e02b40538131019e04ec06d80dd005602341fd8f06801700ac00380290016000c012809927a201fc015864901060da403280ff0f2a560451c400b80560034000802900fe010c0024001800600942f9801100ba001c063800b14d6033c03f812f013226ec2ba81dd06d20bf400080b10ece1f740b696c10755002e00388e1018e00bc1389543160622743e095f1271e26ec0228127011200542688040800700ac0128003001e001c0058a56801f00ac0018025000e004c041800f16762744051801b01ba00ec56e80cf00fe01e4002401b8262001c051801316762c8c081809315b9003e015800b000700ac012800300ba006c0678013000e2cec60a809d027e04bc16b830d0f8a1e8c06d80dd001d000e0128003000e2a5a001c0070036009c0978003004e00e41b980cf00fe00fc18687c7103e00ca01fc025046100e601786bd03361c3444e889f0f82213c0978309061a1a4412a95248007009c01786bd00060dcc00380eb025e3fb2001c007004a03ac0138003014e04bc18687c7103e033c03f80339eee0332001c02f004a0bdc1168b3f0005004601580250021009e012802b000e3052012c02b0b9a))) (q (ReplayFast.packedGroup 3 0x12001c005013200040978ac100f2000c10f8b3504160b5c01193c7001a003c6cd40118056596a007c02b19d9003601590e2801700ac60b400980563052002c02b000a0fec001813b0016003400b802b001a04c4004400b805600141fd802b141200ac09d8017025e3c1c06989b2800b283c015813b27a2020c002802b02764f441fd80030013077475e4005800602cc0ee80310009000e001800101ae0302001c02b016a031400b8009001e004406a800b00060064077803d0b4e027a008c0b50136003e01580e2801300ac06280b3005612cc1fd80b5018a005c04d80d50012002e01580c501d603bca794009816a) (q (ReplayFast.packedGroup 1 0x6005966f0026000c64d80010ae23ff461040018002001400c852b01360022005c0990009000e00080190a560032000c001001602cc001800d8136) (ReplayFast.packedGroup 0 0x1f000e0014001800b000200d45b1836b004200dc17e80112b5d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35341 : (runProg 6 (evenMask 217) (s35341,get4 s35341 0) p35341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7539,(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z4997,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z5696,Z1762,Z1762⟩,⟨Z2637,Z6866,Z2637,Z2637⟩⟩,⟨⟨(R Z190 u84 84),Z3862,Z7823,(R Z190 u84 84)⟩,⟨(R Z1097 u30 30),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5810 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2938 57),(R Z7038 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4230,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1277 121),Z5256,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,Z6618,Z2164,Z2164⟩,⟨(R u126 Z3208 126),Z7145,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4608 u107 107) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1578,(R Z5479 u107 107),Z1578,Z1578⟩,⟨(R u126 Z2393 126),(R Z6782 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z7289,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3715,(R Z7592 u28 28),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R Z5017 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1813 u107 107),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2675,Z6889,Z2675,Z2675⟩⟩,⟨⟨Z268,Z3884,Z268,Z268⟩,⟨Z1125,(R (R Z5148 u84 84) u107 107),Z1125,Z1125⟩,⟨(R u71 Z2010 71),(R Z5871 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z7060,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4423,Z440,Z440⟩,⟨Z1373,(R Z5277 u107 107),Z1373,Z1373⟩,⟨Z2209,Z6727,Z2209,Z2209⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7170 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z675 u30 30),Z4704,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1598,(R Z5594 u117 117),Z1598,Z1598⟩,⟨(R u112 Z2481 112),Z6801,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3509,(R Z7407 u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7707,(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z5050,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1829,(R (R (R Z5748 u38 38) u102 102) u117 117),Z1829,Z1829⟩,⟨(R u62 Z2777 62),Z6920,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4100,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5178 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2062 120),Z6103,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3031 57),(R Z7076 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4508,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5312,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2279 112),Z6745,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3357,Z7206,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z4919 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5623 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6818,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7461 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3808,(R Z7755 u28 28),Z88⟩,⟨(R Z996 u28 28),(R Z5089 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1853,Z5778,Z1853,Z1853⟩,⟨(R u120 Z2857 120),(R Z6942 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4165 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),Z5220,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2126 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,Z7096,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4547 u38 38) u102 102),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5456 u38 38) u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2336,(R Z6762 u116 116),Z2336,Z2336⟩,⟨Z3427,(R Z7256 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z775 12),Z4960,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1714,Z5666,Z1714,Z1714⟩,⟨(R Z2586 u58 58),(R Z6843 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3617,(R Z7499 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7548,(R u1 Z7 1)⟩,⟨(R u26 Z873 26),(R (R Z5002 u38 38) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1768,Z5701,Z1768,Z1768⟩,⟨Z2656,(R Z6872 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z194,Z3868,(R Z7844 u116 116),Z194⟩,⟨(R Z1102 u30 30),(R Z5132 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,(R Z5824 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2942 57),(R Z7043 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4239 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5260 u38 38) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2177,(R Z6682 u116 116),Z2177,Z2177⟩,⟨Z3231,Z7152,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z637 93),Z4627,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1582 93),(R Z5484 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2418,(R Z6787 u80 80),Z2418,Z2418⟩,⟨Z3471,(R (R Z7297 u28 28) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7596 u28 28),(R u65 Z28 65)⟩,⟨Z917,(R Z5023 u107 107),Z917,Z917⟩,⟨(R Z1817 u107 107),(R (R (R Z5724 u38 38) u102 102) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2682,Z6893,Z2682,Z2682⟩⟩,⟨⟨Z284,Z4055,Z284,Z284⟩,⟨Z1129,(R (R Z5153 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5962,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z7064,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z451 12),(R Z4436 u107 107),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1377,(R Z5284 u107 107),Z1377,Z1377⟩,⟨Z2214,(R Z6733 u80 80),Z2214,Z2214⟩,⟨Z3321,Z7185,Z3321,Z3321⟩⟩,⟨⟨Z683,Z4732,Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5600 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 Z2501 112) u128 128),Z6806,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3524,(R Z7419 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R Z7725 u116 116),(R u1 Z45 1)⟩,⟨Z973,(R Z5058 u84 84),Z973,Z973⟩,⟨Z1833,(R Z5755 u107 107),Z1833,Z1833⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6925,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4116,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5185 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2075 120),Z6118,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3045 121),(R (R Z7080 u80 80) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4516 u38 38) u102 102),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5438,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6750,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4926 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1680,Z5638,Z1680,Z1680⟩,⟨(R u121 Z2548 121),Z6825,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7468 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5094 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1862,(R Z5785 u117 117),Z1862,Z1862⟩,⟨Z2868,Z6976,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4176 u84 84) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),(R Z5238 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2141,Z6370,Z2141,Z2141⟩,⟨(R (R Z3123 u116 116) u128 128),Z7111,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4555 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5463 u38 38) u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2345 u125 125),Z6766,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3434,Z7265,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4980 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,Z5671,Z1732,Z1732⟩,⟨(R Z2607 u116 116),(R Z6847 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R Z7578 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z881 26),(R (R Z5007 u38 38) u102 102),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1782,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1782,Z1782⟩,⟨(R Z2661 u116 116),(R Z6879 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5833 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z7050,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R Z5266 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2186,Z6715,Z2186,Z2186⟩,⟨Z3237,(R Z7156 u116 116),Z3237,Z3237⟩⟩,⟨⟨Z652,Z4644,Z652,Z652⟩,⟨Z1588,Z5502,Z1588,Z1588⟩,⟨Z2427,(R (R Z6791 u80 80) u116 116),Z2427,Z2427⟩,⟨Z3495,(R Z7302 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7633 u28 28),(R u65 Z32 65)⟩,⟨Z940,Z5030,Z940,Z940⟩,⟨Z1821,(R (R Z5730 u38 38) u102 102),Z1821,Z1821⟩,⟨(R Z2692 u56 56),Z6897,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4080 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z6010,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7068 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z459 26),Z4474,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1387,Z5290,Z1387,Z1387⟩,⟨(R u12 Z2246 12),Z6737,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3328,(R Z7194 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z702 u80 80),(R Z4909 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1637,(R (R Z5607 u38 38) u102 102),Z1637,Z1637⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6810,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨Z3531,(R (R Z7444 u28 28) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R (R Z7739 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z980,(R Z5063 u84 84),Z980,Z980⟩,⟨Z1837,(R Z5760 u107 107),Z1837,Z1837⟩,⟨Z2837,(R Z6933 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z327 71),(R Z4140 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6154,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R Z7085 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4523 u38 38) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1479 93),(R Z5445 u107 107),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2310,(R Z6754 u28 28),Z2310,Z2310⟩,⟨Z3382,Z7244,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4931,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,Z6832,Z2570,Z2570⟩,⟨Z3579,(R (R Z7472 u80 80) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,Z7797,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5101 u84 84),Z1076,Z1076⟩,⟨(R Z1868 u116 116),(R (R Z5792 u107 107) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2908 120),Z7009,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4186 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1228 120),Z5245,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2149,(R Z6554 u28 28),Z2149,Z2149⟩,⟨(R u62 Z3181 62),(R Z7130 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4576 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u126 Z1546 126),Z5468,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2354 62),Z6772,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,(R Z7270 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),Z4985,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R (R Z5676 u107 107) u117 117),Z1741,Z1741⟩,⟨(R Z2612 u116 116),Z6857,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3644,(R Z7525 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R Z7588 u28 28),(R u65 Z20 65)⟩,⟨Z897,(R Z5012 u107 107),Z897,Z897⟩,⟨Z1790,(R (R (R Z5713 u38 38) u102 102) u117 117),Z1790,Z1790⟩,⟨Z2668,Z6885,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R Z5858 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z7055,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4339,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,Z5271,Z1368,Z1368⟩,⟨Z2196,Z6719,Z2196,Z2196⟩,⟨Z3257,Z7163,Z3257,Z3257⟩⟩,⟨⟨Z661,Z4687,Z661,Z661⟩,⟨(R u93 Z1592 93),Z5588,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u112 Z2435 112),(R Z6796 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3503,Z7367,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7676 u116 116),(R u1 Z36 1)⟩,⟨Z958,(R Z5043 u117 117),Z958,Z958⟩,⟨Z1825,(R (R Z5741 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2741,(R Z6902 u80 80),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z312 7),(R Z4087 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R Z5167 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6031,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3021 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4490,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨Z2256,Z6741,Z2256,Z2256⟩,⟨Z3341,(R (R Z7200 u80 80) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4913 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5615,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2518 57),Z6814,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R (R Z7449 u28 28) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R (R Z7746 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z989,(R Z5068 u84 84),Z989,Z989⟩,⟨Z1846,Z5766,Z1846,Z1846⟩,⟨(R Z2848 u56 56),(R Z6938 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4148 u38 38) u84 84) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1194,(R Z5213 u107 107),Z1194,Z1194⟩,⟨Z2105,(R Z6194 u28 28),Z2105,Z2105⟩,⟨(R (R Z3092 u58 58) u64 64),Z7090,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4535 u38 38) u102 102),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u93 Z1487 93),Z5452,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2325,Z6758,Z2325,Z2325⟩,⟨Z3388,(R Z7252 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4955 u38 38) u102 102),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1703 65),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u58 58),(R Z6839 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3613,Z7490,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3858,Z7808,(R u12 Z161 12)⟩,⟨Z1088,(R Z5119 u84 84),Z1088,Z1088⟩,⟨(R Z1893 u38 38),(R (R Z5803 u107 107) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7020 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4210 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5250,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2159 u58 58),Z6602,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3204 126),(R Z7134 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z621,(R Z4600 u107 107),Z621,Z621⟩,⟨Z1560,(R Z5473 u107 107),Z1560,Z1560⟩,⟨(R u126 Z2380 126),Z6776,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3449,(R Z7276 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z849 65),Z4992,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R Z5683 u117 117),Z1758,Z1758⟩,⟨Z2623,(R Z6861 u116 116),Z2623,Z2623⟩,⟨Z3651,(R (R Z7529 u28 28) u116 116),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,Z7541,(R u1 Z4 1)⟩,⟨Z859,(R Z4998 u117 117),Z859,Z859⟩,⟨(R Z1763 u102 102),Z5697,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,(R Z6867 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3863,(R Z7825 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),(R Z5128 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5812 u107 107) u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2939 57),Z7039,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4231,Z387,Z387⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5257,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2166,(R Z6622 u116 116),Z2166,Z2166⟩,⟨(R u126 Z3209 126),Z7147,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4614 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1579 u29 29),(R Z5480 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2401,(R (R Z6783 u28 28) u80 80),Z2401,Z2401⟩,⟨Z3458,(R Z7293 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7593 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5019,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,(R (R (R Z5720 u38 38) u102 102) u107 107),Z1814,Z1814⟩,⟨Z2676,Z6890,Z2676,Z2676⟩⟩,⟨⟨(R Z269 u38 38),Z3886,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1126,(R Z5149 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2012 71),Z5883,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z7061,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4426 u38 38) u102 102),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1374,(R Z5279 u107 107),Z1374,Z1374⟩,⟨Z2210,Z6728,Z2210,Z2210⟩,⟨(R Z3263 u125 125),Z7175,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4715 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1604,Z5596,Z1604,Z1604⟩,⟨(R u112 Z2482 112),Z6802,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3512,(R (R Z7409 u80 80) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R Z7710 u116 116),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z5052 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1830,(R (R (R Z5749 u38 38) u102 102) u117 117),Z1830,Z1830⟩,⟨(R u62 Z2781 62),(R Z6922 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4104,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6107,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u57 Z3032 57),(R Z7077 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4510,Z493,Z493⟩,⟨(R (R Z1442 u84 84) u90 90),Z5433,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 Z2280 112),(R Z6746 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3359,Z7207,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R Z4920 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5626,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6819 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7463 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5090 u84 84),Z1023,Z1023⟩,⟨Z1855,(R Z5779 u117 117),Z1855,Z1855⟩,⟨(R u120 Z2858 120),(R Z6949 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4167 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u56 56),Z5221,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2128 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7097 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4548 u38 38) u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5458 u38 38) u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2339,Z6763,Z2339,Z2339⟩,⟨Z3428,Z7258,Z3428,Z3428⟩⟩,⟨⟨(R Z782 u48 48),Z4961,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1715,Z5667,Z1715,Z1715⟩,⟨Z2592,(R Z6844 u28 28),Z2592,Z2592⟩,⟨Z3619,(R Z7502 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z7550 u116 116),(R u1 Z12 1)⟩,⟨(R u26 Z875 26),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1770,(R Z5703 u117 117),Z1770,Z1770⟩,⟨Z2657,Z6874,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5133 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5827,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),Z7046,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5262 u38 38) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2180,(R Z6694 u116 116),Z2180,Z2180⟩,⟨(R Z3232 u64 64),Z7153,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4628,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1583 93),Z5486,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2423 u48 48),(R Z6788 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3472,(R Z7298 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7608,(R u65 Z29 65)⟩,⟨Z921,(R Z5024 u107 107),Z921,Z921⟩,⟨Z1818,(R (R Z5726 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2686,Z6894,Z2686,Z2686⟩⟩,⟨⟨Z287,Z4071,Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5974,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7065,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4464,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1378,Z5286,Z1378,Z1378⟩,⟨Z2242,Z6734,Z2242,Z2242⟩,⟨Z3323,(R Z7188 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z699 u80 80),(R Z4904 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5602 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6807,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3525,(R (R Z7421 u80 80) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R Z7733 u28 28),(R u65 Z62 65)⟩,⟨Z974,(R Z5060 u84 84),Z974,Z974⟩,⟨Z1834,(R Z5756 u107 107),Z1834,Z1834⟩,⟨(R u126 Z2816 126),Z6927,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4119,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5186 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z6130 u28 28),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z3046 121),(R Z7081 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R (R (R Z4518 u38 38) u102 102) u107 107),Z519,Z519⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5439 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,⟨Z3376,(R Z7217 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5642,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6826,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,(R Z7469 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R Z7765 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),(R Z5096 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1865 u116 116),Z5788,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2869,(R Z6982 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z340 7),(R Z4182 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5239,Z1222,Z1222⟩,⟨Z2143,(R Z6410 u28 28),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7116 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),Z4559,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5464 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2346 u125 125),Z6767,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3437,Z7267,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z823 1),Z4981,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u38 38),(R Z5672 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2608 u116 116),Z6850,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3635,(R Z7520 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,Z7581,(R u1 Z17 1)⟩,⟨(R u26 Z882 26),(R (R (R Z5008 u38 38) u102 102) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1787,(R (R Z5709 u38 38) u102 102),Z1787,Z1787⟩,⟨(R Z2662 u116 116),(R Z6881 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R Z5834 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z7051 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4331,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5267 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2187,(R Z6716 u80 80),Z2187,Z2187⟩,⟨Z3254,Z7159,Z3254,Z3254⟩⟩,⟨⟨Z653,Z4647,Z653,Z653⟩,⟨Z1589,(R Z5504 u117 117),Z1589,Z1589⟩,⟨(R u112 Z2429 112),Z6793,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3498,(R Z7303 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R Z7648 u28 28),(R u65 Z33 65)⟩,⟨Z942,Z5031,Z942,Z942⟩,⟨Z1822,(R (R Z5731 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2729,Z6898,Z2729,Z2729⟩⟩,⟨⟨(R Z298 u102 102),Z4082,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨Z3018,(R Z7069 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z473,(R Z4478 u107 107),Z473,Z473⟩,⟨Z1388,Z5291,Z1388,Z1388⟩,⟨Z2250,(R Z6738 u28 28),Z2250,Z2250⟩,⟨Z3333,(R Z7195 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z703,(R (R (R Z4910 u38 38) u84 84) u102 102),Z703,Z703⟩,⟨Z1643,(R Z5608 u107 107),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z6811,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R (R Z7446 u28 28) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R Z7741 u28 28),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5064 u84 84) u107 107),Z982,Z982⟩,⟨Z1838,Z5762,Z1838,Z1838⟩,⟨Z2838,(R Z6934 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),(R Z4141 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨(R u57 Z2093 57),Z6158,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z7087,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4524 u38 38) u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1481 93),Z5448,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2318,Z6755,Z2318,Z2318⟩,⟨Z3384,(R Z7248 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),Z4932,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R (R Z5655 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2572,Z6835,Z2572,Z2572⟩,⟨Z3606,(R Z7476 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z141,Z3837,Z7798,Z141⟩,⟨Z1077,(R Z5115 u84 84),Z1077,Z1077⟩,⟨(R Z1869 u116 116),(R Z5794 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 Z2914 120),Z7011,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4187 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R (R Z5247 u38 38) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,(R Z6559 u28 28),Z2151,Z2151⟩,⟨(R u62 Z3182 62),(R Z7131 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4583,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1553,(R Z5469 u117 117),Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z6773,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,Z7273,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),Z4986,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R Z5678 u107 107),Z1746,Z1746⟩,⟨Z2613,Z6858,Z2613,Z2613⟩,⟨Z3645,(R Z7526 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z7589 u28 28),(R u65 Z21 65)⟩,⟨Z909,Z5013,Z909,Z909⟩,⟨Z1791,(R (R Z5715 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2669,(R Z6886 u80 80),Z2669,Z2669⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1121,(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R Z5859 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z7056,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4347,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5273 u117 117),Z1369,Z1369⟩,⟨Z2198,Z6720,Z2198,Z2198⟩,⟨(R (R Z3258 u125 125) u128 128),Z7164,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z663,Z4688,Z663,Z663⟩,⟨(R u93 Z1594 93),(R Z5589 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u112 Z2437 112),Z6798,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3505,(R Z7398 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R Z7691 u28 28),(R u1 Z38 1)⟩,⟨Z961,Z5045,Z961,Z961⟩,⟨Z1826,(R (R Z5742 u38 38) u102 102),Z1826,Z1826⟩,⟨Z2744,Z6913,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z315 7),(R Z4088 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6062 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3022 57),(R Z7073 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4494,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1392,Z5302,Z1392,Z1392⟩,⟨(R u12 Z2257 12),Z6742,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4915 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5616,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2521 57),Z6815,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,(R (R Z7450 u28 28) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R Z7749 u28 28),(R u65 Z70 65)⟩,⟨(R Z991 u28 28),(R (R Z5069 u84 84) u117 117),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1848,Z5774,Z1848,Z1848⟩,⟨(R Z2850 u56 56),(R Z6939 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4150 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,Z5214,Z1196,Z1196⟩,⟨(R u121 Z2115 121),(R Z6195 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7091,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u93 Z1490 93),Z5453,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2330,Z6759,Z2330,Z2330⟩,⟨Z3390,(R Z7253 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z761,Z4956,Z761,Z761⟩,⟨(R u65 Z1704 65),(R (R Z5661 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2582 u58 58),(R Z6840 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3614,(R Z7491 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z164,Z3859,(R Z7810 u116 116),Z164⟩,⟨Z1089,(R Z5121 u84 84),Z1089,Z1089⟩,⟨(R Z1894 u38 38),(R Z5806 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7025 u116 116),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4211 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5252,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2160 u58 58),Z6606,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4602 u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1562,(R Z5475 u107 107),Z1562,Z1562⟩,⟨(R u126 Z2384 126),(R Z6777 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,Z7283,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z851 65),(R Z4993 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u102 102),Z5685,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2632,Z6863,Z2632,Z2632⟩,⟨Z3656,(R Z7530 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7544 u116 116),(R u1 Z5 1)⟩,⟨Z864,Z5000,Z864,Z864⟩,⟨(R Z1764 u102 102),(R Z5698 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2652,Z6868,Z2652,Z2652⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3864,(R Z7828 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1100 u30 30),(R (R Z5129 u84 84) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5816 u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4232,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5258 u38 38) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2169,Z6626,Z2169,Z2169⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7148,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z632,(R Z4616 u107 107),Z632,Z632⟩,⟨(R u93 Z1580 93),Z5482,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2413,(R Z6785 u80 80),Z2413,Z2413⟩,⟨Z3469,(R Z7294 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7594 u28 28),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),Z5020,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1815 u107 107),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2680,(R Z6891 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z270 u38 38),(R Z4050 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1127,(R Z5151 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2013 71),Z5958,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z7062,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4427 u38 38) u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1375,(R (R Z5281 u107 107) u117 117),Z1375,Z1375⟩,⟨Z2212,Z6731,Z2212,Z2212⟩,⟨Z3318,Z7179,Z3318,Z3318⟩⟩,⟨⟨(R Z677 u30 30),(R Z4716 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1606,(R (R Z5598 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u112 Z2485 112),Z6803,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3515,(R Z7412 u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7713,(R u1 Z43 1)⟩,⟨Z969,(R Z5053 u117 117),Z969,Z969⟩,⟨Z1831,(R (R Z5752 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z6923,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4107 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5181 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6114,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z3033 57),(R Z7078 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4514 u38 38) u102 102),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5435,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2282,Z6748,Z2282,Z2282⟩,⟨Z3372,Z7211,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z4922,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),Z5627,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6822,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7465 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R Z7759 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u29 29),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1857,Z5782,Z1857,Z1857⟩,⟨(R u120 Z2859 120),(R Z6961 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4168 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5235,Z1210,Z1210⟩,⟨(R Z2131 u107 107),(R Z6362 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7103,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4551 u38 38) u102 102),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5460 u38 38) u102 102) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2342 u125 125),(R Z6764 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩,⟨⟨Z811,Z4964,Z811,Z811⟩,⟨Z1720,(R Z5668 u117 117),Z1720,Z1720⟩,⟨Z2596,(R Z6845 u28 28),Z2596,Z2596⟩,⟨Z3620,(R Z7512 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7559 u116 116),(R u1 Z13 1)⟩,⟨Z877,(R (R Z5004 u38 38) u102 102),Z877,Z877⟩,⟨Z1773,(R Z5704 u117 117),Z1773,Z1773⟩,⟨Z2658,(R Z6876 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5136 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5828 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),Z7048,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5263 u38 38) u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2183,Z6713,Z2183,Z2183⟩,⟨(R Z3233 u64 64),Z7154,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4635 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1585,Z5497,Z1585,Z1585⟩,⟨(R Z2425 u48 48),(R Z6789 u80 80),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3475,(R Z7299 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7614,(R u65 Z30 65)⟩,⟨Z926,(R (R Z5025 u107 107) u117 117),Z926,Z926⟩,⟨Z1819,(R (R Z5727 u38 38) u102 102),Z1819,Z1819⟩,⟨(R Z2689 u56 56),Z6895,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),Z4074,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5156 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R Z5990 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7066 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4467,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1379,Z5287,Z1379,Z1379⟩,⟨Z2244,Z6735,Z2244,Z2244⟩,⟨Z3325,(R Z7189 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z700 u80 80),(R Z4906 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5603 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R Z6808 u28 28),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨Z3527,(R Z7440 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R Z7734 u28 28),(R u65 Z63 65)⟩,⟨Z976,(R Z5061 u84 84),Z976,Z976⟩,⟨Z1835,(R (R Z5757 u107 107) u117 117),Z1835,Z1835⟩,⟨Z2825,Z6928,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4123 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7082,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,(R (R (R Z4519 u38 38) u102 102) u107 107),Z531,Z531⟩,⟨(R u93 Z1475 93),(R (R Z5443 u38 38) u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2296,Z6752,Z2296,Z2296⟩,⟨Z3378,Z7218,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),(R Z4928 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5652,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6827 u116 116),Z2560,Z2560⟩,⟨Z3574,(R Z7470 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5097 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1866,(R Z5790 u107 107),Z1866,Z1866⟩,⟨(R Z2877 u117 117),(R Z6995 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4183 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),Z5241,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2145,Z6462,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7123,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4567,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u126 Z1541 126),Z5465,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2347 u125 125),Z6768,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3439,Z7268,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z825 1),(R Z4982 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1735 u38 38),(R Z5674 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2610 u116 116),Z6853,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3641,(R Z7522 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7584,(R u1 Z18 1)⟩,⟨(R u26 Z884 26),(R (R Z5010 u38 38) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1788,(R (R Z5711 u38 38) u102 102),Z1788,Z1788⟩,⟨(R Z2663 u116 116),(R Z6883 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1113,Z1113⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7053 u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5268 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2188,Z6717,Z2188,Z2188⟩,⟨Z3255,Z7160,Z3255,Z3255⟩⟩,⟨⟨Z654,Z4676,Z654,Z654⟩,⟨(R u93 Z1590 93),Z5508,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 Z2430 112),Z6794,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3500,(R Z7322 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R (R Z7650 u28 28) u116 116),(R u65 Z34 65)⟩,⟨Z943,(R Z5032 u117 117),Z943,Z943⟩,⟨Z1823,(R (R Z5738 u38 38) u102 102),Z1823,Z1823⟩,⟨Z2735,(R Z6899 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),Z4083,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5164 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6022 u116 116),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3019 57),(R Z7070 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,(R Z4480 u107 107),Z484,Z484⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨(R u12 Z2251 12),Z6739,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3337,(R Z7198 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z704 u80 80),(R Z4911 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1654 u128 128),Z5611,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2512 57),Z6812,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R (R Z7447 u28 28) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R Z7743 u28 28),(R u65 Z67 65)⟩,⟨Z983,(R Z5065 u84 84),Z983,Z983⟩,⟨Z1844,Z5763,Z1844,Z1844⟩,⟨Z2839,(R (R Z6936 u28 28) u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z329 71),(R Z4142 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,(R (R Z5211 u38 38) u102 102),Z1184,Z1184⟩,⟨(R u57 Z2095 57),(R Z6162 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u107 107),Z7088,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4531 u38 38) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2320,Z6756,Z2320,Z2320⟩,⟨Z3385,(R Z7250 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z4933 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R (R Z5657 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6836,Z2576,Z2576⟩,⟨Z3609,(R (R Z7484 u80 80) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3841,Z7799,(R u12 Z156 12)⟩,⟨Z1079,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1079,Z1079⟩,⟨(R Z1870 u116 116),(R Z5795 u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2920 120),(R Z7014 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4188 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z5248,Z1235,Z1235⟩,⟨Z2154,(R (R Z6562 u28 28) u116 116),Z2154,Z2154⟩,⟨(R u62 Z3191 62),(R Z7132 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,(R Z4590 u107 107),Z599,Z599⟩,⟨Z1558,Z5471,Z1558,Z1558⟩,⟨(R u62 Z2367 62),Z6774,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,Z7274,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),Z4989,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1752,(R Z5679 u107 107),Z1752,Z1752⟩,⟨Z2619,Z6859,Z2619,Z2619⟩,⟨Z3647,(R Z7527 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R Z7590 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5015,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1794,(R (R Z5716 u38 38) u102 102),Z1794,Z1794⟩,⟨Z2670,Z6887,Z2670,Z2670⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨Z1123,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1123,Z1123⟩,⟨(R u7 Z1997 7),(R Z5865 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z7058 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z5275,Z1370,Z1370⟩,⟨Z2204,Z6724,Z2204,Z2204⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7165 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z667,Z4691,Z667,Z667⟩,⟨(R u93 Z1595 93),Z5592,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2443,Z6799,Z2443,Z2443⟩,⟨Z3506,(R (R Z7401 u28 28) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7695 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z5046,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,(R (R (R Z5743 u38 38) u102 102) u117 117),Z1827,Z1827⟩,⟨Z2745,Z6918,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z316 7),Z4091,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5170 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6070,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3029 57),(R Z7074 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4499 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1393,(R Z5308 u117 117),Z1393,Z1393⟩,⟨(R u12 Z2258 12),Z6743,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4916 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5617 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2522 57),(R Z6816 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3551,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R (R Z7752 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R Z992 u28 28),(R Z5071 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1849,(R Z5775 u117 117),Z1849,Z1849⟩,⟨Z2851,(R Z6940 u80 80),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4154 u84 84) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,Z5216,Z1203,Z1203⟩,⟨(R u121 Z2117 121),(R Z6226 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7092,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5454 u38 38) u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2332,Z6760,Z2332,Z2332⟩,⟨Z3424,(R Z7254 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u12 Z770 12),(R Z4957 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1706,(R (R Z5662 u38 38) u102 102),Z1706,Z1706⟩,⟨(R Z2584 u58 58),(R Z6841 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3615,Z7494,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3860,(R Z7813 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1092,(R Z5122 u84 84),Z1092,Z1092⟩,⟨Z1897,(R (R Z5807 u107 107) u117 117),Z1897,Z1897⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7029 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4212 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5253,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2161 u58 58),Z6610,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3206 126),Z7138,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4604 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1563,(R Z5476 u107 107),Z1563,Z1563⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6779 u80 80),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3452,(R Z7285 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z853 65),Z4994,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u102 102),Z5693,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2634,Z6864,Z2634,Z2634⟩,⟨Z3661,Z7532,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,Z7547,(R u1 Z6 1)⟩,⟨(R u26 Z869 26),Z5001,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1767,Z5700,Z1767,Z1767⟩,⟨Z2655,Z6871,Z2655,Z2655⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3866,(R Z7832 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1101 u30 30),(R Z5130 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1923 u117 117),Z5823,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),Z7042,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5259 u38 38) u102 102) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2173,Z6634,Z2173,Z2173⟩,⟨Z3211,(R Z7150 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z635 93),(R Z4619 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),Z5483,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2415,(R Z6786 u80 80),Z2415,Z2415⟩,⟨Z3470,(R Z7295 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R (R Z7595 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5021 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),(R (R (R Z5723 u38 38) u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2681,Z6892,Z2681,Z2681⟩⟩,⟨⟨(R Z271 u38 38),(R Z4052 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1128,(R Z5152 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2016 71),Z5959,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z7063,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4431,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1376,(R Z5283 u107 107),Z1376,Z1376⟩,⟨Z2213,Z6732,Z2213,Z2213⟩,⟨Z3319,Z7184,Z3319,Z3319⟩⟩,⟨⟨(R Z678 u30 30),(R Z4719 u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1614,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1614,Z1614⟩,⟨(R u112 Z2491 112),(R Z6804 u116 116),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3519,(R (R Z7413 u28 28) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R Z7716 u116 116),(R u1 Z44 1)⟩,⟨Z971,Z5056,Z971,Z971⟩,⟨Z1832,(R Z5753 u107 107),Z1832,Z1832⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6924,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4115,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5182 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 Z2074 112),Z6115,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3034 57),(R Z7079 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4515 u38 38) u102 102),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5437,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2285 112),(R Z6749 u80 80),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3373,(R Z7213 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4925,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R (R Z7466 u80 80) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R (R Z7761 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5092 u84 84),Z1046,Z1046⟩,⟨Z1859,(R Z5784 u117 117),Z1859,Z1859⟩,⟨(R u120 Z2860 120),(R Z6972 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4172 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),(R (R Z5236 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,(R Z6363 u28 28),Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z7106,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4554 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5462 u38 38) u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2344 u125 125),Z6765,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3433,(R Z7263 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z814 1),Z4979,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z5670,Z1726,Z1726⟩,⟨Z2605,(R (R Z6846 u28 28) u116 116),Z2605,Z2605⟩,⟨Z3621,Z7515,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨(R u26 Z879 26),(R (R Z5006 u38 38) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1779,Z5707,Z1779,Z1779⟩,⟨(R Z2660 u116 116),Z6878,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R Z5137 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1986 7),Z5831,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z7049,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1341,Z1341⟩,⟨Z2185,Z6714,Z2185,Z2185⟩,⟨(R Z3234 u64 64),Z7155,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z647,Z4643,Z647,Z647⟩,⟨Z1586,Z5498,Z1586,Z1586⟩,⟨(R Z2426 u48 48),(R Z6790 u80 80),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3491,(R Z7300 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7623,(R u65 Z31 65)⟩,⟨Z938,(R Z5027 u107 107),Z938,Z938⟩,⟨Z1820,(R (R (R Z5728 u38 38) u102 102) u117 117),Z1820,Z1820⟩,⟨(R Z2691 u56 56),Z6896,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4079 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5998,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7067,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z4472 u38 38) u102 102),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1384,(R Z5288 u117 117),Z1384,Z1384⟩,⟨Z2245,Z6736,Z2245,Z2245⟩,⟨Z3326,(R (R Z7192 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z701 u80 80),(R Z4908 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1634,(R (R Z5606 u38 38) u102 102),Z1634,Z1634⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6809,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3530,(R (R Z7442 u80 80) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R Z7735 u28 28),(R u65 Z64 65)⟩,⟨Z977,(R (R (R Z5062 u38 38) u84 84) u102 102),Z977,Z977⟩,⟨Z1836,(R Z5759 u107 107),Z1836,Z1836⟩,⟨Z2836,(R Z6932 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),(R Z4124 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5189 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6142,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),Z7084,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4520 u38 38) u102 102) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1476 93),Z5444,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2300,Z6753,Z2300,Z2300⟩,⟨Z3380,Z7223,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),Z4929,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5653 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2567,(R Z6829 u28 28),Z2567,Z2567⟩,⟨Z3575,(R Z7471 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5100 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1867 u116 116),(R Z5791 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2907 120),(R (R Z6999 u28 28) u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4184 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),Z5242,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2147,(R Z6543 u28 28),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4570,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u126 Z1542 126),Z5467,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2348,Z6770,Z2348,Z2348⟩,⟨Z3441,Z7269,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z827 1),Z4983,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1740,(R Z5675 u107 107),Z1740,Z1740⟩,⟨Z2611,Z6856,Z2611,Z2611⟩,⟨Z3642,(R Z7523 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R Z7586 u116 116),(R u65 Z19 65)⟩,⟨Z887,(R (R Z5011 u38 38) u102 102),Z887,Z887⟩,⟨Z1789,(R (R Z5712 u38 38) u102 102),Z1789,Z1789⟩,⟨(R Z2664 u116 116),Z6884,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z7054,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4334 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),Z5269,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,Z6718,Z2194,Z2194⟩,⟨Z3256,(R Z7161 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z657,(R Z4679 u117 117),Z657,Z657⟩,⟨(R u93 Z1591 93),(R (R Z5587 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u112 Z2431 112),Z6795,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3501,(R (R Z7360 u28 28) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3753,(R Z7671 u116 116),Z35⟩,⟨Z954,Z5034,Z954,Z954⟩,⟨Z1824,(R (R (R Z5739 u38 38) u102 102) u117 117),Z1824,Z1824⟩,⟨Z2740,Z6900,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z309 7),Z4084,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6030,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),(R Z7071 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4482,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1390,(R Z5299 u117 117),Z1390,Z1390⟩,⟨(R u12 Z2252 12),Z6740,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3339,(R Z7199 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z705,(R (R Z4912 u84 84) u107 107),Z705,Z705⟩,⟨(R (R Z1655 u80 80) u128 128),Z5612,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2515 57),Z6813,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,(R (R Z7448 u28 28) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R Z7744 u28 28),(R u65 Z68 65)⟩,⟨Z986,(R Z5067 u84 84),Z986,Z986⟩,⟨Z1845,(R Z5764 u117 117),Z1845,Z1845⟩,⟨Z2840,(R Z6937 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z330 71),(R Z4144 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,Z5212,Z1193,Z1193⟩,⟨(R u57 Z2097 57),Z6178,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z7089,Z3071,Z3071⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4532 u38 38) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1485 93),(R Z5450 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2321,Z6757,Z2321,Z2321⟩,⟨Z3386,(R Z7251 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),Z4953,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R (R Z5658 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,(R Z6837 u116 116),Z2579,Z2579⟩,⟨Z3611,(R (R Z7488 u80 80) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3854,(R Z7801 u116 116),(R u12 Z159 12)⟩,⟨Z1082,(R Z5117 u84 84),Z1082,Z1082⟩,⟨Z1871,(R Z5802 u107 107),Z1871,Z1871⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7017,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4206,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5249 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2157 u58 58),Z6570,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7133 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4592 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1559,Z5472,Z1559,Z1559⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6775,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3447,Z7275,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4991 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5681,Z1754,Z1754⟩,⟨Z2620,Z6860,Z2620,Z2620⟩,⟨Z3649,(R Z7528 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R Z7591 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5016,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1797,(R (R (R Z5717 u38 38) u102 102) u107 107),Z1797,Z1797⟩,⟨Z2674,Z6888,Z2674,Z2674⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨Z1124,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1124,Z1124⟩,⟨(R u71 Z2007 71),Z5868,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z7059,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,Z4364,Z436,Z436⟩,⟨Z1372,Z5276,Z1372,Z1372⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7168 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4696 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1597,Z5593,Z1597,Z1597⟩,⟨(R Z2453 u107 107),Z6800,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3508,(R Z7403 u80 80),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,Z7705,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z5049,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1828,(R (R Z5745 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2772,Z6919,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z317 7),Z4099,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5171 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2061 112),Z6102,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3030 57),(R Z7075 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4506,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1427,(R Z5309 u117 117),Z1427,Z1427⟩,⟨(R u12 Z2262 12),Z6744,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3353,(R Z7205 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4917 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5619 u107 107),Z1659,Z1659⟩,⟨(R u57 Z2524 57),Z6817,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,(R (R Z7452 u28 28) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3806,(R Z7753 u28 28),Z87⟩,⟨(R Z994 u28 28),(R Z5072 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1851,Z5777,Z1851,Z1851⟩,⟨(R u120 Z2856 120),(R Z6941 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z334,(R Z4158 u84 84),Z334,Z334⟩,⟨(R Z1205 u56 56),(R Z5218 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),(R Z6294 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7093 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4545 u38 38) u102 102),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R (R Z5455 u38 38) u102 102) u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2334,Z6761,Z2334,Z2334⟩,⟨Z3425,(R (R Z7255 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z772,Z4958,Z772,Z772⟩,⟨Z1712,(R Z5663 u107 107),Z1712,Z1712⟩,⟨(R Z2585 u58 58),(R Z6842 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3616,Z7497,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3861,(R Z7821 u116 116),(R Z189 u76 76)⟩,⟨Z1095,(R (R Z5123 u84 84) u117 117),Z1095,Z1095⟩,⟨(R Z1919 u102 102),(R Z5809 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7037,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4218 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5254 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u58 58),Z6614,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3207 126),(R Z7143 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z626,(R (R Z4607 u107 107) u117 117),Z626,Z626⟩,⟨(R Z1574 u29 29),(R (R Z5477 u107 107) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6780 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3454,(R Z7288 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z854 65),Z4996,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u102 102),(R Z5694 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2635,Z6865,Z2635,Z2635⟩,⟨Z3663,Z7536,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35341 ok35341)
