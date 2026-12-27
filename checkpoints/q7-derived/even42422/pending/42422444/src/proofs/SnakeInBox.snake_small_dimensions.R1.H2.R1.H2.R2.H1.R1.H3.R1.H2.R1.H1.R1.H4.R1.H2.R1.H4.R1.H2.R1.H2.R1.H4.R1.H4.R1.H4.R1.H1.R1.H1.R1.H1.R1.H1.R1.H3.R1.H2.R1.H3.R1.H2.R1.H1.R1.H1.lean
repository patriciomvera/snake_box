import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s31849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1835019) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 14227783732) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1103489670241091596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 206716307161192) (lf 6125057697579801018376) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 13490004101) (lf 116561118724160) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 105565599039546) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103503964563554326) (lf 7449731143) (lf 7449731143)) (node (lf 3293463) (lf 675621313334919188) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 1026920777309929512) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1026937276695609416) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709958062240) (lf 137999715794980) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457353) (lf 891813892295540772) (lf 3457353) (lf 3457353))) (node (node (lf 837755303000948874) (lf 1008908582655574060) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 140200686117023) (lf 139654620758136) (lf 140200686117023) (lf 140200686117023)) (node (lf 1941677) (lf 1130511271360757822) (lf 1941677) (lf 1941677)) (node (lf 1278091) (lf 12348883024) (lf 1278091) (lf 1278091)))) (node (node (node (lf 1597573) (lf 15033524330) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 15033253940) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 1103466581033435156) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089087) (lf 792708306576998408) (lf 2089087) (lf 2089087))) (node (node (lf 6346382602072256233604) (lf 126458065551462) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 123157785264186) (lf 130304007577741) (lf 130304007577741)) (node (lf 116562394103954) (lf 1130512368456482842) (lf 116562394103954) (lf 116562394103954)) (node (lf 3162407) (lf 720658409120333846) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 116561654906920) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1144037464077221960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603338648727339076) (lf 137999850012710) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277151) (lf 909828290939273254) (lf 3277151) (lf 3277151))) (node (node (lf 6375612447) (lf 123159530799148) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421857) (lf 1130485978969063432) (lf 106115691421857) (lf 106115691421857)) (node (lf 1949932) (lf 134703328591940) (lf 1949932) (lf 1949932)) (node (lf 123156846141484) (lf 107759119499332) (lf 123156846141484) (lf 123156846141484)))) (node (node (node (lf 1409392645) (lf 10469851176) (lf 1409392645) (lf 1409392645)) (node (lf 126455045701766) (lf 8412580088802280210486) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333745161) (lf 134700107169812) (lf 57730333745161) (lf 57730333745161)) (node (lf 3285391) (lf 891787498379329544) (lf 3285391) (lf 3285391))) (node (node (lf 1695879) (lf 125354795417700) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 900825484362317888) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 138001058627616) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 972859988790345750) (lf 3522861) (lf 3522861))) (node (node (lf 10805764233) (lf 125351037157416) (lf 10805764233) (lf 10805764233)) (node (lf 1414162721943142426) (lf 17047388286) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 56631493189671) (lf 138000118448170) (lf 56631493189671) (lf 56631493189671)) (node (lf 3441003) (lf 101166479114282) (lf 3441003) (lf 3441003))) (node (node (lf 14966841503) (lf 1144037462198173740) (lf 14966841503) (lf 14966841503)) (node (lf 5570650179) (lf 1103489669972656136) (lf 5570650179) (lf 5570650179)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651)) (lf 12483354682))) (node (node (node (lf 1105927) (lf 1278004) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331913224) (lf 1144014369366655030) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 663627) (lf 1103475377260806166) (lf 663627) (lf 663627)) (node (lf 3293453) (lf 747674509326467084) (lf 3293453) (lf 3293453))) (node (node (lf 11879456909) (lf 105557411659816) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 125357211287616) (lf 3691421747) (lf 3691421747)) (node (lf 1576312102153994270) (lf 1103473179177041956) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3440955) (lf 7305703374689027883040) (lf 3440955) (lf 3440955))) (node (node (lf 828750302433935496) (lf 1144040757645852712) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823350956091) (lf 1035953265466703958) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273498665) (lf 1130534360165761072) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539321) (lf 104465953521726) (lf 3539321) (lf 3539321))) (node (node (lf 123708011454621) (lf 12482723892) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377215173) (lf 1130484879725854732) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121147479) (lf 828743704423596040) (lf 8121147479) (lf 8121147479)) (lf 116561655423048)))) (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 14227947572) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 1130514566540247052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905708437720) (lf 7305649318299359805448) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 106507) (lf 105563586117696) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 954873084648161338) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1130534358420930582) (lf 16040714443) (lf 16040714443)) (node (lf 3244315) (lf 891794095449096212) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 900822184887795752) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 123158724788296) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181475939) (lf 134701181108260) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 882795692287361060) (lf 3178833) (lf 3178833))) (node (node (lf 86322065875085) (lf 954868685662060588) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833759) (lf 1144040764222718054) (lf 140200551833759) (lf 140200551833759)) (node (lf 61030076833871) (lf 1103500668712976446) (lf 61030076833871) (lf 61030076833871)) (node (lf 105557411561483) (lf 891817185193279550) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 1204363) (lf 125351439925259) (lf 1204363) (lf 1204363)) (node (lf 56627600613411) (lf 1144039658134208564) (lf 56627600613411) (lf 56627600613411)) (node (lf 57730333745223) (lf 1103472078591655956) (lf 57730333745223) (lf 57730333745223)) (node (lf 1720444884563509310) (lf 891813890416492552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253969) (lf 1278038) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 12483117114) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098997070630109380) (lf 1130522264061280282) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3408169) (lf 765694405394120726) (lf 3408169) (lf 3408169))) (node (node (lf 10256777031044682629126) (lf 1026930672914726952) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 1035937872572366920) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 1130525563401519142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 101166210678822) (lf 3375461) (lf 3375461))) (node (node (lf 4228112407) (lf 11543429164) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 1130491476527284232) (lf 106115557171377) (lf 106115557171377)) (node (lf 1933488) (lf 1103500669249847366) (lf 1933488) (lf 1933488)) (node (lf 9060401204) (lf 972886378143219782) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 4630814725) (lf 837764099160358956) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 1008916279908171830) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 1130525562193559572) (lf 119310502125705) (lf 119310502125705)) (node (lf 3449251) (lf 909801896888844296) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 819749693805658152) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 8486403099391829803072) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930389) (lf 1103490771094913056) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260721) (lf 1071939182069088278) (lf 3260721) (lf 3260721))) (node (node (lf 14563860617) (lf 868392) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150619963546) (lf 136354475966584) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214755541699262988326) (lf 134701583761450) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342703) (lf 101166881767472) (lf 3342703) (lf 3342703))) (node (node (lf 158331889238032) (lf 9371972904725949218860) (lf 158331889238032) (lf 158331889238032)) (node (lf 14161584323) (lf 1103492968507588616) (lf 14161584323) (lf 14161584323)) (node (lf 2056403) (lf 16442523728) (lf 2056403) (lf 2056403)) (lf 1026922976333217799))) (node (node (node (lf 581639) (lf 139648446742580) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 136351656640566) (lf 58827831894059) (lf 58827831894059)) (node (lf 614413) (lf 138001058545686) (lf 614413) (lf 614413)) (node (lf 3260687) (lf 909828289194442764) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 15032811560) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 139650862661696) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862863) (lf 1130500274499485732) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 891800692518862880) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320429704) (lf 900814488306352172) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34638576148527) (lf 1835114) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500738633) (lf 134703463465030) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359103) (lf 107764488208452) (lf 3359103) (lf 3359103))) (node (node (lf 123708011454609) (lf 900825483422728244) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276696404162) (lf 1130488178260787212) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523800631) (lf 7969660047360073564168) (lf 8523800631) (lf 8523800631)) (lf 1026930675263766600)))) (node (node (node (node (lf 286739) (lf 16644137080) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 125351037157428) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 1130522263121756172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2089211) (lf 828753600028393480) (lf 2089211) (lf 2089211))) (node (node (lf 1155211) (lf 123158725361736) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8412616119798322495546) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 1103473178505953306) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3178785) (lf 972858889278717972) (lf 3178785) (lf 3178785))) (node (node (lf 10537312403) (lf 1144016568389681192) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1117002666804428872) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789603) (lf 1130496976098770982) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 891802893152731172) (lf 3342673) (lf 3342673))) (node (node (lf 846764701413228692) (lf 9150449846254446313516) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1144019871287656606) (lf 1144039658134257764) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13503516619794991923246) (lf 1130534361105285182) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 327691) (lf 909831583702794302) (lf 327691) (lf 327691)))) (node (node (node (lf 1597587) (lf 100066027552808) (lf 1597587) (lf 1597587)) (node (lf 30239724199971) (lf 102266795671606) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729796874309) (lf 1103475377126588436) (lf 57729796874309) (lf 57729796874309)) (node (lf 1148555360443547838) (lf 7305766411889671651336) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 81605370723245044590002182) (lf 15436316774) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1035951072080609338) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070629994644) (lf 1103472079396962336) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195179) (lf 999900282413105174) (lf 3195179) (lf 3195179))) (node (node (lf 12282159251) (lf 14227783720) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 15034122326) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 1130500274902138922) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539301) (lf 891803991053746214) (lf 3539301) (lf 3539301))) (node (node (lf 10805829783) (lf 125355869110316) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305118368) (lf 1130494775062216712) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 679987) (lf 138001997692998) (lf 679987) (lf 679987)) (node (lf 864791188308672523) (lf 999917871512141912) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 13221568645) (lf 1026915283510263852) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 9371846809433940754486) (lf 57727649128487) (lf 57727649128487)) (node (lf 118760746303624) (lf 1103466581167652886) (lf 118760746303624) (lf 118760746303624)) (node (lf 3227913) (lf 8191327221019652587528) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 116559775629352) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 14228652096) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885013) (lf 137999447359520) (lf 16711885013) (lf 16711885013)) (node (lf 3424565) (lf 7453250302382673575962) (lf 3424565) (lf 3424565))) (node (node (lf 14563942549) (lf 126458870415400) (lf 14563942549) (lf 14563942549)) (node (lf 12685107373) (lf 15301640278) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720846534) (lf 138001058758704) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506547) (lf 972874282441506864) (lf 3506547) (lf 3506547))) (node (node (lf 12953329823) (lf 900819985864507444) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 1103500665089097736) (lf 15235342531) (lf 15235342531)) (node (lf 1728691) (lf 134704670769240) (lf 1728691) (lf 1728691)) (lf 116561118584896))) (node (node (node (lf 1630343) (lf 1026920781068402742) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 123157516992566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1103490770423824406) (lf 5436465227) (lf 5436465227)) (node (lf 3195157) (lf 855760900383555596) (lf 3195157) (lf 3195157))) (node (node (lf 5570207763) (lf 136347495333928) (lf 5570207763) (lf 5570207763)) (node (lf 837769598262853778) (lf 8486529200181396406336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139653010940062) (lf 1130507971080994852) (lf 139653010940062) (lf 139653010940062)) (node (lf 3522881) (lf 87967910199328) (lf 3522881) (lf 3522881))) (node (node (lf 1270031589404983306) (lf 1026915279751774252) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823216672799) (lf 15301689444) (lf 69823216672799) (lf 69823216672799)) (node (lf 13282128667113555558440) (lf 16443179088) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473791) (lf 999907981276201030) (lf 3473791) (lf 3473791))) (node (node (lf 2885984291) (lf 105560230330420) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 1130493675819008012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114800375) (lf 7305586267904576503816) (lf 17114800375) (lf 17114800375)) (lf 1144024265575612488)))) (node (node (node (node (lf 1106053) (lf 125359359058020) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 868404) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 137998105378828) (lf 1646665) (lf 1646665)) (node (lf 2007277) (lf 6494019600652427411464) (lf 2007277) (lf 2007277))) (node (node (lf 1155085) (lf 14228357206) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 14228602938) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 134702523695130) (lf 5839151123) (lf 5839151123)) (node (lf 3326241) (lf 7010456384819777716246) (lf 3326241) (lf 3326241))) (node (node (lf 14295474325) (lf 123158187737128) (lf 14295474325) (lf 14295474325)) (node (lf 105015642742935) (lf 139651399532616) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 1130507971215212582) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 792724800862027814) (lf 3227993) (lf 3227993))) (node (node (lf 1302559) (lf 8486403088396713525292) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 1130480481410842632) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114718415) (lf 1130514570298343492) (lf 17114718415) (lf 17114718415)) (node (lf 837764092583575559) (lf 891820483728162884) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 872488965) (lf 1277992) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 7379562420672666271798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1130507970007253012) (lf 57729259970569) (lf 57729259970569)) (node (lf 3195139) (lf 7305793433487435923464) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 125359359230052) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1026922976736215098) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 1103475377931894816) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326251) (lf 891795194960723990) (lf 3326251) (lf 3326251))) (node (node (lf 10805764245) (lf 126458065109032) (lf 10805764245) (lf 10805764245)) (node (lf 32439015923739) (lf 15302557796) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029942616135) (lf 1103489672254357546) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457383) (lf 972868784883367974) (lf 3457383) (lf 3457383))) (node (node (lf 12819095707) (lf 139649520484396) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 134702523547656) (lf 4765294659) (lf 4765294659)) (node (lf 2007267) (lf 1130522267282505802) (lf 2007267) (lf 2007267)) (lf 123157517230134))) (node (node (node (lf 11074183301) (lf 105563585773620) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 116560447225910) (lf 57727112224777) (lf 57727112224777)) (node (lf 13826089098) (lf 1103472078725873686) (lf 13826089098) (lf 13826089098)) (node (lf 3178765) (lf 7305631306099873546252) (lf 3178765) (lf 3178765))) (node (node (lf 5436088337) (lf 94565113888808) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 1117009268706312256) (lf 11879686289) (lf 11879686289)) (node (lf 16711885001) (lf 1130525562998865952) (lf 16711885001) (lf 16711885001)) (node (lf 3408183) (lf 972862187813601306) (lf 3408183) (lf 3408183))) (node (node (lf 12416458889) (lf 125351439925288) (lf 12416458889) (lf 12416458889)) (node (lf 12684992669) (lf 126458870415446) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720617126) (lf 138000521101360) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424633) (lf 882809992917844030) (lf 3424633) (lf 3424633))) (node (node (lf 12953329821) (lf 100062672109620) (lf 12953329821) (lf 12953329821)) (node (lf 6778593349) (lf 134699302060040) (lf 6778593349) (lf 6778593349)) (node (lf 2007253) (lf 1130534363252768862) (lf 2007253) (lf 2007253)) (lf 1026926274868150283))) (node (node (node (lf 9740205138888510980100) (lf 1026922980091658298) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102266058326154) (lf 9371972910223507357750) (lf 102266058326154) (lf 102266058326154)) (node (lf 5302214727) (lf 134700241387542) (lf 5302214727) (lf 5302214727)) (node (lf 3162391) (lf 972854491232206860) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 900819985864507432) (lf 10134659219) (lf 10134659219)) (node (lf 169328347742228) (lf 1144019866924957760) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025179297) (lf 1130512369127571492) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227975) (lf 747687705076613156) (lf 3227975) (lf 3227975))) (node (node (lf 102815008792731) (lf 100067101294636) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405495) (lf 136354877866086) (lf 106115691405495) (lf 106115691405495)) (node (lf 1630363545429098538) (lf 138003608961118) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 10469310475) (lf 972888582535184458) (lf 10469310475) (lf 10469310475))) (node (node (lf 11476967587) (lf 123158724673588) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1130500272888872972) (lf 56629748359235) (lf 56629748359235)) (node (lf 17114783927) (lf 675614717875765256) (lf 17114783927) (lf 17114783927)) (lf 15033491542))))) (node (node (node (node (node (lf 90117) (lf 1835147) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 1736756) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1103490769752735756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 206716307161176) (lf 6493992579054663139336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13490069641) (lf 105563585953856) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 1008911882130030650) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1130525562327777302) (lf 7449862223) (lf 7449862223)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231))) (node (node (lf 12013723795) (lf 1035927976698888232) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1035944475950366792) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101264032) (lf 1103500666968145956) (lf 15101264032) (lf 15101264032)) (node (lf 3490121) (lf 101166076264484) (lf 3490121) (lf 3490121))) (node (node (lf 837756402512576650) (lf 8412553061706957799468) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309471) (lf 1035953273654001764) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676909) (lf 1130512370872401982) (lf 15906676909) (lf 15906676909)) (node (lf 15033663623) (lf 999917876880851032) (lf 15033663623) (lf 15033663623)))) (node (node (node (lf 1204359) (lf 136354475335800) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 136354475212852) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 1130488178797658132) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438225983) (lf 792708308187611144) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 702640716170477700) (lf 14228357226) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460010125) (lf 15033909306) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530437) (lf 1130514567479771162) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 47832446984211) (lf 109956934729768) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 8486529204579442917448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603338648727339044) (lf 1103500667102363686) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3318163) (lf 101166210482214) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 1026937274816561196) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 1103466580228128776) (lf 106115691389105) (lf 106115691389105)) (node (lf 15973843120) (lf 1130514570432561222) (lf 15973843120) (lf 15973843120)) (node (lf 123156845395979) (lf 972885278631592004) (lf 123156845395979) (lf 123156845395979)))) (node (node (node (lf 2483134469) (lf 136349911810088) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 864791191127326774) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 137998642053140) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 3318163) (lf 7969885227341442498568) (lf 3318163) (lf 3318163))) (node (node (lf 1695903) (lf 1117019161895043174) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 1103486373048336416) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178801) (lf 82470352060438) (lf 3178801) (lf 3178801))) (node (node (lf 12416458903) (lf 1835048) (lf 12416458903) (lf 12416458903)) (node (lf 105015911211163) (lf 125359359688804) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 1103500667370799146) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 909820590197129258) (lf 3457387) (lf 3457387))) (node (node (lf 8191210140627843104918) (lf 8486529189186280128556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644392003) (lf 1130511267736879112) (lf 6644392003) (lf 6644392003)) (node (lf 2023635) (lf 134704670638160) (lf 2023635) (lf 2023635)) (lf 12483387450))) (node (node (node (lf 73735) (lf 15033663540) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 15033876534) (lf 1400875) (lf 1400875)) (node (lf 5436432397) (lf 1130496975025029142) (lf 5436432397) (lf 5436432397)) (node (lf 3162383) (lf 792710507210866700) (lf 3162383) (lf 3162383))) (node (node (lf 10805715081) (lf 109955995041832) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 126456722931776) (lf 3959857203) (lf 3959857203)) (node (lf 1576329145188204574) (lf 1130494776941264932) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3473723) (lf 792721500716531744) (lf 3473723) (lf 3473723))) (node (node (lf 972865490509791368) (lf 819749693805723692) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356211759) (lf 1144040757645852758) (lf 35738356211759) (lf 35738356211759)) (node (lf 66527500755017) (lf 134702926594110) (lf 66527500755017) (lf 66527500755017)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075))) (node (node (lf 12953329809) (lf 123157785034804) (lf 12953329809) (lf 12953329809)) (node (lf 117111478853765) (lf 1103464381473275916) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447)) (lf 109960223178824)))) (node (node (node (node (lf 286727) (lf 868363) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 139652204838964) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520195) (lf 134699570298892) (lf 127007083520195) (lf 127007083520195)) (node (lf 136905708437688) (lf 738665111048454152) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 221195) (lf 116561655595080) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 900822185827434554) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 1130491477735243802) (lf 14966972615) (lf 14966972615)) (node (lf 3277083) (lf 7969885233938512265236) (lf 3277083) (lf 3277083))) (node (node (lf 7748434236364146507923) (lf 116560715268136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1026930672914841672) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 137999715991588) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 882795693897973796) (lf 3211601) (lf 3211601))) (node (node (lf 88521223348365) (lf 105564659515436) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299327646) (lf 136354475212906) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61030076833839) (lf 1130522266477199422) (lf 61030076833839) (lf 61030076833839)) (node (lf 109960223064104) (lf 7969885257028256448574) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1335435) (lf 1144039658134208523) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 136347495776308) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 1130493676355878932) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773386943) (lf 101164197216264) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 647185) (lf 15033663574) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 136351925076026) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070630109332) (lf 1130525562596212762) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3457321) (lf 792716003158392854) (lf 3457321) (lf 3457321))) (node (node (lf 10256777044239291965446) (lf 1035937872303685672) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184567) (lf 9150620998433449492552) (lf 136902151184567) (lf 136902151184567)) (node (lf 130307497435301) (lf 134701315325990) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391845) (lf 1071957877524906022) (lf 3391845) (lf 3391845))) (node (node (lf 6375596055) (lf 123156845740076) (lf 6375596055) (lf 6375596055)) (node (lf 106115557105825) (lf 1103472077786349576) (lf 106115557105825) (lf 106115557105825)) (node (lf 974947) (lf 1103503967784779846) (lf 974947) (lf 974947)) (node (lf 425991) (lf 999907975907491910) (lf 425991) (lf 425991)))) (node (node (node (lf 9463472261) (lf 900814493943660588) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8412616117599299239990) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 134700107366420) (lf 119310502109321) (lf 119310502109321)) (node (lf 3383707) (lf 972852292208951304) (lf 3383707) (lf 3383707))) (node (node (lf 2214731789) (lf 837764092583575592) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 900825485704495168) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101272277) (lf 1130512368859136032) (lf 15101272277) (lf 15101272277)) (node (lf 3309873) (lf 7010483408616565243930) (lf 3309873) (lf 3309873))) (node (node (lf 14564139159) (lf 16643981352) (lf 14564139159) (lf 14564139159)) (node (lf 9224218816401005428890) (lf 1117018066141511780) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407143526567) (lf 138000118644778) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 891809488611885104) (lf 3482023) (lf 3482023))) (node (node (lf 10805829789) (lf 9150620983040286703660) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 1130514566271811592) (lf 15235326147) (lf 15235326147)) (node (lf 2056371) (lf 16845176912) (lf 2056371) (lf 2056371)) (lf 900825487650652224))) (node (node (node (lf 1122439) (lf 900819991501799478) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 139650191573046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436383245) (lf 1103486372377247766) (lf 5436383245) (lf 5436383245)) (node (lf 3293455) (lf 101164465651724) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 125351036878888) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1035951072483262528) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862815) (lf 134702523777060) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375425) (lf 891800694129475616) (lf 3375425) (lf 3375425))) (node (node (lf 972878685320413320) (lf 116559775694892) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 69823216705591) (lf 16644833400) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500738601) (lf 138001998348358) (lf 66527500738601) (lf 66527500738601)) (node (lf 3383707) (lf 107764488405060) (lf 3383707) (lf 3383707))) (node (node (lf 8265006124671624773776) (lf 116561117970484) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 954873085387358340) (lf 1103469879031496716) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798679) (lf 666607518621007880) (lf 7986798679) (lf 7986798679)) (lf 1035937874518523976)))) (node (node (node (node (lf 548883) (lf 17046757502) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1835060) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 1103503963892465676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056379) (lf 7305658325498614562824) (lf 2056379) (lf 2056379))) (node (node (lf 1269899) (lf 1026930676673052744) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 8486403096093294919738) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513254010252492816) (lf 1130494776270176282) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3211553) (lf 81370840432660) (lf 3211553) (lf 3211553))) (node (node (lf 14295408787) (lf 900825483422728232) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 1144024264971305032) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (node (lf 3277139) (lf 90166933454884) (lf 3277139) (lf 3277139))) (node (node (lf 846764701413228684) (lf 900814489246040108) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1144019321196298398) (lf 9372063008604333998182) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13503584176538181550126) (lf 1103490773510832196) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 15033491496) (lf 972881979022901310) (lf 15033491496) (lf 15033491496)))) (node (node (node (lf 1597603) (lf 109961632350248) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 1008908583326662710) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 1130500273425743892) (lf 44535120437257) (lf 44535120437257)) (node (lf 1148555359906676926) (lf 855758701360300040) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1187979) (lf 1278058) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 123157785428026) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 1130493677161185312) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244331) (lf 101165136936982) (lf 3244331) (lf 3244331))) (node (node (lf 12282224791) (lf 1736744) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 125358553464918) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 134702523826218) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359079) (lf 7969885243834116915238) (lf 3359079) (lf 3359079))) (node (node (lf 12819112095) (lf 126455380754476) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 1103475376321282056) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1666396739890462770) (lf 1130534361642156102) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900819990092513334))) (node (node (node (lf 10000375941) (lf 1116987276057837612) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 14228570166) (lf 57727112241161) (lf 57727112241161)) (node (lf 118760746287240) (lf 1130488178931875862) (lf 118760746287240) (lf 118760746287240)) (node (lf 3260681) (lf 972852293282758664) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 11543085096) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 1026937276158738496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136904298930377) (lf 1103500666699710496) (lf 136904298930377) (lf 136904298930377)) (node (lf 3473717) (lf 101165405175834) (lf 3473717) (lf 3473717))) (node (node (lf 12416360585) (lf 136354475212840) (lf 12416360585) (lf 12416360585)) (node (lf 12685107357) (lf 15435874390) (lf 12685107357) (lf 12685107357)) (node (lf 1108016365720846502) (lf 1130507971886301232) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3252619) (lf 999895880608383024) (lf 3252619) (lf 3252619))) (node (node (lf 15100813471) (lf 100061329932340) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 1130522262853320712) (lf 14161633475) (lf 14161633475)) (node (lf 9224480056518695862450) (lf 1130534362850115672) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105562176667712))) (node (node (node (lf 1122313) (lf 1144014371380248630) (lf 1122313) (lf 1122313)) (node (lf 94569476931722) (lf 1117015865104990262) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 1130512368188047382) (lf 5436465223) (lf 5436465223)) (node (lf 3227925) (lf 891789697402585100) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 139646432870440) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856932) (lf 1026926275271098432) (lf 169328347856932) (lf 169328347856932)) (node (lf 1144037465621381278) (lf 1103489671851704356) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567))) (node (node (lf 1270046982769172490) (lf 94565113954348) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 96111964126363120197550110) (lf 136354743648356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13282196222757367775272) (lf 16845832272) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539327) (lf 108864000032838) (lf 3539327) (lf 3539327))) (node (node (lf 2886000675) (lf 116561654906932) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404100) (lf 1103473177566429196) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16712130791) (lf 675614716265152520) (lf 16712130791) (lf 16712130791)) (lf 1736843)))) (node (node (node (node (lf 1138821) (lf 126458870685798) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 16643981364) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1103512759985618956) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007229) (lf 7305676339897124077576) (lf 2007229) (lf 2007229))) (node (node (lf 9887652990688889487364) (lf 1736860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 123159530913850) (lf 97318390243469) (lf 97318390243469)) (node (lf 1522263958621798418) (lf 138001058578458) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3195173) (lf 693636811356061718) (lf 3195173) (lf 3195173))) (node (node (lf 14295408773) (lf 1026926274868150312) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 1026943873765376072) (lf 135802505322647) (lf 135802505322647)) (node (lf 57731139264549) (lf 1130511269750145062) (lf 57731139264549) (lf 57731139264549)) (node (lf 3277145) (lf 855785095410728998) (lf 3277145) (lf 3277145))) (node (node (lf 2214846491) (lf 9150485875051465343020) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 1103463281693196296) (lf 175926223028256) (lf 175926223028256)) (node (lf 140203773452495) (lf 134703328395332) (lf 140203773452495) (lf 140203773452495)) (node (lf 837764098019508268) (lf 7969885260326791331908) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1409359877) (lf 15033663528) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 954868686333149238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 1103490770289606676) (lf 57730333810761) (lf 57730333810761)) (node (lf 3227907) (lf 882780299124572168) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 126458870857830) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 9371972912422530613306) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1130496975696117792) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391789) (lf 8191246163922941165590) (lf 3391789) (lf 3391789))) (node (node (lf 10134659209) (lf 139652204838952) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629418) (lf 15436775526) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029942616103) (lf 1103490771766001706) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309929) (lf 91266445082662) (lf 3309929) (lf 3309929))) (node (node (lf 14966579355) (lf 1026943871886327852) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 138001058430984) (lf 5033730115) (lf 5033730115)) (node (lf 2007251) (lf 1130525565817438282) (lf 2007251) (lf 2007251)) (lf 1026920777309929483))) (node (node (node (lf 13221666949) (lf 109961632350260) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 1144030865799495734) (lf 57727649128457) (lf 57727649128457)) (node (lf 13624688778) (lf 1130493676490096662) (lf 13624688778) (lf 13624688778)) (node (lf 3195149) (lf 720652911562194956) (lf 3195149) (lf 3195149))) (node (node (lf 5436219409) (lf 1116987273641295912) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 1144030866470584384) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454554312) (lf 134700912672800) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424567) (lf 7305649331493499338784) (lf 3424567) (lf 3424567))) (node (node (lf 14563942537) (lf 1117018059967332392) (lf 14563942537) (lf 14563942537)) (node (lf 864795044787617948) (lf 15033253974) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870067985174806694) (lf 1130522265537675312) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 891817192172601406) (lf 3449251) (lf 3449251))) (node (node (lf 15100813469) (lf 1144014369366392884) (lf 15100813469) (lf 15100813469)) (node (lf 117111478853827) (lf 137997836943368) (lf 117111478853827) (lf 117111478853827)) (node (lf 2023543) (lf 138004682096744) (lf 2023543) (lf 2023543)) (lf 105560230330375))) (node (node (node (lf 79791760605864921497911300) (lf 102265051234362) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1144014369366818870) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 137998776270870) (lf 6375989323) (lf 6375989323)) (node (lf 3211543) (lf 999876089399083020) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 116560446799912) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 116561655021640) (lf 1499191) (lf 1499191)) (node (lf 15101313240) (lf 1103492970386636836) (lf 15101313240) (lf 15101313240)) (node (lf 3260743) (lf 828759099465662500) (lf 3260743) (lf 3260743))) (node (node (lf 102815008776339) (lf 8412535047308448284716) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200686117051) (lf 139653412798566) (lf 140200686117051) (lf 140200686117051)) (node (lf 1630363545428901930) (lf 16443179112) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 105563585773579) (lf 111063023288394) (lf 105563585773579) (lf 105563585773579))) (node (node (lf 12013838499) (lf 1035937872303685684) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 134702523580428) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781943) (lf 7305604282303086018568) (lf 16577781943) (lf 16577781943)) (lf 15033090059))))) (node (node (node (node (node (lf 155653) (lf 15301640203) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 15034122292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1130512367516958732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 206716307046488) (lf 828752500516749320) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 900799099506311300) (lf 123158188490816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510458404) (lf 8412580091001303466042) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 134700241584150) (lf 13893198023) (lf 13893198023)) (node (lf 3162395) (lf 7305793440084505690132) (lf 3162395) (lf 3162395))) (node (node (lf 14161207443) (lf 1144014369366392872) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 1117009269243183176) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 1103503965503078436) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 101166076461092) (lf 3195211) (lf 3195211))) (node (node (lf 88521223397525) (lf 837764095804915756) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866551) (lf 1144039664711090276) (lf 140200551866551) (lf 140200551866551)) (node (lf 1957999) (lf 1130514569895690302) (lf 1957999) (lf 1957999)) (node (lf 100064618266664) (lf 118759604682840) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1335431) (lf 139653010219134) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 139653010145332) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1103469879568367636) (lf 57729796874311) (lf 57729796874311)) (node (lf 1720444884563640414) (lf 855785093397463048) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 774698310208405636) (lf 136353670201464) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 125356808634426) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 137999044706330) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260711) (lf 7010510428015306260502) (lf 3260711) (lf 3260711))) (node (node (lf 47832447049751) (lf 13422362664) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9150611991234194735176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603336999258325028) (lf 1130522264866586662) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342687) (lf 972878685722574886) (lf 3342687) (lf 3342687))) (node (node (lf 4228112411) (lf 116559776137260) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1130488177992351752) (lf 106115691389089) (lf 106115691389089)) (node (lf 15973843120) (lf 134703462613062) (lf 15973843120) (lf 15973843120)) (node (lf 105557411659787) (lf 972886377069412422) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 2483200005) (lf 139648446742568) (lf 2483200005) (lf 2483200005)) (node (lf 126456052375686) (lf 954873084379725878) (lf 126456052375686) (lf 126456052375686)) (node (lf 119310502125765) (lf 1103500665894404116) (lf 119310502125765) (lf 119310502125765)) (node (lf 3350935) (lf 8191246156226359771144) (lf 3350935) (lf 3350935))) (node (node (lf 927828394321723526) (lf 139648446742634) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35737416622121) (lf 1008916280579260480) (lf 35737416622121) (lf 35737416622121)) (node (lf 189121973370952) (lf 1130507970812559392) (lf 189121973370952) (lf 189121973370952)) (node (lf 3211569) (lf 8191327228716233981974) (lf 3211569) (lf 3211569))) (node (node (lf 14563942551) (lf 15301640232) (lf 14563942551) (lf 14563942551)) (node (lf 9224227824150620029098) (lf 126458871316582) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798918) (lf 1130522265135022122) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3285391) (lf 972870983906623530) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1026915280154820652) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1103490769484300296) (lf 13356277955) (lf 13356277955)) (node (lf 2023603) (lf 134705073340496) (lf 2023603) (lf 2023603)) (lf 123157785034759))) (node (node (node (lf 188423) (lf 125354795368500) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 125356540198966) (lf 58827026571307) (lf 58827026571307)) (node (lf 614469) (lf 1130500273559961622) (lf 614469) (lf 614469)) (node (lf 3211535) (lf 855785093665898508) (lf 3211535) (lf 3211535))) (node (node (lf 11879456905) (lf 14227505192) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 12885770304) (lf 3959873587) (lf 3959873587)) (node (lf 12913288357382309134366) (lf 1103475378200330276) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244351) (lf 891813892027105312) (lf 3244351) (lf 3244351))) (node (node (lf 972878685320429716) (lf 837764092583641132) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356211743) (lf 15302656100) (lf 35738356211743) (lf 35738356211743)) (node (lf 66527500754985) (lf 138001461477438) (lf 66527500754985) (lf 66527500754985)) (node (lf 3219847) (lf 891820490707484740) (lf 3219847) (lf 3219847))) (node (node (lf 15100813457) (lf 1026922976333217844) (lf 15100813457) (lf 15100813457)) (node (lf 125907571875973) (lf 1130485979237498892) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523800679) (lf 7305577260705321746440) (lf 8523800679) (lf 8523800679)) (lf 109960491614280)))) (node (node (node (node (lf 286731) (lf 1138794) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 704564) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 137998105182220) (lf 127007486189767) (lf 127007486189767)) (node (lf 1121531563521802424) (lf 738665112659066888) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 352267) (lf 109961632464968) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 109963645616186) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1103472078994309146) (lf 16040714439) (lf 16040714439)) (node (lf 3293467) (lf 891794097059708948) (lf 3293467) (lf 3293467))) (node (node (lf 1220629) (lf 12482723880) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1035937872303800392) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504023779) (lf 1103512761596231716) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 891802891542118436) (lf 3244369) (lf 3244369))) (node (node (lf 103914654638221) (lf 8412580083304722071596) (lf 103914654638221) (lf 103914654638221)) (node (lf 1144019871287689398) (lf 9150621013826612281444) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 69826438324303) (lf 1130525565012131902) (lf 69826438324303) (lf 69826438324303)) (node (lf 14228185128) (lf 8191246185913173721150) (lf 14228185128) (lf 14228185128)))) (node (node (node (lf 1597579) (lf 94568469332008) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 139646433312820) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259986953) (lf 1103473178103300116) (lf 57729259986953) (lf 57729259986953)) (node (lf 1148555360443678942) (lf 972878683709308936) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 385035) (lf 1835164) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 139650460008506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 137999044902938) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522857) (lf 792716004769005590) (lf 3522857) (lf 3522857))) (node (node (lf 84023517546408279781031942) (lf 1117002666804314152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 9371981927318366765128) (lf 16711622839) (lf 16711622839)) (node (lf 1099008066820260036) (lf 137999850209318) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424613) (lf 7305766428382346068006) (lf 3424613) (lf 3424613))) (node (node (lf 6375858207) (lf 1026915279752052780) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 1130493675550572552) (lf 106115288670369) (lf 106115288670369)) (node (lf 974899) (lf 1130525565549002822) (lf 974899) (lf 974899)) (node (lf 1138740) (lf 1071965570348154950) (lf 1138740) (lf 1138740)))) (node (node (node (lf 10000343173) (lf 116559776546860) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 8486403093894271664182) (lf 57727112241189) (lf 57727112241189)) (node (lf 118760746303684) (lf 137998642249748) (lf 118760746303684) (lf 118760746303684)) (node (lf 3178761) (lf 999873890375827464) (lf 3178761) (lf 3178761))) (node (node (lf 3288473613) (lf 864785690750451752) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 9371846814931498893376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136903762026697) (lf 1130514567882424352) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375413) (lf 720660608143589402) (lf 3375413) (lf 3375413))) (node (node (lf 10805747849) (lf 17046683688) (lf 10805747849) (lf 10805747849)) (node (lf 9224227823600260169882) (lf 1144039663905783908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 127008828350631) (lf 1103512761998884906) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 891809490222497840) (lf 3359091) (lf 3359091))) (node (node (lf 106113677910173) (lf 1116987273641803820) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 134699301863432) (lf 13624729795) (lf 13624729795)) (node (lf 1859795) (lf 138004682096720) (lf 1859795) (lf 1859795)) (lf 116561117970439))) (node (node (node (lf 1237127) (lf 116560447635510) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1026943872557416502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 663565) (lf 1130507970141470742) (lf 663565) (lf 663565)) (node (lf 3326223) (lf 972878683977744396) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 126450682724392) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1117015865776078912) (lf 12550824099) (lf 12550824099)) (node (lf 139653010940110) (lf 138001058660388) (lf 139653010940110) (lf 139653010940110)) (node (lf 3408193) (lf 909815091028377632) (lf 3408193) (lf 3408193))) (node (node (lf 1269787) (lf 11543150636) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 17047486590) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139051561) (lf 134703731900490) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408255) (lf 108863999836230) (lf 3408255) (lf 3408255))) (node (node (lf 1335331) (lf 12885426228) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1130491476795719692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798647) (lf 5903633718300100444168) (lf 7986798647) (lf 7986798647)) (lf 109960223342664)))) (node (node (node (node (lf 548899) (lf 17046683659) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 15301640244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177416278150) (lf 1130525561656688652) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056429) (lf 747672310303211528) (lf 2056429) (lf 2056429))) (node (node (lf 1400971) (lf 1035937875927810120) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 900822187169611834) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1130496975293464602) (lf 1728595) (lf 1728595)) (node (lf 3244321) (lf 972858890352525332) (lf 3244321) (lf 3244321))) (node (node (lf 117108525670547) (lf 116561117970472) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 15034024008) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007331) (lf 134702523793446) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 828755801064947750) (lf 3490135) (lf 3490135))) (node (node (lf 846763051944411276) (lf 1008916279237083180) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1144050653250650218) (lf 1581121) (lf 1581121)) (node (lf 17114718439) (lf 1130512371275055172) (lf 17114718439) (lf 17114718439)) (node (lf 125351036780555) (lf 104460584615998) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 7158066364012550996100) (lf 14228357160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 8412553067204515938358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745221) (lf 134702523645972) (lf 57730333745221) (lf 57730333745221)) (node (lf 3162371) (lf 8191210127429340741640) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 16644276344) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 1117015865373425722) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1103473178908606496) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260715) (lf 855766397941694486) (lf 3260715) (lf 3260715))) (node (node (lf 100615985488019) (lf 15034122280) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576115755) (lf 136353669906518) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820014244) (lf 138001058709546) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408231) (lf 8191246172719034187814) (lf 3408231) (lf 3408231))) (node (node (lf 14966595743) (lf 11543593004) (lf 14966595743) (lf 14966595743)) (node (lf 869298094524989600) (lf 1130496974085505032) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2023669) (lf 134703731048522) (lf 2023669) (lf 2023669)) (lf 100064618528822))) (node (node (node (lf 11074117765) (lf 1144008873822109740) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1026937275487649846) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1103469879702585366) (lf 1663051) (lf 1663051)) (node (lf 3293449) (lf 999873891047030792) (lf 3293449) (lf 3293449))) (node (node (lf 5435957257) (lf 123156845396008) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 1035944475413495872) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 1130522264463933472) (lf 15101272265) (lf 15101272265)) (node (lf 3522869) (lf 101165405372442) (lf 3522869) (lf 3522869))) (node (node (lf 14563844233) (lf 139653010145320) (lf 14563844233) (lf 14563844233)) (node (lf 12953559213) (lf 17046683734) (lf 12953559213) (lf 12953559213)) (node (lf 1071983720075411622) (lf 1130512369932877872) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375481) (lf 96764003221552) (lf 3375481) (lf 3375481))) (node (node (lf 123708011454623) (lf 12214255668) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 1103503963624030216) (lf 15235375299) (lf 15235375299)) (node (lf 2040053) (lf 134705073422430) (lf 2040053) (lf 2040053)) (lf 123158188318784))) (node (node (node (lf 40134926016521) (lf 900822190525055034) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266125508746) (lf 1144037462869262390) (lf 102266125508746) (lf 102266125508746)) (node (lf 6376005711) (lf 1103492969447112726) (lf 6376005711) (lf 6376005711)) (node (lf 3277077) (lf 909804095912099852) (lf 3277077) (lf 3277077))) (node (node (lf 5570224147) (lf 837769590141796392) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856916) (lf 9371972915721065496640) (lf 169328347856916) (lf 169328347856916)) (node (lf 1144037465621381278) (lf 1130511269615927332) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439))) (node (node (lf 10404224882845061103626) (lf 1116987273641361452) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96114251527134608856825886) (lf 139653278580836) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61030076604459) (lf 134704671424600) (lf 61030076604459) (lf 61030076604459)) (node (lf 102263909990407) (lf 1071965575314260038) (lf 102263909990407) (lf 102263909990407))) (node (node (lf 3422871587) (lf 109956934729780) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1130494775330652172) (lf 1630279) (lf 1630279)) (node (lf 16712130743) (lf 7969669054559328321544) (lf 16712130743) (lf 16712130743)) (lf 15034122375)))) (node (node (node (node (lf 1204357) (lf 15033491562) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 17046683700) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 1103464382010146836) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941693) (lf 828759097586614280) (lf 1941693) (lf 1941693))) (node (node (lf 95118293082253) (lf 15034122396) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 1144030866067931194) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 1130507970409906202) (lf 14295916739) (lf 14295916739)) (node (lf 3260709) (lf 7010483406417541988374) (lf 3260709) (lf 3260709))) (node (node (lf 117108525670533) (lf 1035933474257109032) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1035951073020133448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 55531981545509) (lf 1130512369261789222) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211615) (lf 882806693175001126) (lf 3211615) (lf 3211615))) (node (node (lf 2214846487) (lf 9371846803936382615596) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 1130484879457419272) (lf 175926222913568) (lf 175926222913568)) (node (lf 139654017630414) (lf 1103500669115629636) (lf 139654017630414) (lf 139654017630414)) (node (lf 900814492534374444) (lf 891820485338775620) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 2483101701) (lf 125354795368488) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 105565330604086) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1130512368053829652) (lf 48933703852041) (lf 48933703852041)) (node (lf 3252619) (lf 7969876220142187741192) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 136354475507832) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1116994970223198266) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907479) (lf 1130500274231050272) (lf 65427317907479) (lf 65427317907479)) (node (lf 3440941) (lf 891795196571336726) (lf 3440941) (lf 3440941))) (node (node (lf 12416376981) (lf 704552) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814629402) (lf 1736810) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731273252903) (lf 1130512369530224682) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 8191327237512327004198) (lf 3359083) (lf 3359083))) (node (node (lf 12819095703) (lf 123156845903916) (lf 12819095703) (lf 12819095703)) (node (lf 5570601027) (lf 1103486371437723656) (lf 5570601027) (lf 5570601027)) (node (lf 2007219) (lf 134703731245130) (lf 2007219) (lf 2007219)) (lf 864793387331960843))) (node (node (node (lf 13221798021) (lf 14228357172) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331929636) (lf 12214517814) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 113263322349706) (lf 1103473178237517846) (lf 113263322349706) (lf 113263322349706)) (node (lf 3244301) (lf 738667310071709708) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 1144008871808172072) (lf 9731940489) (lf 9731940489)) (node (lf 105564995944592) (lf 123158187917376) (lf 105564995944592) (lf 105564995944592)) (node (lf 1826911) (lf 137999447556128) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 828753601639006240) (lf 3359035) (lf 3359035))) (node (node (lf 14564139169) (lf 1144039658134208552) (lf 14564139169) (lf 14564139169)) (node (lf 1564735) (lf 136354475212886) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 1130525564072607792) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473785) (lf 909831590682116158) (lf 3473785) (lf 3473785))) (node (node (lf 106113677893777) (lf 900822184887795764) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 1130534357481406472) (lf 125907571876035) (lf 125907571876035)) (node (lf 8523817079) (lf 7305541231908302716936) (lf 8523817079) (lf 8523817079)) (lf 105560230330379))) (node (node (node (lf 9740205152082650513412) (lf 1144016570403504186) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 7379562422871689527354) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1103500666028621846) (lf 7449731147) (lf 7449731147)) (node (lf 3227927) (lf 76972793921548) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 14228717640) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709958062240) (lf 1130514568150859812) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293511) (lf 792723701350400036) (lf 3293511) (lf 3293511))) (node (node (lf 711654513434574986) (lf 954865387127128108) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 16643981418) (lf 106115691372703) (lf 106115691372703)) (node (lf 1630361895557480490) (lf 16845832296) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 109961632866376) (lf 118759604551760) (lf 109961632866376) (lf 109961632866376))) (node (node (lf 15235063971) (lf 109958276907060) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 138001058463756) (lf 56630687899719) (lf 56630687899719)) (node (lf 2039929) (lf 7305631303900850290696) (lf 2039929) (lf 2039929)) (lf 126452897726550))))) (node (node (node (node (node (lf 286725) (lf 15301959780) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 125358553464884) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1103492968776024076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905775325369) (lf 7231862342004387381256) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1138699) (lf 1026926278626541632) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 864793390150582330) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 137998776467478) (lf 14966972619) (lf 14966972619)) (node (lf 3195163) (lf 882786897804951572) (lf 3195163) (lf 3195163))) (node (node (lf 12013756563) (lf 864793387331960872) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 1144030867007455304) (lf 105015777091763) (lf 105015777091763)) (node (lf 6913040483) (lf 1130525563267301412) (lf 6913040483) (lf 6913040483)) (node (lf 3293515) (lf 7305793448880598712356) (lf 3293515) (lf 3293515))) (node (node (lf 88521223397517) (lf 9150422824656682041388) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866527) (lf 1117019166458445926) (lf 140200551866527) (lf 140200551866527)) (node (lf 69826438324327) (lf 138001460625470) (lf 69826438324327) (lf 69826438324327)) (node (lf 102258474024967) (lf 7453367415764194721854) (lf 102258474024967) (lf 102258474024967)))) (node (node (node (lf 1597575) (lf 139653010145291) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 1117018059967332404) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453641) (lf 1130491477332590612) (lf 44535120453641) (lf 44535120453641)) (node (lf 1720444884563640382) (lf 882806691161735176) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 774704907479523466) (lf 139652205084798) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307415701) (lf 1103500666297057306) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309863) (lf 8191102048734865047574) (lf 3309863) (lf 3309863))) (node (node (lf 10256632915856606773254) (lf 123158724673576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 9371972920119112007752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727093284) (lf 1103503965637296166) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1144030865128407084) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 1103469878763061256) (lf 106115691323553) (lf 106115691323553)) (node (lf 1949872) (lf 138001997496390) (lf 1949872) (lf 1949872)) (node (lf 109960223064116) (lf 108858631127110) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 4630683653) (lf 94568469397548) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 900819986804178998) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 1103503964429336596) (lf 110514274869385) (lf 110514274869385)) (node (lf 3416479) (lf 891787499989942280) (lf 3416479) (lf 3416479))) (node (node (lf 1187857) (lf 94561490010152) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 8412616123096857378880) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622493385) (lf 1103489671583268896) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244337) (lf 999881587628425238) (lf 3244337) (lf 3244337))) (node (node (lf 12416376969) (lf 15435874344) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029082) (lf 15034122346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 1130525563669954602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309935) (lf 855785096081817648) (lf 3309935) (lf 3309935))) (node (node (lf 1297071879269629968) (lf 9150611975841031946284) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624713411) (lf 1130512367248523272) (lf 13624713411) (lf 13624713411)) (node (lf 2056419) (lf 138003608223824) (lf 2056419) (lf 2056419)) (lf 123157785665594))) (node (node (node (lf 319495) (lf 10469851188) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 12214681654) (lf 58827831877675) (lf 58827831877675)) (node (lf 5033730061) (lf 134702523662358) (lf 5033730061) (lf 5033730061)) (node (lf 3244303) (lf 882806691430170636) (lf 3244303) (lf 3244303))) (node (node (lf 11879587985) (lf 426024) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 136352327729216) (lf 12550856883) (lf 12550856883)) (node (lf 12913288357382309134366) (lf 1130496975964553252) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277119) (lf 855771895499833376) (lf 3277119) (lf 3277119))) (node (node (lf 972878684649324680) (lf 864785690750517292) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823350956087) (lf 15436873830) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273269289) (lf 134703329247300) (lf 57731273269289) (lf 57731273269289)) (node (lf 3416479) (lf 909834889216999492) (lf 3416479) (lf 3416479))) (node (node (lf 15101075617) (lf 102261695397940) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182341) (lf 1103466580496564236) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523800663) (lf 666607517010395144) (lf 8523800663) (lf 8523800663)) (lf 123158725189704)))) (node (node (node (node (lf 548875) (lf 16643981323) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 15033090100) (lf 55528894308389) (lf 55528894308389)) (node (lf 927851487757353094) (lf 1103500665357533196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136905573990584) (lf 6494001586253917896712) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 614411) (lf 13423050824) (lf 614411) (lf 614411)) (node (lf 103915728511147) (lf 1008916280176607290) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 1130493676758532122) (lf 16040845519) (lf 16040845519)) (node (lf 3326235) (lf 909808493958610964) (lf 3326235) (lf 3326235))) (node (node (lf 151734014066692) (lf 1026922976333217832) (lf 151734014066692) (lf 151734014066692)) (node (lf 101717107859607) (lf 109958277021768) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789635) (lf 1130534359360454692) (lf 15369789635) (lf 15369789635)) (node (lf 3260753) (lf 7969885242734605287460) (lf 3260753) (lf 3260753))) (node (node (lf 720662262378037388) (lf 864785693569187884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019871287689374) (lf 9371981942711529554020) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69826438291535) (lf 138001460822078) (lf 69826438291535) (lf 69826438291535)) (node (lf 9060401192) (lf 891817186803892286) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 1335443) (lf 10469408808) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 7379535399074901999670) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 1130494775867523092) (lf 48933703852101) (lf 48933703852101)) (node (lf 1148555360443678910) (lf 101164197412872) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 385055) (lf 15302099044) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1026943872825851962) (lf 3288719403) (lf 3288719403)) (node (lf 1098995421161226388) (lf 1130534358689366042) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162411) (lf 101165136740374) (lf 3162411) (lf 3162411))) (node (node (lf 10671546515) (lf 1144024264971190312) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 1144024264971468872) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260004) (lf 1130534359494672422) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457381) (lf 8191210143922015158310) (lf 3457381) (lf 3457381))) (node (node (lf 10805829787) (lf 15033794604) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118384) (lf 1103473177297993736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 811059) (lf 134703462809670) (lf 811059) (lf 811059)) (node (lf 15033491508) (lf 118754235842640) (lf 15033491508) (lf 15033491508)))) (node (node (node (lf 11074084997) (lf 11544002604) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 900819988146356278) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514207752328) (lf 1130534358286712852) (lf 110514207752328) (lf 110514207752328)) (node (lf 3211529) (lf 74773770665992) (lf 3211529) (lf 3211529))) (node (node (lf 5435957261) (lf 900814488306286632) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 116561118150720) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368585) (lf 134700912476192) (lf 14564368585) (lf 14564368585)) (node (lf 3391797) (lf 828753601236353050) (lf 3391797) (lf 3391797))) (node (node (lf 12416458901) (lf 125359358771240) (lf 12416458901) (lf 12416458901)) (node (lf 12953559227) (lf 1835094) (lf 12953559227) (lf 12953559227)) (node (lf 131407143297191) (lf 1130534359763107882) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 909823887121399856) (lf 3391859) (lf 3391859))) (node (node (lf 123705863954589) (lf 1144008871808679980) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 137997836746760) (lf 14161600707) (lf 14161600707)) (node (lf 1859763) (lf 1103503968992739416) (lf 1859763) (lf 1859763)) (lf 116561117970443))) (node (node (node (lf 1368199) (lf 12215091254) (lf 1368199) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 1035951071812173878) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1103489670912180246) (lf 1695823) (lf 1695823)) (node (lf 3178773) (lf 101164465848332) (lf 3178773) (lf 3178773))) (node (node (lf 3422724115) (lf 7113965608) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 1144037463540351040) (lf 12550824083) (lf 12550824083)) (node (lf 123160269275294) (lf 1103486373316771876) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440961) (lf 972865486348484640) (lf 3440961) (lf 3440961))) (node (node (lf 10404224882845061103626) (lf 123156845461548) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216672815) (lf 126459138850916) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500509225) (lf 138002266783818) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441023) (lf 972886383511928902) (lf 3441023) (lf 3441023))) (node (node (lf 2617548835) (lf 1026926274868150324) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1103472078054785036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986667575) (lf 828744803935240200) (lf 7986667575) (lf 7986667575)) (lf 1117002667811340360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046790270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 15435874356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 134699570495500) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056381) (lf 747672311913824264) (lf 2056381) (lf 2056381))) (node (node (lf 1663115) (lf 1144024266984898632) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 9371846811632964010042) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151171) (lf 1130500273828397082) (lf 5839151171) (lf 5839151171)) (node (lf 3277089) (lf 5903651740395191353366) (lf 3277089) (lf 3277089))) (node (node (lf 10537312389) (lf 12885426216) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 136352864600136) (lf 100617327796375) (lf 100617327796375)) (node (lf 1035953273856082082) (lf 138001058676774) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178841) (lf 828759099599880230) (lf 3178841) (lf 3178841))) (node (node (lf 846764701413179532) (lf 8412616112101741101100) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356162593) (lf 1103458883646619656) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911055) (lf 1103492972534120516) (lf 16040911055) (lf 16040911055)) (node (lf 126452897726504) (lf 8191327250706466537534) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1089541) (lf 10469687336) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 9371783759039157452854) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1103486372243030036) (lf 48933166948361) (lf 48933166948361)) (node (lf 3187075) (lf 855758702970912776) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 17046929534) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1144037463137697850) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1130494776672829472) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309867) (lf 8191210135125922136086) (lf 3309867) (lf 3309867))) (node (node (lf 819742003734659206) (lf 125358553464872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 1835220) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 1130507971483648042) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 891803992664358950) (lf 3424615) (lf 3424615))) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1130500272620437512) (lf 1597507) (lf 1597507)) (node (lf 2056437) (lf 138002265931850) (lf 2056437) (lf 2056437)) (lf 12214951990))) (node (node (node (lf 13221601413) (lf 102265050841140) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 1035944474742407222) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328513094792527882) (lf 1130491477466808342) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3326217) (lf 675616915288408076) (lf 3326217) (lf 3326217))) (node (node (lf 3288604689) (lf 1026915279751708712) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 116561118314560) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 1103503965234642976) (lf 16711950553) (lf 16711950553)) (node (lf 3359031) (lf 855768596964950042) (lf 3359031) (lf 3359031))) (node (node (lf 14564139157) (lf 1035953265466703912) (lf 14564139157) (lf 14564139157)) (node (lf 12953559197) (lf 125359358771286) (lf 12953559197) (lf 12953559197)) (node (lf 1108012517094375590) (lf 1130514568956166192) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408249) (lf 1071953475720249392) (lf 3408249) (lf 3408249))) (node (node (lf 10805813393) (lf 1026920777309929524) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 1130525561388253192) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 138003608305758) (lf 2007269) (lf 2007269)) (lf 123158187737099))) (node (node (node (lf 9740061023700435124228) (lf 12483526714) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837764100167843978) (lf 1026920777712959542) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 1130514567211335702) (lf 7449747535) (lf 7449747535)) (node (lf 3293461) (lf 909804097522712588) (lf 3293461) (lf 3293461))) (node (node (lf 3422773267) (lf 864791188308672552) (lf 3422773267) (lf 3422773267)) (node (lf 1387137825643986964) (lf 1116998268758081600) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 139652943691934) (lf 1103490771363348516) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211591) (lf 747687703466000420) (lf 3211591) (lf 3211591))) (node (node (lf 87421711769747) (lf 1144008871808237612) (lf 87421711769747) (lf 87421711769747)) (node (lf 96114251527134608588390430) (lf 15435907174) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1630363545429098570) (lf 134705074077790) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 15033491467) (lf 111063023091786) (lf 15033491467) (lf 15033491467))) (node (node (lf 11208532131) (lf 13422362676) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 1130496974353940492) (lf 47833655337027) (lf 47833655337027)) (node (lf 17114783975) (lf 8191029983444245594120) (lf 17114783975) (lf 17114783975)) (lf 1106006)))) (node (node (node (node (lf 1335429) (lf 15033253899) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 125359358771252) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259987013) (lf 1130485979774369812) (lf 57729259987013) (lf 57729259987013)) (node (lf 137455329968316) (lf 7305703361494888349704) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 95118293049477) (lf 125358553923684) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 12482953274) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 1130511268944838682) (lf 14295916691) (lf 14295916691)) (node (lf 3309861) (lf 7305631311597431685142) (lf 3309861) (lf 3309861))) (node (node (lf 954848892909928580) (lf 1144019866924613672) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 123158724952136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731139018789) (lf 1130514568285077542) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244383) (lf 891813892429758502) (lf 3244383) (lf 3244383))) (node (node (lf 4228128799) (lf 14228488236) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421873) (lf 1103464381204840456) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040960177) (lf 1130525565414785092) (lf 16040960177) (lf 16040960177)) (node (lf 11543863340) (lf 972885277557784644) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 4630585349) (lf 126454307012648) (lf 4630585349) (lf 4630585349)) (node (lf 100066766635142) (lf 1008911881861595190) (lf 100066766635142) (lf 100066766635142)) (node (lf 57729796874249) (lf 1130514567077117972) (lf 57729796874249) (lf 57729796874249)) (node (lf 3260675) (lf 882780300735184904) (lf 3260675) (lf 3260675))) (node (node (lf 1302663) (lf 1035953269090599012) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 954873085050814528) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 134702523744288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3457325) (lf 909809593470238742) (lf 3457325) (lf 3457325))) (node (node (lf 14563860629) (lf 15033090088) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814563866) (lf 16644735096) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029808365639) (lf 1130514568553513002) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391851) (lf 855785095679164458) (lf 3391851) (lf 3391851))) (node (node (lf 14966579351) (lf 1117015864433901612) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1130507969201946632) (lf 5033746499) (lf 5033746499)) (node (lf 2056439) (lf 138002266128458) (lf 2056439) (lf 2056439)) (lf 900822189115768890))) (node (node (node (lf 7231862348606289805445) (lf 10469687348) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940888539839889416) (lf 1026920777310191670) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436432453) (lf 1130494776001740822) (lf 5436432453) (lf 5436432453)) (node (lf 3260685) (lf 828753600296828940) (lf 3260685) (lf 3260685))) (node (node (lf 10805715085) (lf 100059182432296) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 15033958464) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 1130534359092019232) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391803) (lf 7305658338692754096160) (lf 3391803) (lf 3391803))) (node (node (lf 14564139145) (lf 1117019159478976552) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244535) (lf 139653010145366) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273498697) (lf 138000521297968) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506553) (lf 104465953325118) (lf 3506553) (lf 3506553))) (node (node (lf 123705863938193) (lf 116560715268148) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182403) (lf 1103463281961631756) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121147495) (lf 630578719991365640) (lf 8121147495) (lf 8121147495)) (lf 1144019866924613643))) (node (node (node (lf 9740205152083120300038) (lf 900825489059938368) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 954868686601584698) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1130522263792844822) (lf 6375989319) (lf 6375989319)) (node (lf 3277079) (lf 1071933684510752780) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 123157516566568) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 123159531028552) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101313184) (lf 134701180911652) (lf 15101313184) (lf 15101313184)) (node (lf 3342663) (lf 855785095276511268) (lf 3342663) (lf 3342663))) (node (node (lf 837756402579759242) (lf 102266124582956) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 140200686117047) (lf 17046683754) (lf 140200686117047) (lf 140200686117047)) (node (lf 1941733) (lf 134706147819630) (lf 1941733) (lf 1941733)) (node (lf 1277963) (lf 122058139484240) (lf 1277963) (lf 1277963))) (node (node (lf 11476983971) (lf 1144024264971190324) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1130507969470382092) (lf 56630687948871) (lf 56630687948871)) (node (lf 1693419988264484952) (lf 720650712538939400) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 139647037456470))))))
set_option maxRecDepth 524288 in
private def p31849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac46884bf188fe11ec884484981f641ba1d2cbf1207e0e941ae8617225644a40dc88490322046408b88d102a644b4897825517b544be6969129017e0c2c11f81f71a1544b612b825b17622eb4429c1f7043921262c286110c2620b442388551092214c1718fc10bba095c313901305e5448e12d8cac97e30d7430b8bf10b0a0e948918153225644a40dc8191225944a63088613225144b6308882d10aa214c1288fc0a2571844309832f065a0e32891d12311a544a61c98329071d449e666819d18ed44961719102a247093c1288bdaa2431b14629819b18ad447e0cc8cbb0336067464a822318c5447609380f301d6308a88dc0670cd21a94058858f0475446605890870d61442e3b186ae97e30b0c852428385062fc45fb463d9a7e3fbc69e463780ce0ad405886670c7a1a8c33186370d86442a84ec0950c2609d413c827b03da4272885c6130c22442c82c51178ea61a8a88ac0d3019a2e62889c249049e2eb2141c28304fe339a888c695221f1d4c328510d97963fbc5e350f180ce093c878510b85f60e341ca82d2a213347c7f78d1ca20f019405890b9025943fe07480f321fd441606d80b0a2070bcc808833ca2031dac36e50ffa0de324a87ec0c3072543ee04b8458a1f3035c0698ba8a1ef0bcc87ad0250c0143ce04880a48d8b06740d18c8a859f1ac436282ce97e309f45f850f1807601da877c6cf05e543b630986110b9616fc0d983a506460e4a875c7650cb543a66498ca30a863fbc65050e780aa0282872c7650d61438e24590caa1c3024402580a0a1bf04ec0c850dd8c2e012c02681948c8b1bfc05886450cd9190e35086a70c6e190c32686fd2165436e33380b0a1b302c433186670c6e18f432686f9216742cc03d50d78162100c33390d58ea61be2869c06700d23472868c1ed04f1433e0f98236a19b185c30986110b9616fc19183b5071910261df84bb0811432e30884f6a19300bc13c50c788fa12046ab8fef1aa9088e04982228017023413f80cd001543167f78daca18719f409350c199423fbc65150bf80ee001409346c58eca1b1285ed0b90161190632080b0a1771d4c33e50b98cfa1d4c33346418c8219a26becbbb04b635f285bc0d305a302c433582d10d97190c36550b5a16a32ac0d58c52a16b068c0d38c82a1670024201400b856a0b3482a86c300160194034863718c631cc3578fef04da15d463b50b18116023464a50af80aa0872856c7630cf142ae032803d01a242a603b90538162414c32650a780de0c2c11f468b8e8a1a2a6a8cd5104aa2eea852c6150b4933d667a8bad084233e2851c395038d4286309861107460c2c1c6509f8d4a1906320867f024d427615880670c26184405890550cce0e5431e838d0d460bec11a509b8122028a832d0650d4142660d18126a12f061c83e50958ec61a82838d0710cf1424e3b28686a12303cc0b8508f8c2e185430982a9055a423604a81f904f1422e3b186f4a1131a1c843c7650cc942160d986130c22420e1d3838ea103184c308838f018a0e54237907f838e02c48298690a0fb184c83dc09302fd41e63098611072541362e585bf00da01bc191904ca0ef02dc16e43a58c2618440d983a5071d41d605890738cc641c631b8691039141be0dc9036a0db19fc835c7450d4941a6093807720cf19e4832c7630c99418e3b28670a0c3184c82fc09504e9417632186a68e7f1d9c39f50578d4e02c4321866a8447184c82b421f843e007c111505b8126415a82cc1f30469415e0808182a0ab0b3405886c320a71d8c331505188fe11ec827cdb31fde3702826c6130c2202fc1c9504ba08a343a824c6130c22411e05b8392a08b07dc11f504380a20212820cfbd0bfd40fe30a85a0a07b01c41e28412a077008481cc033043940de30990358126060a819c48b09ed3f062ee8fc0a063184c308859d01860e3a325c5950c5d191e19e86dd0dbe192c32386cd0eaa1b641798601049a0c02808d0110db9080e10082030ba540be2f8902d8baa0cbc305502b8baa133430450298bb2187a813c5dd0c51402e80586dca04b1d5c811c7670d9d19263ac86490dde0e62810c5f5203f1754196860aa03b07f401a501b8c961baa80cc5e90c511b5e3b586d6a02f1364803501583ae04640c846d18da20e6c32486eea0271da4808c76b0d99403e170822f0601403630885f10c5d402e3b58754a013039c16e50078baa1822802c1e10a05400e309834706920bb413945178a2e174a800c75b0da13ffe16d80c48a2f00bc01885169ffb0d5c30f4ffb8bae12a27fcc5e906ce0c027fbc01d00620faa7facfe71fe702540fc82729fe30dec1a34fef812e12141e6845c9fdb3fb472584251c853fb67f08e4f085239027f5c2cf1fd31a843b186c28697184c1a8834a9fcf184c1a54fe5816e02e42774fe386aa187a7f0c43b0846391a7efc071081d00060048005000211cc21184b7080204a47eec6fb1fb71d1433f4fd9817a030401a41fd83f607f42e94fd780e212142074fd58b423f4e24780c49fa306d42774fcf8062047a307c4d30c1d3f362ea860e9f9717542f8860c9f9301ac072808489e31d8c38444ed89e2030c2764fc786b2187a7e2c6010a463f0e3ab872b8ece1caa7e0c6011f7f189c7dec7551f771dac3b44fb98bc6180a7dbc49d093e00d27dac2e506be0cea7d9c22f04b9) (ReplayFast.packedGroup 6 0x16fc30a81af206e425c011914f064e456c15480e7228303141208d518b2e40fa55eca2b0d5e024c55e81af206e425c0179166957b25cc357822318b628ac89280930c8e0bec4a4806300e6185c2e585bf0c2a448c6548cb30bba03440ce9169064e08948ad82ab054e44b416181631856130401d80eb0c06049c3ae86790e961d8c355864d04ba15bc03c4a2ba24a25cc3578647129201cc6a88a2b157a32a4194914122d306e48945141a272339c3098cf1228244d4674825b058e1bac54389f10eae0cd4877c76721dd44d604986170c260b7405b80e102fe2bde81b80fb032d2af635789731aa244e404989490c8e184c0d7817f212e33b40ec81d7157a33c48a0828305ba33a255ed085061633a41278ce2945735444b98ced0d5e448c0498613035e05fc892864712920cb40ec8af7157a2bcc5154d518d5e191c4e7821d1573088c2e585bf005e07dc837832693cf0b1c1ce49cf8126185c309801d00b201540c08183035e065a4b9d125139e252412c82550d5e191c03986130dd61d643ad86ef12e62ae4654832913ce27c44c7c361073125ce4a48259139e1bac3ac875b0dde095410386af0446024c3238073038a06bc6a89037212e00bc8b3913912e6082c1ce89f1226a0eb469849738d5e024c10381af212e40dc01791670c2601cc4a48647044635444b9898515e60ca44c749cf9292081c35782230126191c03986110c26448c0d79037212e00bc6a88a190416459c4e78985139a2bcc195898ea2cf185c30a861304f20aaa6a8c5cb0b7e0c848428d50a2471abc3238073224632a41968a2aa247449432386af00e632a419683291292184c57b8abd15e70d848914ab99292096432386af00e632a489286eb0eb21d6c377820f04aa081c19485b70b8e18543098af307320d842978ab8a2b7184c8ad4af38b6e171c30a852f15e544963088b7ea2470b8c892833d04aa406a654c2230b9616fc0b088490641308e3b686df8ece1b7a433c06301a206740e3812721761a52357c86718461abc6548ba48d5f25243579123192d32a60a98c9a8d5f219c61186af02aa053409d8ca918a62e5465591658c22458e28184ec8d5f1abc5d248c58df2100a357c6af10ce308c0ab8c9a8d5f32a446286aea2c30f1420746af8d5e32b28acc6b70e46198289fc039007a2fa4444cc8f0d8b038414d82dc8d5f018c4338c230c8e0bec4a4825904a6326c6478c9300b207dc187830b043a314c64e814f04f60a6c14686c519162fa464a90b101a200e415c80790c9a1d8c33c86af024e004413648678c8e0bec4a4810d19360ca4433814302b205746298ba51952019401d8889193a06a488e86790ec619348918c9701ce0b74462807901922fa414d8c8f04b232b2462c44119592226185908522b1219e8b08617021a064464d86470652219a43dc1471749219e308861310ce2224462887b05c60d8489f51618c2e04340c88c8b0c8e326c19489490c26219c444887b072e449464e82490616324a8afc09101c20a6c873515da2a61bba8adc1ff04f14566649824f192d440e641862319112e4614d80a495f31d2c3554a2d803a012c0cb81808c8f191c516861114ce0dac5bf4a778c2e05340a983b08c8f191c516c6131551276630b80b7035e2e4416e46dd8c22184c1d1838c8c8f191c4ec8647129216dc2e3861505c60cf436e876b0d9a0bcc103820f0a5e29da375c5dd0c01191e37582e515f2081c323910313e1191e3238a2d1ac941e60d9908520de425c017801d211e0872516d0790372326a323ca2d0bd225241978b7d0c8e2862866c0930c26060c0bf8617005e007407d8b9104392e5625a84dd09fa2d6a5c8c29b032d2be6172894914320cf436e876b0d9a0bcc10785b70b8e18542978b708c8f0b943234a2d85ca25243088af9172a178c3238a2c95f31bac3088af90c260cbc6b2913719351bae4a485b70b8e184430a8613072a0e3437582e5067a1b743b586cd219a28b41798207041e14bc5c850cd85ca0cf4370875b0db625248668ff904a2363a8abd0bb0d6545562c285a28dd718443098395071a25244ec82e3067a1b743b586cd0dd60bcc1cc82571b1d454e3ad8758a2a332741118c6ca29f4214847514d86520ec28a5cc692293088c64d514785c60bd28a2c45d1b09450e13c8d369487184c52151418c22184c4c289cf06c2263a521ca43150d29ee033861320b208d48688c9494871844521835f06d62be2521c61114f60d84521513fa0360cf2866d0cd20370e6480d86dca27b0b8c179513b9b0a11f46c851398126184c13a513783720e4a89ac263075a425c1418bf9050233a2899c1af212d44c62ae8fc4844706dc111512d8126184c896512f8126184c01c803b17fe30e4896c0fb03120602866c2e506d60cf2338c6710eca193a6becc950aea328a1d2d03f074a0b0c30b85cb0b7e184430990cd07260e3c1da8d7d0646234c68b824f02822eea6bec6130c2243341c78393074a413483083191afa1674120846f091e00bc83790b1216a1844309839306320e3c1ca8c6900ca34d46b982af01b60b426bec61705860ed44698d7d0b2e038c3cf80c4a25718542d450cd874a418416186170c22184c0618199037206f40e081b30b3a42c41da90cd0a9e0e3417d898b1ad635e4469847f058a0b2c6348c9b097603cc8835109855e)) (q (ReplayFast.packedGroup 6 0x1ec405f8ddb22ea411406180bb00c601cc67e8fef08ba33e41db83c7097633d420051799596412c67351759bb62b2c17d87b1035e06e40cc80c3017e02ec11f803308ba33346c28d3f011a0ae485582591b7d376e56582fb0f6205b40bf81af037206640478ddb0aea34dc65d82c12096339c85590b384b2352a825c0bf2089376e17d87b1017e018c6ed90b322ea14dc204904b0a9e411467c504b85f602fc8255175818602fc30882470b3a07dc68750b3811e2b2c3d881af03720664061861122ea16740478acb00c614dc204854f1b06332c8598d3ca2eb364466f8d4f21670ae48554ddb817e018c11f824503ee14dc20490b31a1e09646ed50b38a9e33e412c8db093b3108420147b1844606ec6419171037231b40568c5f1596318c15c81af18ae03440cc8063011a02c433587230e8e199c3a986f90cc61d8c326816d02fe030c05f80bb0f6242cc644857518ee117401989d90a6e0902859c0c300c618442ce854f0a6e31cc643842d21651ec611181bb190645c40dc8c6d015a317c5658c63057206bc62b80d10332018c04680b10cd61c8c3a386630ec61c2405f87b118b607dc120853713b232242a78c8718e631ec216849293b3188c2c947b18446096464340ad82da05fc0d781bb0372088c0cc80c300c6172c2df86110c26089419380ad22fa315c6368c8301a20af48b887b122ea27640588be50cc6199c01c87630ea6196435190d10496316c55c8c6303e608ec29b859d013632241338623146d434605d861320b208d48688c628f63088c0dc917d18da0af40d78c5701a202b42e585bf044a0c9c03186170766319412783970f6245e28bec1af00e645f48c6919781a243e465e518da2fa02b411181b90b9616fc112832702da05fc0d781bb0332030c031918d049e092c6a98cbd19d245b43a28697230e307a8c6c0ad0332463415e9068a32b02ec3099059046a464e8688cbaa0d3018c85f87230d4e08d4008800720d146468688d46a17f018c32a8681217d463e2419050a2fb45f405682230372172c2df8225064e23f28c6c1b9035e0664031912f198a034403b918b8ca21d4c8c4c695039145f60dc82531b1e45f405682230372172c2df8225064e461e308861314d60d845185185999a3fbc665517d835e092c129917f22fa460e6858ab91a95460665d8ab9196545fe0688cdca2fb02b40b6817f035e06ec0cc80c300c645b43a2869719ba307e0cc81c6815b06e460f82ff015a45ee1298d8e983f06bc0dc822300c6185c308861318ae31b406882bd183e0ecc851824f072e45e43de836b0fbd45e611181af18ae06e463683970376320c8b8819922ef02c433187630d860b4a60fc22313b22f9401c81bb190645c40dc8c6d057a06bc62b80d10332018c8ba80b10cc61d8c3488659016e071c04d839504f60b724ecc2230376320c8b881b918da0af40d78c5701a2066403191750162198c3b186910c9a44b460f803b00ee092c62d89d922bd45d6046808918c645ce88e8be4a2e311ec23f8c771fde31ca056c1af0372018c17f912f198a034403b864d0c9e1d8c3b286630cf2196c8b880ad05620adc6a98d372272447413d809b17fd45c60dc81af198a03440dd8d8d0332018c8b88c3901d604a425d8d831fde3614047847b016145c60dc81af198a03440dd8d8d0332030c05d8063225a2ffc04480b108f611646c250a39aa60bfc63249d9835e088c0cc8c5b18ae428c4ec516f833202dc30b8615055632cc85182dca2db0adc0f9808d0c2219a435280b1047614dc2c4859d20a237628b5c6110c2644da8b4c0f30346023419b82ff02de25cc85d8688a10f005c05890870c71459e39186b699d3184c674908d1a61455e18686dca28345046574ab983f22ae28a0c3371a9d449622e8d56a24707e415446ff8dd21bfa88ec0910c260a4413a50a783f20872844c337186702c4844816e985702c4278c49309e2198a5f0c0d1019232dc8998bf495f303b40758c930446317a579c613223a049c04980e903012b2e04a915a957b45741ce4ab98c2602541468276950f44440e34a2b83ee429a4f8c063019227c24fec039007630ac5f0915f186527c604d8079221e19724b9c0f3024d1da619b826a8d57039c35546cf8c22184c367475980de4112367c1b9071d1aae0d79037004600bc11180930b9616fc8429141064d09be046826a82ff01cc2e585bf1292191c357822312e644945158abd1572459c8918ca9065209bc3558327037243340bf82531a251aae4a4864712e644943578a2b157a2ae48b3912300e632a4194826f139e08842db86150b8e14b42ee82230126184c112806f0d5615bc36786030982058c07d803507ba2a545658af313f91b3e3ab87590ece1d6c36786ef13e20e64309836115511aae375825d15f21d72137c25b049e34b43758cdd06161d5c6c78767072e1b3c4f8417f8d5e2af43238ab900e628ac8b38ca90446172c2df817f22520c9a0bfca2b157a252432386af12e6449455c91670c2e024c309817f206e03ec0cb829501d201cc654832922461bac3ab87670d9e27c43ae874b0d5609ec11182fb00c60894185825d01a60b143b48c571976331404681a906c2049c8ab826e8ed31bac3aa876b0ed20e5c8a88d371f82409c0ce8127011a120c85e49f18c262a1c89e89f0a2cf088c04986170b96) (ReplayFast.packedGroup 6 0x184c0e387fb0d2e0cdc3a28d110cbe2fe413a47fb81e6022c162816e8247071405680d10332030c05f80630c2e0bfc64e89cf011603cc091819103261fec0e3805307661a5434b911d0ea61d1469b863b0ca219f433482b7025202c443e8079002e10641fd83b7081e360a43ec0b7017600f45c88cf082470bfc43e40a18c22184c1ca80a105f60e3409182ff0ff621f254ec0ad193a03cc04581c50242070c06880c3017e02ec031861100f219343b18635002e0edc22e84ed1b0a140c1dd83bf1b02360c222840e90fb21f454e80b7017600dc01c80a317fd2a76068819900c6462c03c49cf8176184c0f681f322851fee309861105f60e3417f80d10332072434a87530ca21fec43ecd870832030c05f84270866360c8b08d808ff7185c0e280ad0326184c30882fb071a0bfc64e812103861374068806300f201fc01e824f139e428a162c6870eca1a4c0e44123872a184c30880a105f60e340e280ad0c2e34641af83670246064408c8a9c82471844309887c81430e540688121015a06640318123048e324c04589730cf219fc3b187450cb2193433487fb01620284671803d00ee096469640a181a202dc05d8063058a01dc01b803917ea457c0508d13052a4422162c0ad1926022c1ca80d1016e0b14689915f05ba2fd45fcc27b111300e404d47fb8b9616fc5f88d2903820c9c8c38d18848f0344056819917c2091c64b87fb191e2ae464a82b720d2094c65647fb81a202b40cc80c300c6184412581ef20d242fc15f8723195e1a9c859424783322f843fd80d100c6022c4b986790cfe1d8c3a2864d0cd21a944448bf9048e00e4125807697c3034412782b120d12226031819912e619fc3a286a50cf21d8c32680d1018618444448be120d201dc15f8007007a2be4859c239189314dc2ce4be18496094c8c14af99a9e2ae4687488980c606644b9867f0e8a1ad435286690116034406180b70c2207cc15b80b1047614dc16e859d04f609b4135916d0b120cdc0e08d908ff703440cc80630ff6022c4b986790cfe1d8c3a2864d0cd21a94444824f0496094c12386c51a15091e0cc80c30c2233a40f982b7016208ec86385370b3a3582091c395038a02b430b8193048e1fec0458617038a02b40c980630332048c3fd49cfa23a1b146838ce7038245a4678488981a2066406180630c2241a403b82b1056e0afc003803d19d208e488e85370b3a353a3fdc0d1015a06643fd906905620adc64b911d19291fee056824f04961ec64448c968503030c05d8458848f02b40cc80631926022c091c0f312e619f43a9868902e102b60cc80c30176172c2df8613044606e40dd81af015a1ec40918247064e34646948cb72336344489c827904f600cc22e8d1f011e461c8c68be1038e219c34b8af90e8a30bc32f912d01362fd2123c7b1035e06ec06180bb0c222b2c123840521660a02202c08d011e18f425d84ff0ff50a061238acb02461ec40d781bb0372066403182811a6e32ec06889cf0162199c2028753000a430a4e7cacb0186184430982c11a9e16742a784ff1a7a12ec5af836d154110160d78acb197603440dc8d37016e198c3b186590d22307c1ca83971a620b74624827b01350a064e781230f6206e40cc8063050200148978127057242f2140c1af00e60a048cb81b90502412c0d7819900c602c43318c490ec61014348827f039232f2825c2b9055e354a140c2470f6205b40bf81af037606e40cc80c300c618443098281139e312405882b9057609a46c8859d0a9e13fc6c18cf589762a82624c1230f6206bc0cc80630cc6199c3b187530d2219f409380eb03922fb48968c26939f06bc8be4281959605b40bf81af0332018c04c80c9080a09ec13282810162198c3b1869122de07dc4e7821c880b032412381230f6206e40cc80c3017e018c04d89f10cba196c20c87530eca19f4332812b016212ec15c82bb1b0636442a78414848f2b2c09187b1035e06ec0dc8199016e018c6c68cd91a8e034404682b9048e02c433186670ec61d4c32c86910cfa307c0938395072e00140758d5d18920b74896827b01363052123c1bb234236ec7f78dad08e6371a091c7b1015a06bc0dd81b90332030c05f80bb00c60bec67a8d291b1a336456580d11a8e023415c904b1a0e00f40f8919d215601dc32687630dea18d48d08dbb1fde11746d68033076e0f1c12380171b3e14dc091842108094686061861108f211f46d68dd9233f153c2ce519d99ea06ec17d80ad1a52412c68382591bad33d605681af0372066406180bb00c6184c67a8be11a3232dc5f8918d2336344489c827904f600cc0fc845d19c6347c047919d0eca196c04d8bf5223a344c1cb82b304aa41528cec6650d2602c41b181c6a33702b48c68bf1037234645f0819900c6023415c80b10cc61d8c3268d2d00f210fc690518d807200ec5fa912d185d45d6031803f087201e267ac0c30176184467a90b388f6120c23f90510b3a153c22c8da299eb06bc0dc806319ea1bd43b1864d22ea00f48598cc501a201dc12c8d8ea16745d401e8cf50dea1d8c3268acb035e018c8c68cbb01a242cc03b51998582353a8c6ccf50df21d4c33381af0332018c04682b9016245f6068917981aa33428baccf50df21d4c33382fb035e06e40cc8063209645e46788cb3011a0ae406880b09bb70e5c1694cf585f6))) (q (q (ReplayFast.packedGroup 6 0xa0682b82368143002c01b8c8322e2317c0ea80ad18a6022c0cc80c300c6184415b82811912167429b80a1046e1a9c391866b01620b4e06a8c7a8503002c62f82b7006e320c8b880ad18a6022c0cc80630c220a0463b857516fe188c63690ed18ae034405886650eca1a1c38282cd88ae004c0b84037801606fc62f80370143094c6434037801606fc0e08c6d0b9616fc193863b001606fc62f81d5015a314c04581c118da0af40da8c5701a2172c2df83270332030c0318611006e08dc29b82cd0b3a3194644854318e63fbc63b847d0162198c33287630eca196435880a118c60cdc2ba8270859b07540568c530116315c0688c6d0332018c30b82c30766290c68d8c890b123fa20eac0bb0c2607b40f9827918c500de031800b037e070463680ad18a6317c0da8c5701a200dc15e86a10ec61b0c0ea82d3214507560df800b036a315c06880ad18a6022c62f81c118da0af40cc80630d4e1c8c33580b10d461d4c37286b30cc2030c2e385bf0c22028463181f3066e0dd4138858d191216742ab8c7b1fde11c463b40a1815a06fc629808b036a315c06880bb0c2609d488e827b11122f9201bc08b057a066406180bb0c26434435386a30e461d4c33586e501620dcc19b8c6304f200cc22e8c7708e231ea005c19900c6172c2df8121006e0284328800b06ba0af417f8327183e1b2453d80c903aa06d435a919517da1a8c88e875319761b9416641d586ba048405681c305fe091c0ea8a6294f7066417f82bd183e41a235ac2ff183e1b241ae8617036a0ecc35a46c9857a02b405d86c914f61a9c391866b0caa02b40cc8063194a32b406a8475087e02c4001807a983f02b41298cad04a6092c12782ff057a066406180630c22184c0458c1f197a45fc8c081f3066e28dc1b986e50dce1d4c3a286a3223608ec6248cde983f092c12782ff0c6e0cdc6748c1f075a091a60fcd35157233b231bc6131461002e050863722f602b431b8c9d006e33140508121218e307c3288d251aca002c48b4fe9857e018c0699176801702b464e808b139e066405b80bb00c6184c0e683ad2146034c1588d1b1b22120c82a827b04ea34dc005827d17fe439c6784d1b8562030c308859d0a6e08dc7f482d28c6f048401b90c7183e194405080ad21da322c85f8d1b0c6e0ac415b8cbd19761b1e16b90608c6f02b4645808b0332030c05d80630c22184c66083a3197a034c31b8cdf0b3a14dc16986c70ea61a8c11b90cf2325427613c8cba8c6f32f4241909d0c6e32ea85fc25319b9194601b8121015a194486390bf193a43b464550c7836a070466250bf8ca2028401b8121217e094c6c790ed19b942fe09080370ca2307c1ca80a1018602ec3098d1b1a4a431c15882b7217e428a208c411083201ea863c9cf01e6018c87f82370d4e1c8c86350ff8186184429b859d1b2214ec6c750c7811606643468170a1871d9c3a785b29a4b273c0cc80632186349411a50c3818602ec30982b1056e354c85fcd3704f244740198bff08ba361c835c4631b09346e07980a1006e048403186110c2643b41c682fb1a36333483582b1056e32f465d911d21672fb42318cd0a0d7018c0cc91951a4b1a9c391868112e5346e0cc80c30176184c7f7845d199600cc25d8279025a32ec33f82b720d6416260fcd8d21da3362328c0a10242172c2df835d064e19425f0c6110c26241447ac36111e91ad604582ff057a066405b8063036a25cc33f87450d4a1ad48ca824f049632f48c082dd150307cc19b827b04d521f63b1870909251b2665581b51915194617f9186814300dc09085cb0b7e32dc87683271a32028431dc6110c26461c1af83671559028601b8cb7036a34a45f8812121da34642e585bf064e02b4649808b033202ec03186130142344413a827b048e0b5c68980d305660b42123c6110c2628f4574836b1501028601b8cb7024243b468c80ad1926184c19b8a81024200dc65b90ed1a320ae40da8d2917e207340508d1302470eb468b40a1815a324c0458199016e02ec03180d305a209ec13f827d17ea439c67140378142048c12380370c760bec36e8d168c770284091824721fe219a01bc1230142091c06881990186018c2e385bf0c22344c81f859d1a5a155c12d8a8700fe01dc8ba8419088200dc01d8d1b1a4a30bc1e284a707d5091e0e080d1015a066406180bb00c6091c43e8be1183e1a5434b87530e8a18ec328867d0d4619a436490b300ee093c1158227192e357404580f30162005c23d83b7224942ce06881990186018c0018005025242cc127822b1aba02c423d90fb1aad42ce06880c3017e018c03f8419216633a46ae82b7219e12ec29b84151aa942ce06890b2983f034460f50b385620b4a5f0c0d103322f8243ec24705f6070406881990dba35e443e8ced17c32a1c5c8487d815a326c04580d10332030c05d8063157234d483982b7016211ec22c8d6e848f02b40cc8be110fa325c64d83a3048d2e46031824b007a01da091c0a1015a048c5c8887d19392e460cc81231722028406882bd20d2094c43e80ad19592fe616b83b29723048c05680a1192621f60798866859b0cdc1b941238142048c68c887d17ea02b464980a101a2066405d8613038e1fec34b8369066e1d1468886c904f209d488e81f904f6344c6718255059921f60568c930116028406881990176) (ReplayFast.packedGroup 6 0x18442ce8537001602b456590b1033202ec0318a7b0fbe352c6e582b9084e02c433387530df2116420183bf1b7d1f7e53d80c30c22167429b80ad00162b2c05d8063085a1f7c6718ce9080e100c25d83b7077e117463b81b1199933a685881990c22184c37c86fb0ea61d14333867f01620ae465d8c950362318c07984bb025a0dbc1b48aac99c7018c05d80c30332002c56580ad216218442ce853714f610b45f88ce3036a124c6e34ce38fbe018c05d80c30332002c56580ad216218442ce853714f610b45f8849319a11f7e03180bb018606640058acb015a42c4308859d0a6e29ec2168bf109261f7c53d80ad00162b2c0cc8dc71a8232940df83370ff631ea3efc1c500c602ec061819900162b2c05690b10c22167429b8a7b085a2fc41ae80bf09ba070c2498d4105721f7c12c8d011ae60c3c8224bf18e1a1c443a986e90df219b420180b1076e0efc15c845d1a7d2ba68588c95194a2a7615c8c2a94f744ac00580ad14f632748508c9a94f7030c308859d0a6e066453d8d8f1b9606f40e08427190e2ba46eb4a7b818618442ce85370332018c2168a9d17e2338c66281b118da03cc53d4ce3a256002c85081b319812fc68638d8d0366336254ec42d018618442ce853700c62fc426e81c10ca2361c54e8c1f88061bd643e86f4953b002400a8a9c97e344ac0058bf11b1a42846bc4bf1885a030c308859d0a6e06640318c1f037a2fc4574c0f315d1307e06180bb1b0e124c38687530df2100c1db83bf22892fc60e2912b001602b40e190a118d12ba60318a7b897604a47ee8406948718448cf49d9866e004c0ba49cf866e03cc0ba4889a1f6368a3efc06321b11b267f78dba8d8712ec88346519b1a06fc63640a18cc602c201bd04b056634da005c0a10362002c65b80d1015a324c04586510332018c01b8d2917e202c433187630e1234b46908271887e124a005c65101861844138859d0a6e02840d88037015a018c3618cab19b2022c068800b0d92030c308859d0b8e16fc2ab8dc71fde11c46dd46c9833202c433387530d4602ec3098281219e4642361c65101861844138859d0a6e02840d880ad033202ec031861300161b0c64580d10d921b9413c803303da1174140808f19451b968588c9503e60a02364c47b08fe4302361c00b0ca2030c30882710b3a14dc05081b10332018c04586c30d9245e4140847b08fe4612364c0bb0c2607b40f9909c8d87022c005865101861844138859d0a6e066405d80630b8e16fc30980d10aae0fd47f786c303da001c0f982790c7a11ec85446c3850211d435ac47b1b6d002e00580a1036200dc056824f0496094c6568d5f0c26342c27f8ab91a961a9e19b8aa280171944061861104e2167429b80a1036206f401b800b0332018c8a88cc5139e363404580d10d4e45ec14046a788f611fc6c28fef1b05194605081b1037a00dc05686170ca20af415882b71a6e354c88e8d8f032613fc129883a8ca302840d881bd006e02b430b8d1905720acc6888d13223a2ae4696819319c613fc12c883a84e302840de82710823104415f82c11a31104669782bd1b2109c632880a1037a00dc05681990176018c30982711a5e32bc6c88dd920a2022c05886630ec619342088d4f04f207e45c88d0e882302b4657808b0332018c82880b10cca1d9434382cd866e05ca138c651014206f401b80ad059a34a46c68cab0822351c19b827108fa1204271d0c51b7509c62088d4703e602b4655808b0332030c05d80630162199433387650ea61ac437c82710aea36ec7f7845d1b5a0edc1e3854313b2367a208c0ad1956022c0cc80c3017e02ec031861304f200cc0f681f908ba341c6dd824b007a11f414080b10a6e150c3318dad0ec61042166c651014206c40de86170c22138c1d982cd0d4e1ad465b8d191a26188c36146b58d921ad4127824b19d11b2630b81bd03620ecc05d86110c2607b40f789cf04f233a43118cbb0d870e5c57446b589060664031808b0162199c3a986a30c2e06f40d883b3050208d42a182fb0d6a14dc06180bf0176184c6c18d3704f200cc20b46b58c4618ec3088ae88d4f185c05081bd03620ecc24180ad033218446498c9d1916325c311824f072e1f7c7f442cd814206f40d884e3090602b40cc808d059a324c64e8c8b192e093c1cb8fe889c7120c32880ad0332030c05d806309c605fc64986a7216232546be80b10aea3fbc22e866721d232841db83c70ea6327c37c89d88d4f02b40cc80c3017e02ec031861304f2447455c803303da2fa464780890072092c05882810cc614dc2a1876319421046326841089c7120c328819900c6022c05882cd0cd21d1439086630ec6196405081bd0d4e188c27146a7811602ec3098d3704ea447413d888917fd138e0cc84e28d43188c27142cd890619440cc8063011602c433287650e0a1a1c05081bd018602ec22c808b090606643308d850aea0b32330c6110c26188c19b8aac8ca302840d8917c86eb0cdc1b9c5751551028601b800b015a066405d80630c26314c62f8c83011607548b880a118c609e401981f918b6092c1b98c89057e0dd414080d3019245cc6324375818602fc29b8543082e31ca1b9c00b015a314c01b8c830176030c30980a118c609e462f81f918b6092c8b881d50116066403186110b3a14dc1698281057a31b487684ff1285)) (q (ReplayFast.packedGroup 6 0x139c271840f1b1a34646c181a700e2002c6278d8f1a6e10fc15b8d2889c711d423884e2881f139c004800b153a10444098fef0116069403180b10cca1d9438286110c26306421e840f0cd60cdc55689cf034a022c33287650d0e0b1431e81451ba5103e20c8071076e103a60cc6650eca1a1c33187630c9a0694045806318320cdc6928174939f343c4e74c199fde19ae33487450e4206943358af8902718443098dad1b66188c5568813066e313c69e4a9d834a022c005806306ea01c47f78c4f183234b4688843f153930660d2808b0016184c15e8d29087e36fc6a58463066e30643e180e1018934a60318c2a98b7018c05886630ec6193403d80070501313e309809504ea30be16c80c489cf00242738c159b063fbc2308d849587118c5ff4a819a6e27f6231911d17fd273e3118dba8cd71a846dd8d47223a3052273c00900c640fc0d2846f011612242468da31a3a0af405886650eca1ac415e80b9017a022c22f84631b2a301488e80571a7a2a0405240098116018c1fa8473084e00241ba841109ce36340d38c2a89cf0fd40048375082211cc0458063034a2b0c05842d388e6124a162c4ff0c261a9c57c4009884e11cc04580630012363468c81a7058a104461542c588e6022c03184891b0a0b14683853d1b1d0b1637c87530cce02c423182b717fe447469b4009884e11cc1fa82c30116018c0d282d30822124405886630cca199c3b187650ea6193434386f90cd60b14273813900f2002401d9051189e150c61744e7818205b400580630c2e172c2df9125026e0c7c09e8079032200f44fe42c58116069403180b10cd21d1439086650eca1a1c05e816d0c26139c4e782c5157209e425d8c5b03da433c62f466b8cce1d4c37c80bd084e11cc031866a9587109c23984f085a712240d284730116018c56180b105720af41698d11223a2fd62318bf495871224060842708e60fd4005806300e6172c2df86110c26199433387650ea61a1c37c911b080241446439125225a04dc228831f06522a3458c83611585321e643853d1a5212ec62f4c879bae12ec643512d8182172c2df9125026e052c18f5125834a022c0748170a23706940458013077e05d419b82d2a17302c485c8128a21305b430886130336448466283190725440e07090e88deb11cc308859d0a6e1bd287fd0851b0d117604b845c8deb1bd420350ed8916369a874c06f0189439e606911d1a810dd62e385bf0c220dd26c8c0630c22167429b8d911b9543662478dcca1a3002c86550cf80c6150c1258280a0670b0404581a500c602c433387530df2002c3088d3f1a22433c8198d3ca19f150c6838d4095f3198c3b1864d1a9e02548ad8d2f17222be2857d0af1b46431e2388da6a15f11e42398db6a14718443a3c48f09ed19ae20083b708b5164e058866b0e461d1c2c95069891243ea6c8c2530501341e2388063077e341a4ecc6110b3a14dc23880d50116018c15c80b10cca199c3b287530d0e1be435189d920a236b45218d291b22375a828c0631a0f109c20142c580c6184c8ad82791a5207e415e82c51a0d02b605680b09b633ffc1d1904c9b23094c8674d25800a01e2676c27d074930562318c148ff7184c04a82790066122422e42d380c6184c69f8db7012a456c06a82d286eb155c2ce42d384f2109c68f81f9057a33f4162c0b1049600f4056c667221e01ea005c0ad058a035465282c501aa002c06186130ff606cc0da82d321f6337c6768d251b1a36ec1ba8dd89a4b33b406190fb0ff606cc30886131a4a2aa45568d910c4641a26c8c0c300160b1406a82d319be3732692c7fb03660b1406a8ced066e361a676c00b058a03545658d4099bf290c6d349cf9bb212ec64442d38ff606d40d881b3058a03540058acb05a635043098d871b8e0cdc25d8a9e8ff745f416247df83ee0a6c85742c5801602b406187df058a32847f78a431a490b163ef80ad00162b2c85881990186018c16281b1036606d467190a3016219943b2868702e233b4828463d9912273c6c842c58fbe02b40058acb2162066406180630c22184c6d881c1037e338c86382c51fde18f467686870eca199405890c522760cdc5568aa90ff6163466f4ced82e205cc079833718d918f6061800b0fbe070467180ad159642c40cc80630c7a33b405850c78186002c6d88a43058936c66d8903ea17f2b2c69a4db180161f7c85180ad159642c40cc80c300c636c485f8711037a1ba4671866d8cda02c2862cc8908fa31da162c1bf03821f7c056800b159642c40cc8ccb058a4302671cce305720aec6c18a431b21338e5658d371a7a290c6714ced8cce1d4c33e86630ec61a440e0800b159634dc6768cbaa18331cc69e89cf1b0518f631e847d1a9d42fe895800b015a070c85087df0186290c6b550a3818642748c78dad23421b2284eca431b5a11d46d34db18fbe002c0618271948636c41388da6a0d315d46c2505181e6318a273d0b10c22184c2738aad02ea03cc88144e7a2820cdc2734fe9816e02ec0534d9f80c604a26bec6a11a8d357e00f82409a4b002c56580ad1a3705fc689cd7d195d343e2ba84569a1702dc05d80a299db02b40058acb192a066403181bf18c625cc3fd8ce986be071a273cc631a8e12ec31184e699c70ae48cc4a7b85f608fa3efd03f018602ec3ef847908e611646db47df8186) (ReplayFast.packedGroup 6 0x88c0c1808f18f603a425d8b55153e0db422c46618012123c322848d08de030405e8a7b0016018c30986611942023415c8223030602c463980e90cce1d4c33e812713b20bfc68e40a58012123c322848908de02f453d800b0c22184c0528705194636ec04682b90446060c63b80e909762d5454f845986d6441a052c6c315960024247864508de030405e8a7b0016018c30980a50446060c01780e9048214dc68384590df60ae43a28d4718c619fc60c40a5811e1b0c56584270012123c322846f017202f453d82c300c6325415c80b108be118c3318c9f17d21d8c02b80a50c9a0b5c656913f0f62096403d46c38012123c322848908de02f453d800b0c26321c68f8705194636ec15e808d0d85321e004848f0c8a11bc05e800b0c26338c1118183005e09e464382b919fb0af46884c87877e023c2138a7b00c6116405886670ea61be4643840099c70024247864508de29ec64982bd08b2305629e8cac97ff32945fec09320fa060c01180fb0f871f0c0624a7b8012002c06880c901aa3344606909719492766004800b00c6184c6508223030631cc01780e9111329ec09346c38446060c63b80e905fe1b0a3e1c0e101ce065a3e0c427097601e4200879fa1161932330c0090016184c65086611a791c16004800b0c26328c69f8661a192060a322c1a9035a320c1118caa8c7734fc55c8cfc88b3018c04786451a0d002600480d301aa356422c800901a21c1222cc00901a6032406a863b0c2635646c38dcd21ce0cdc3308aa91b8e15d46db848708b119ae84986f68c77002406a80c901a6031c00586131ab2361c60690e7066e02443e080c5091e2434004861300ea2a3467884f189aa13ea123c63b048d0dce19b82ff146105ce6ae84bb18c90026895800902e611bc138837304e211bc23c8459a1f636da138c46f08e611dc238904f148622220b9c009001609c40b981a521fe44221b9ccdf207d05ce138800902e642846b942c5891e371a0b9c27100122b2c031808b1b0e05cc6a042718012002c30884f104e20694884908509ee273a138c271001213c416290a121a235e2162c2711a1e002c3088613071e421427884dd09fe33c46d882d7101a099c3cf427189e20024045800b00c6116467180b10cc61d8c38482c504e20dcc6c690e31b050dce565800b0c2213dc3098dad1a8e37647f7833706e636ea162c08b00c613c4004845919c602c433187630e1219ac1628c148cd713c4138800888b313c4335903f00122b2c8688d8d0c26351c4ec833708b236ea335c66b207d0b162788009159601bc0b6800b0c22184c16280e7018a1f0c40b862322810b1633487450e42137435082c48cd7109c2788009159601bc045800b00c619ac5f88cc501ce0314048809720d62ffa5f8c4dd153a30aa335c00909e218442ce8537159601bc045800b00c6184c5f880e7018a025c3e188170cd60db40584bf189ba109c045806309fe2fc222cc7c308b12fc6249880317e113c600484f121422ff481f848d1ad52ff65fe903e9a1f002485090be97fb13c400490a1091e35e427880090016184430983930632123c84284ff06ba4424565808b00c62ab45fe80b119e209a45b44cf18c262a8a5fec48909e2002400586110c260e4c18c835d210a442403186670ea619f45fe8c7701e6306625d812897fb199c3a986f9084e13c4004800b0c22184c1c98319071e02e405e806f00c60efc68384010a6e12ec2318d5f17ca2be616b80a4955b13fc63184bb169d13c6278903e954f351c2458d3c89e30024565808b00c6123c24689cf09e2360c69e8173866e0ae405886650eca1a1c0b949cf834a069c6c644f18116018c27880b1139e2a9c15c8d64954f002456589cf1a692a760e2881389fe204a4e7c48f00122b2c037808b00c613c40588597048a090418781f7139e2a9c15c8c6d1b1e2a746784aa79a96318c6738a9d8976096449e49cf9b1a0ae46a348138c22184c5518b6d16d209a41b68d3689e3109c278466b8cce1d4c37c86650eca1a1c683905122363612004c00b001211bc409903f06ea438c335481388de11cc86584e2859b0dd481f4009859a184c004800b0c220e3c84290cb09fe200c6d8470580161844309838f0746421466042cda07e002c30880090c260e3c1d18d730012421424786c9091a184c0058611071e0e8c1668d6a8d93069c0cd8cd8859b0024309800b0c220e3c1d182cd1a2d1ad615b9058859b00242448613001618441c783a301160b3415b8d6f0c26002c308838f0746118c69a911d17f90b362138d28801300246c3800900161844166846f09ee11bc335918f1bb2120423e86c9102519ae23783751fde1ad46e342cd859a002486885c70b7e184430980bd0916123c24390d921da34846db855b0a862ddc5538b7b0aea0d848198ae305ae09d2166c1a50116018c004866b0e0a104405886690e8a1c841668dc7034a1a82382c00b06ea01c46278d211a820af40f98d908cd70694004808b00c61844309866b082202c433187630c9a371c6908dcd0c462ab419b8d4115722e4468042cd834a022c03180b10cca1d9434382cd15f119ae0d280090116018c244848d1b6e34846d383bf057a02c433387530df219ac201842d1b9519ae29e8dca80130024005861109ee18f6247903e89cf0254062440f866e1f0a004c08b0012)))) (q (q (q (ReplayFast.packedGroup 6 0x36dc1fa8199018602fc0d881bf0f36138c05886630ec61c242498419086245846cc4123801602ec2e585bf0c26222419386e50b9616fc44483270016022c0cc80a5024606d42078a5d066e18dc62f8d21196e0194079847101b230ca31bc1b50c22002431b82ff174231a453dc15f22c529760da80b7017e00243088bb5009613b4042887b89aa140a207c87b066e18dc35782ff081d048e2e585bf11120c9c00581c30246091c0e682d71fd1048e357887b066e18dc17f81229113002c0df81b1111213fc308861314c62db41b58aa2911304cc005487b9a82118c5fb42cd859a002a433c15303210b3606182cc8f6f0ec4123440f97ea3482091c123048d0dce2318ca48017002c13183731b0a2a046c34373801602543098279223a103c1b985bf0b960c9c30980950dcb09d416b82468d5f31ec2318be4881f00241b68bca86e700bc01285cb0b7e051c18f813686db00245e784631731002e005903f06e632741b6864486e7273c1b6d0e302fd002e81f85cb0b7e002c193800906e632745d28ca500d60394207848d06d9103e6498c5305fe05fc65086af19550dce00587b70dca01c4246837301ca0314048840f1b0a2b0c6c3440f8c26103a372c5cb0b7e0c9c1ba817f0dca34646c18d8d18da12ec52e893d045e165c5a946e582fe0cdc372824703ce33c21b9c5cb0b7e0c9c004861317622e841b98bbe8f6f172c2df832700122ed469b8d1118c601ac07282ff10ce12343db80c490cf318c0bf8d3d1a8e1abe25d8a5c8017002c81f42c59a261aba005c2c500da002400580e710ce03140a08ba50012184c2078bbe90cf002c004886702822e92433c00b058a050424780090c262efc19b8aa3028a13ea005c06d014a00244338ba5194a322c07280d900160db61b680c490cf0b14433837521c613fc036800919e20cdc5df80e510060312433c2c5014a123c00587050cc11e6e6db80d919991c1619b86e589fe33c2330cd8701b2331231ec009175203645e742c580122ed40a08d3f0c7a353c23e8d1100ce00245da80e5014a42c430b8cbb058a198405880cb17ee024402586a1a1be028a330c61109ee19a43a287211a9e11f46be8d36858b32ec69f8d4f08fa344403380a5058a02c406c8d40858b353c23e8d1100ce00245da86670ea61be43308aa7077e0b146a08403084605246a246618cd21d14390847d0d4234da31ec009176a05046a08009176a039403680a51976036400590a3018a13fc40140a5814a0ae415b8d18814b33f469b400b891a434c247846f216202c400580a50cc20bec31e8247193918f6237848d21a602c433287650d621a1c33187630e1202e416e827b0c7a0cdc6c38d831b1e1b0e21284928cc311bc24690d30162199c3a986a30cc2324c65081f3182a08ea330c46f091a434c05886670ea61a8c33287650d621a1c24690d301720b7413d863d066e34646c18d8f03e614f411d463d84d60e960088174814b123c27f80090c2e0ec443d8009014a0a0e19b8cf0814b051c5df400b8cd21d1439086650eca1a1c2378d37192a34f46a384e1096644b46a24009814a2a7c00586110c260e4c185838f1596185c574863d076a425c8478009074a41e41414009953e029431e903f00162ba4049806f20fa184c308838f0c2e0e4c18583b503ba03142478319001231940d58d5c8c7b2ba4052800b0c22184c1c982fb071e0e5484286e50c7a198233ac7450ce9198630980930016060c07482230012198443381ab19b1198662b81a1190505fe247837480130024834903e801329ec0528a9f00161844309839306320c2c1c78acb0c2e1984004907d02fe09960ec83b482ff184c004800b014a18441c98073210a32a2004c613014a002c308838f001205fc3618c95055e09a41328c97210a1c146d882d70f351c166298613091e123465584ff19ea3282330c0a5153e002c308861307260c2c1c7806f00c6185c574809320fa060c0748661076a0774062846f111202c4046808f0e092226052800b0c22184c1c982fb00c6199c3a9867d024e029400586110c260e4c18580092295198630980930016060c074802f014a18441c9831905f60e3c1ca8acb00de018c84286e50cc202e4237808d210202c44448c5695d3029454f800b0c22184c1c9830b0012326a367c6cf22d60e8c1914a9fa2560294004800b0b9616fc3088613071e0e4c1d191490645276623784791486360a444c0630cce1d4c33e88888f8711f42388dcc8f830e5c0e3445988b232223d8cd571a6215d46b040a5814a44aa01bd04b006e34c2372c6170c262ff2361c0091a351986631886719750296052903e88b315d463142c59a9e150c68840a58012002c30b861314f6029464e8d87012641f40c1802301f61f0c0049151193a44bc031846f0912123c2468d851b1a360c1df87c0814b002400586170c2602945ff80a50012002c1b682c50cc20dd422c90e309c51986004800b00de290c8748fff1942039c16c913488b31844052859d0a6e29ec004800b00c6172c2df837500e2438c6278fff0c8a091c1938223192632b415e82530dc90b161fa8473084e0dd486882c486db024c048809717d2118c65142c580121914565806f14f6002c03190e91ffe039c16c913515d1029653d80090016184430980bd08de122424786450cc2029465282c51b6e) (ReplayFast.packedGroup 6 0x65c0c080e906ea347c6e08c771b760bfc311887286eb18ec04784590f8602c433387530cfa049c17f8d110aea34ba052c00b0446172c2df8327058a024c30b8613014a0db688e8279005e06040cb8a77048d029600582230b9616fc1938617014a0dd43db82c50b6e16fc0af836d0c120cc21b6c2c501ca024c1b6804b15f11b0e1078fc486db0b140af850306da05b432386170c2a0aac361826719e11b0e3088613137225fc1b5897886eb002c11185cb0b7e0c9c30b87b7058a16fc0af83750cc7401c198463b80ca019c62f4375809e3f242db85c70c2a43340618375088e0b5c296821e86db088c69f8d111976447c6318d41011e019c17f847101b202c433387530cfa1a8c09380670c2203a400890370476030c62442c582da191c1118093001218443098bb117962ea45d082bd033e0bfc1358bdd0aea2ed413c802f206e06ec535862317ad09ae04780670012184c5e7863d08e202c433387530d4609ac11d81ed03e609e45da426b8012184429b859d091a2f6c29e8bc68017002c565826b19460b143538ca108f20db431d8acb21623274645819f0d4e32840348c950572325c31bc0d70162198c3b186910f810db61358ca300162b2c16286a7194211e464e8c95057200245d290b1194a32b4212836d0d86322a1b6c069033e0364615426b86da35941b6863704d51a1e190824686db44ac81f826b001600241b686c317950db6005826b0d0e0db4361c15901ce01bc2e585bf0d86007c00d823f04820c846a8877583620312361c5c70b6e1854361852f0d4e039c03785cb0b7e17240a080850642056c0a6823f09561134372c03307e11b0e03785cb0b7e41140a0832086db1a9c3e28009178e0db41df86a700122f1c5e78bdb084a01a419b82b901ce2b2c85885b70b8e185430986c305ba1b1413d8bad0a5e07c43b486b30ea61be4201890d0ac22a92361c009075a2eea343c00b04d600245658bb502b234d2328c1f70441138e098810a874b02dc05c84f684d744ac81f826b0016184424786a70b3a14dc1d28d8513b2361c3308d830ca2363a1d2c00b0d4e2b2c85881a5074a34fc6db879b1b4636fc15c806908e6109461543a5834a002c308826b091e167429b86a7159642c414180e50f8a138c16e827b0d860ae419b86e5074a1a1c6688ccb19ba033c1df842517da100c36286f719661d940f886b10ed11a1e15c827b0d4e1f1407286110b3a14dc03780d901961f2466f877500960efc0f880850ed2106435c86ff08050e9619b82b904f61f140d280b10cca1d9434386b107491dd6680829b18191b96353848f0c260194034877518e606fc87446c38f8a2b2c65d86c31a81138e00586a70f8a2b2c858861104d6123c2ce8537034a0a0c30b85b70b8e18541ca83b105ae1b942978705066e1e1c3cc84e310271f2466880cf17d91f2606c80cb1819138e072861709c51f1623c90c68f330ae40d280b10f8a199c6688ccb19ba1d4c1df842511891e1e30980690f0e1f243cc820d19f11f1615c81a520fd1c163538acb1976350485786c39a9634f406c8651884a01a41df8c1e850700245da863d179e2f1c5ed82b908e201a41df842521ad09ae0058acb2162273c1358d85207e363423d8009177e331456586a70cc2360c54e8069016219a43a2872109c212ec2598c6d0292362a135c00b159609ac3828d3e84d740fc4e7800b159642c432880e50d4e1f14433881304d60b7413d82831ae61b0c06c8cc08d8702c433287650d621a1c33187630e1227f469e86c31a950a0e07282dd04f62b2c40987c509fe273c14180b10cca1d9434386b1139e2b2c4448d4713fb0cdc1d2c3a50ed122264e78acb048e0c3c8608cf1066e2ab2135cacb1026219c35387c5050609aa433c46f08f24272141c4ff1596219c1418d4090cf2b2c06c828319751f1627f861300d234f419b87c48d4f1234521426b8c2e0ec437289cf159642c42db85c70c2a184c05886650eca1ac429786a71a82340419b81f1154a2434106826a8d4f171c2db86150a5e02c433287650d62198c3b1870909fe2b2c35389430c26219c19b81f104d6083455248679a96124c2b68b648d4f184c3538ce68dcb01bc19490448ca300243828bb48c77326c0048159174918de0048159177d103e2078d8489c7219c870446180d6013c042440f88c2361a1fac5cb0b7e0c9c30b83b3048d002e005912a86e719a405842cd828e0c9a0b7c4712209048e23880b101b6036465e412181da05ba005c00b024232746518123058a44740e1c37317d1048e64982bd00ce328c0478199018602ec30886130b3a32b4652853708e2070c55c911d04f2323c5f481ed049a048a0e1cca3194a11c406186110b3a14dc0478c9300122e940cc81c3019e03645f483f51915070e64a81f3057a019c0048ba50162199c64d87530d46051c11d82ff18a5048e06782808243048c005861100122efc09081b514f63592090c1230242002c16681c287eb072c0258d0a859b002413acbbf02b23592090c1231b0a361c238800b1b1e022c09081b10ca2331433089fd1a32019c0048bbf033202dc05f8bf1083210c48218d80824740fc166808b0016066406180bb0b9616fc308859d0a6e048c68f8dbf00ce0af41fa832718ee03cc17f827503e6427c11d42758c2634fc31d8275049a0b5c5f088f687eb)) (q (ReplayFast.packedGroup 6 0x28c052c04b00161844309839301760e348248af8814700dc30b800b210a064c36e86110c260e3469a82d710ee099c42740378016172c2df86110c2600dc19181bd071e1b1c051800b006e048c0528043a10a010a091c5bf0b960c8c00580e50122012c84286170d41029600585bf0b9600dc19181bd014a438c0bf903e814b070c30b800b210a064c3c0800b210a42cc00590850d92002c2df85cb006e0c8c0de904d014603940628617210a064c04786131a6a40fc246881321a621dc134908081470b1401bc2fb006e184c005861107460e3c05b80bb210a185c05281230096054c0c880a28247002c84286170b6e17240c9815f02a612ac45140a585f600dc00583a3210a00245d88043001225243628bad049a2f6a021c617032622ca01bc037001642148ab91210c76023c30b80a515724474830819304f6010c0a98af30cfa1d4c34481c3011e4242021c009174a2ea45d68b9901e6010c065809b02e21964058c7630d090296309800b0c220e8c1c7908522ae448405d80a50382185c0af815309fa064445640a580122ec45da82b70aea09ac5ee40378016184c30883a3071e070406180b7210a455c890863b0586023c1ae8c5f18a6315c0ea8c8308f60b7413d80a518c600dc15b8ae504da2dfc55486b30d6e0ce41cc87530e461bb435187070ece08ec22b874f0bca0f041e185b2814b002c8ab911d0d5d00de047861118c6116415b859d18f614dc06c90570475002e00580a5006e172c2df82230642185c1d782471ac900de052800b001200dc0ac8bcb177e023c0d7907d030a425c1118009176e2e8488a8b99173a0acc03281a9008202c404d865b0eca19940b78bce8163002413d827f22722ed201bc36d0162002c0b69151198a02946a98d85033a0194565803706e902c6052800b001202c45e58d57199a054c06b839702be36e41118c77187e03ac0328ccd224e071c34a87530cfa04a425a91651b7502c6052836d159600dc30b83b3001602c40a9815f050601940d4817303760fd40c18c2719aa336407584b50245060e27e81a90306035c1cb83b687eb11ec8d043b780ca023c83f41838c22184c6ad8d5d096a2b74550836116bd05ce00580a50c2e2b2c01b80b1050606a403280930c2641f40c1819701d203741db817307ea048e094867f0e8a19a409143f599aa12d48b28cd8876f01bc23780c482e7002c0528acb006e02c414181a900ca023c31b800b0c2e41f40cb80dd0c26024c0c180e9005e023c0528acb006e088c6ad81730f622e548b28d5c82e701bc35380c5047e355424782fb02e6356406c91068507023c0528acb006e185c1d9800b0446315c6328397076e0a0c23c90c50d4e31ca1dbcacb00d21f6c63986a708b102c6047822300122edc87c8ba1175201940d48397016206ec5eb847b20fd02c60048223174201940478611038e1a5c3a28669016211bc23d84f717ad0db6052800b044605b41b691511b0a354c6628d190562067431d83759b0e035c047907302dd0db600580a504460fd2091c08f024602c46ac80d719a10a0e1118c5718ca067c31b427181d6049a052c0a500de002c049861304e206bc0c1802f0d5608fa138c0a5001609c46c28d6502da45440048bbf0c1201bc0728153187203ac0428419198a06740328d870cc211c4141823f005e40fc81b86a7018606ec6c18d8d09761bd2141c06505f6049c43e867884e3002c11186170b9616fc13883b10d0d09c600580a500de09c411f802f206e05b43238283003e02dc0af81530066411481f85c90b6e12ac03780850b8e1854353844d0a5e0fc2141c0a51596002c0048bcb176a0a0c2ba8bdc84e30294565800b04460bec1b6815306ea449c69f8c77187e0ae403280eb024e19fc3a28669044631dc0328acb1a7e0234893879b1b6e09c405843778a3e2d5a1bac6150b420db40058609014a01bc072815f0a060ca40a9808508320bec0b686110d4e1134276864506ea1844005822306da02940af84ed065a2b2c15c8c631a9635146a38705096a24fc2b28b5c86eb184428182230b921a9c27687c5011e16dc25585c70c2a0ddc362852f0822030c2ce853706ea01941f883b708fa1d4c333871f016218f466a8cd9096a138231ec61109da1a9c3e280d919be371c25d84e088fb019437c867d0806049c0758c3c86eb31ec62b80d906e9104604986130306103e01883f086ef088c30b8197102641f4061837500ca42f457943758c22140c2768c7b18fe320c639806909661bd21b6c0a5001600245e5828317ba00245658bb50aea11f415c8223174201945d4819f011e2f3c31e80b10cca1d94358836d226a09ec13681f1175a118c3628b9886db19a43a286e70cca1d9431c82b90012088c5d080651752067c04782fb0126184c1ca83770c462f5c0dd90e3030643345e380e901f62eb41df8b9d03e2011400b428380122ea40cf808f159601bc04986110c261a9c14185370b3a0904061802f030509d63098278814b002c05282230b9616fc193800904ea06bc83e81d9048d0b160048bba814b103c00582230b9616fc19382c50126185c309836d0016088c2e585bf064e0294208861706ea1eda304c04d0126185c3098a2c86eb0b140af81530b7e0dd433180e50096024c57c43758c2e065c83e81bb033205b432382230126185c30886131026) (ReplayFast.packedGroup 6 0x31963ed82aa98bf1604154434184ce0d042bc8c578d0a1b8a629c2ab003600ac1104c4f83b20ec2624c1ff048130fe8ba8c3da0ce049a61cc1f7048130ce03381ef0c690eb607383ad05b9309e0798bd6983f096c7944c1981c20a448794c158bca189a606c0e717ff06cc0624bfd81ce10560da80c484ef123420a41f9851a07e413b4bf59f8618025f8c5090a492fa613f809b22b209ba5f0c1a301e605d2023c047021d2f7621b80790ce319c40874bdb8c6e193a5ebc06521712f4e02e8034979f17ec2e94bcb890214e42014bc7836e040409b4bc38af20d741318344977f0a845ddc0e121e52ede80086ee976b0de4173834497630dac7dc8fbd0c512eb628385229753199c3944ba58b9a14b25d0c6ad0e812e762bf85a8973315fc30f4b958baa0fce1ac85810c3d0fa61f4802107e52dfe2e3861e96bb0f1c1f54af9a00e17042974af3838a13f219fc361067d2ba61f084b095cb076c2814ac381ce13ec0da8fd495730b841b38302955b1734297852d00ba0f241f54aa787ae12a2550c3e11ff52a7e2ee8602953b1d5c3014a878a22143c01a4a8186a2187a0efc59903bd29ee2f0860314ef45741cd41df89fe073e0ef81cf0189297626584fa94871304516c119095527f60ab819093e30b5c2d249d985c60d024e7c08f011a14242be4979868644da37ec0670dfa435482e8973a1b6003411b48c58122037c06248a3803a0872444c3c5088a3f7a399c1c70e66026a43ec057213521ce02c82208f3f100c3cf807a90cf019425d84091fba04b2409c04100ca032c04d8271215a19623edc5d704411f2601f80d304b610e403d47c589aa14023e1c09b0e6607223e0c1a905fe049a378c2b703e61bc23dbc64d00f51ec602b90f28b3f167c30f479b8c3a16823ccc24b0c650f4614f861e879f0f441e785d28c8b023415c9088846b419411b40a585fe0294836823489cb191427247878dd20faa1d5c3ab0c3d1dd62cc86088ed7039c1d382dc8ed307bc5c8906504691d9e23a80a08ecb01b40de80c487530ea430f4763887a1d6e03c87538cae1984249475180a643ca3a7c06d0ee91d3615d90da8e97014c84d474381c201543a14749866e06940ba474586b216041554743853643ca39ec1c11fa51cee1dc84008e7303e409b473780ba0faa399d0eb0d251cbe24580a28e5b122c20a4727878a122c7ef47258ce6043a391c2e306751c8617990230dda0e62152c1291fb6005a151c2a50546187a38fc3c51fbd1c6e2ea861e8e3318742d447159fd608da389c129215a19ba388c10f0e0f19d400b4705878a028a381c02504391c06887807a8df318e436646f58316426a34bc04b213516ce34b85b28de70f141f746f181364564136418d831a187a374c3cb0792174a373c1a701411b6e02a82a521e51a9636b86cc859f0abc13e81f1059e09b2192c6330d4a3f6c318431d863a1714192428180ce0a0236ac05b1f9d190e03486428d9f067485546c9811a1da2363c4750925101626e84048d830acc6ed440988f6102235fc08913e109c60ce82708d7706746cf46b780b2087235ac43d1fc11ace3098ff08c1f1754307407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa11ac067046909b6046826c82e3022c0b84175811605d2201c0690805026e044809a880301a4200440780d2101a11cc067047108ee033823a846f019c11b412d80ca04b2094c065025104ae032812a824f019409346b18eb61cda357c75b0db51ab63ad872c8d571d9c35d46a78ea61c62339c7530ce502863b180a08c6b1d8c31a46a38de61bc2350c6f30da91a7e37986c08d371bcc35646978e4e1c52343c7270e051a163a587428cff1d2c39c467d8e961c0233cc74b0e5d18e63b586388cd31dac39e46678ed61cca332c6e90e91198e37487248cc31ba4388465b8e461cea325c7230d3d126e3a2849a8c8b1d14390463f8e8a1c6a31ec7450d2d18de3b286368c771d9434d45b38ea216ca31cc74d0b65126e389849a802f18fc00b46378c72005a31ac635002d0756068806303a918ce03386b48c6303cc03290988243066c090462f8be640aa316c6110c9514be2eb852e847f01bc11f445b812e116a121c06f048509060378240848b01bc1224279812a09e2139c09504e509de04a82768c1b1844319460b8c2218ba1a3c613068d1826308862c8b97184431844ab8bb212aa09bc06d026d029e04880a68a5b175c29645358bae14d2298c5d70a6114ce2eb85328963176425844ad8bb212b2254c5d9095112be2ec84ae810b01ac04245c98baa182a22ac5d50c190d36309834c8693184c1a443458c260d120bec09302f906060498180882701c4209441580e2105201bc455006d09d604a82748b6f0024886447d8be6401a22cc3cd1fad115e0278fc8882f00245eb441180122f4a1fac009179d0f0e0048bca878300245e343b780122f0a1bac009176d0db60048bb4867300245d8428380122eb2135c009174109a60048bbe848f00245ed41d5950e01da0e1c27b04390486045812083070a240bfc6d302e71d2c35f416f81a643c2091c355054d02960d2806705fe25ca051c071082d010e0da84f6806f002c2e585bf006e088c3674037801618443098037071a1b1c01b804300161b7405282c48087028c021800a8147002c01b86dd058a))) (q (q (ReplayFast.packedGroup 6 0x367e210842d08563e8a6abcd9f09ba1064038861f029e13f46ab8dad1b22360a6d6cdc100e201ac7f68dad1b6f01b40358df51b6712ec3fc4d8380e201b40358e431be212d43fc4d5f80e201ac7f68e528f5336dc6df842b084e360c3d48d5f1b663df26e3c1f305013706215842d084e3eba6dfcd830f52357c6db80711b7e10f46d98f6c9b7f01c46d98f6e9b770a6435b476984961da26dbcd5f0f52360c6d88db3829e140a6d8c07100d638a471684231c5536b6038806b1c8e107471f4da780e201ac5e88bc5083a2f0267cc24919f135f687a8c869ac3009c00c85d90bae0fba6afcd830f52357c6b08d7d02ae132c20d806b1c4e106469e4ced99da0db26cfc0c100de01ac013845d1b3300dc1e14d7d9b06357c0358d7c9ac3357c6d68d829a3717e468d4d5f9b06358421983d700e2055c6af4d618f52360c20c807102ae132c69e8d609abb01c4213843f1ee534f6013801907d51ea66c18d990f5234f417e806b1aba055c6bcce2f083e389a6aec4191ab934f617e841900e2055c6ae8d6a8f5336643d4842d1a7a35e440d47a985fa208c03587a91036158c6cf8e528f53030405f87f90ab21ea26cccdb11b06369c6cc807102ae35aa6d8cd831b4e36b6038806b02ae38a26d3c07100d6369c6cf8e429b4f36640388d9f1f3610cc7d24d9985fa208c6cc8d829b3f0bf46cf88229b3336646cfc4c30ff1366620c802700320fac253807100d63644721479780e201bc79987971e613656787843d1e1936466c8843d087e3ea26c8cfa508823e9a6c1c07100d6360c6f28e891b1f10fc7464d839b063636213842d1d25362e01380191b0f132c1f54d859bd2108c6f34d8380d61e7e3cf8de69b03107c71d4d298a1a14ba3afcd291c2d1a1e343875e9afb055c7154d79885635e47d842f9a0460be26bcc0c1017e156668784f48aab15642e085549adf35bc220842b1ee535be7b7842d1f0935ae6b0843908423dca6b0cf65085a3daa6afcf6d08423da26aec4a709b5356e2eb8b989ab317743124d57804e00642bf83ec9a1f17dc6874d5586c2409a6a9c0c1004e1172613c1a3184d353e87787569a9701c40358e29084a38ba3cfc07100d637ac2128de4800f0054003879e9a8b01c4036806b1bf210946f84d138f26206c3fe8d129a8315fc2964d3786aa0b5c1da4d358bea342e19585c88fff01c403587ff1f5610fc72247ff884e109472a47d38b06187a390c2e10e411ed62f98d008f2f01c4037806b084610f470944558df20bca17ec2fd1a1611523c2cc8905e5115680380c1017e34da17ec455065e342c3cb806f1e7a01b476282fd0f52115405f832d0f6a1e1417f87d31f2d1ed61298fb08f2f342c17e87b500da01c475d806f1d4e1ea4763853d04a611f43cb47fd8f72206c11787928f6b1154197806f00e20bf425b8f351a161ea422a80bf065a1ed43c282ff1f1a1f4e66f83908f6b01bc0388f3504a63eaa3d4c07100da01ac7288df7096e391217ec455017e35046a282fd065e0cb41c88d350f690bf668584551a82351417e832b0f1e1ed4117847d0ff90bf60368d410ffe115405f87d305fa0cb41c887b506ce3ada17ec7d308aa35046a2832d0f1e1ed43d4824f04960bfc17e87209a8b1ffc05f806f065e0cb43e983910f6a0d9c7974d419a16337a22acd0b08aa01b4038806f1f063dc47588f27096e401c2f985f50ffa1ed4117878e88ab030405f84551a6f17c427a4d3580da01ac6fb82ff1c69342e68580bf1a6e0cbc196879307221ee4412806b0faa1ebc1b38d349a6f02fc68580c109ea34dc2e485f30ff235041fe881a9a83134426c87e09a7b0ff43fc4d3780e23dc269ac2e10bd240643b6876f20461abc17983010496093471b4d3186ce4064697c3991a5b1a8c3b94d298492388a692c07100de10b41298f309a4309447014d1f86ba403268ec4ef0b95346e037806d070a0b9c1934d1980de01ac68c8d1b1dee094c7054d1b80de01ac12682591c293466037806b1c9e3cec1258f129a23093c1258efa9a1717c42e484d90be201c4037832d0f263444685881b0ff21f9c689c07100de159c1fe8f369a231e4c687881b045e1ee2687c07100de342e2ca85589a0301c40378cfd8a1a155a632c61b18c933e615882808c87190c11b4cf586a20d1a5f4c1ef057e08da380c7010e191ae61e3845c8d1b17e4305468b840608fa008c33704fe1a2c0ba800500221ae2345c68d0d16459c32f86c9000e026a35cc2af17d119961ea85d284770adc11d459181ba0212136c26d0d7219942c84cf186b2064c0cb80fb2069339e24483d508b9338e33486cc976b0d3c5da4cdf8be2401a66ec613069e187a66cc5950bee182266ac5df0bfd332e24e83ec998b14242904cc187b215a42904cbd8c3a064c3a8c751032132ee286852c96bb14bc296805d16b932de1ee83e50069103e00e840e99670d9c1cd4cad8e621a6c12e4cab845e3ca211ac23500f532a622f8f1c994b0d74316c5f70c59149e1068526993f17c42e44c9d8be6172264dc4d708a9325e048801b012a00ac11082aa991f131c2544c8b8a46322633c86d298bf0d54048809505ae317a643c2e105e9320e048809302320652636c3570122024c6364c7f86d63f0263dc757204644f2639c5090a4531a6634878098db07840c94c6986ae024404981d90325) (ReplayFast.packedGroup 6 0x131c27d4bd783c213fa5c9c2e7063d2e461bf868c92e715841068bac90a71cac35447ff805e007411047f783ee090a3e0d06700f11ce602788528c871ce40b54007800e190a279c70d092508ee24781c10c5613ca0f9c1f304751e7e02c811e8f1f17ac2f085e717251cce2fd850d0aa11aee7f3828d1fe91ad61ec8b2c8d2f042481a467780d603747e9464b887a124a2acc0dd0d2d0fee2e986e907ef145401a43d18bba4104312423783fe09ca118c231046e211c1078850846f082c1068864846320b441e8213105d06362c082dc82a301b40358151031a08c46f981511a8908c60368427085a3b0a115c6251f7a180a0b7c1ef19f105463cf822b0832009c00c8d8702a2063433b879f02de08ac6a98231018202fc3fc83fd0976206c2ac87fe84630574075806f00d601841e880890082392470a8dff08f20efc0ce80cb021e08dc33790ad0c6a08c413843d1883205740358dff1bbe0fec71083f71ac200645df83d087f710640358e4908f2023c0378e1501d60ac41fd84bb1c9a362c06080bf09dd0fee0ce80d717ad0fe610e853287ef02fc894800a846f03ac050866f021d08ae0b7878e844f032c399416f831a10b421381510f3e19dc0ae806f1a26192c1138f3b02de10b42138421007603ac20c8fa11a320fe4789416f80c205bc20c8421084e34942168009016a1b6c7aa829b0d6905be0ce80d101d605bc12782b10c9a443c85690950d760ff41fd8972844f109c21682371cfa10b4213806f1e760224068803b00c2006401287f700ee089c33d90eb0386026a113c19d01a200ec07582710d7608ac11383f707f6421a11bc0d1085a109c01d80eb00de01843e08f3b046e3c4a3e0c0d1084e030405f806f1cc239741258b910c9a42b484a82a10d761f0473d83fd1ce213d45f4862b1cfd08de04482368c97109c2168ef0846f07bc11b8b9107ee2f6a1fcc1ef0c9508de0f7824b011203245c8864d215a4254619812907f202bc11b4d259ac2366a689c4cb085a109c21084191a7a3e823cfcd5f03191c0e208861e8cef1c0c0358d4b1c55192e05a802700320fb4879810f0a3209ec33b864b042d1c0e0c6842d084e3e02338c06d02cd0a860d584bb025106360c6807105423dcc21f8f6c85430a846b7818c854305740c6815100e2344c772879f1dc219c438182a100e2332403583c107a11c0e05a801921e519c6038806d1d3e03ac0378edf007639640648d250cba026c13d87031db619c45c84d2580e23964064806f1dbe00ec887807704a63baa3cfc1511a260634038806d1d3e03ac0378edf0f3e05ba689cd13031a10fc0a880d100763494392c0eb033a072439286949a4b01c40368ebc9a2706340a8806d00e23ae407580d100763e9c692867100ed1fde075879f807619c2381c0190e051ad605a83a905b9181e06881c8831b01c403581511c52181c0c68dfd0d6a3902389c19d03911ad6035807100da37c40ce80eb025242ec34a827f81b207220c6c07100d606340ae8e42831b01ac038806d0982043405f802304fe37740c68dfb02fa061c0b1418d80d601c413f8ddd016a006484d806b00e201b46f880eb034604a433d906304fe3774260810d021e01147048163016a1b6c0358071178a0f040c6427f80d601c40368df101d609fc6fd81a30e261e7a13fc04100d601c40368df101d601bc70980bf004640d4087866f0ce642b432e87c1025238c4054819d0686026c6fe8e1b04f609fc1d68e1e8c0f01ac0388e410c0e1ad4721479f8082043a303c60709961064013801907d61e3a343c5c30955181e03580711c5201b46f8879f1c86106401380190d0e181c268832d0f1e0fbc6808d128d0f01ac038806d1be21e7c3fb84bd10461a1c1eb878e8d0f1a1c2b787928fef01c403580c1017e13bc72246878bfe1a1c221479f896a130c17e88228f1f01c4035878f1c7239042188e468f1f357471f841b1c9d05463cf815100e201ac3c78d791c511e3e3cf878f00e201ac3fb81571bc935ae1588d6a9abb10946c047f782a21e7c6ae878e84d701b4035826b09761fda6b5c2b71c3135766b5806b083e35726b5c06b02ae37aa6aec1571bc51e7e6c884390f3e35ac6ae80711d1935ae0a880711ad536463cf81510f1e01c47b281571d09363e2bf8cba9b1b1d74302479f885a10840a8878f00e235ac0ab8e8682a31e3c20c8027003205441f584a71b1a01ac20c802700320fac253879e9b0b01b403581a1035637b21e8c0b507520f4416e415180e20544744807100d6363c6f24d83830e426a0a8c1511abb055c3c747a984ce3ed23cbc35302f90546035879702a238ac2168f8082a31ea43cb806b0f1e13742138de102a213fc035806d1b6637ba3cbc0711eda01ac0388d5d1c511e3e3d484dd0f2e1e3c6c28d8309f636da6c1cd8509ba12cc6c14d8580e201ac26e806d1c8637c425a8d8389f61fe23c7c78f1adf01c46c8478f80de01b421584271e723b043c78f509aaf180481282f48f1f12ec127878e8f2f01c403587971aae36146f24d578f2e355c216842b1d29355e0388e8b08823a323cbc7a909ba00946ab84fb1b761e5c6c18d6f1b6d1e5e6e080710f2e365412587929adf12cc3fc4d579aae01c46b78db09aaf355c3d44d5f80e201ac6e08fed1abe108c7274d57883201c46ab8d611b4e367c6d484371b25)) (q (ReplayFast.packedGroup 6 0xb8417986d30d4219e43b08525154e180a7e1c78517e11be610982e10df11ab635685249c4715ac7114e43846e390a355c6ab0dd939c62ca85a09b1b19e46c64b998aba15ac4a84a9d8bc62a725c9c5ff1f8631ca05dc0bb0c5f2e645b240bb81762da2195c2e71ce22e4a05dc3530c5e0cac05d903916d911561708454a073142450989af169e298c10985e705c22cdc17986d30d9a19e431c8bf1092a0f5c81c84cd095118be31785f50dde0d7459b8a1315be26bc109902b128640e41638bf11c4e0e62317c9af20862db41a98a130426298c3328b3720821b4c366902b0c5e1a147dd85c517862d9a821cff1166d41065098a6304261994369867917e240e61ec8b148df317bc37c86649c33084c70c4e61841e3982819c16d0321386670c8976a03f17cc80f502d8e562fc2813c7fb2027404c33250158232134425541838426060a808c5090af1403634f8730a0071e14639485390a609827fdc22f0a8d3fd62af8bac9fe3134466f4fed879e028a7f5c52d1fd3017410e4fe189b2337a7dfcfbf0c05347e2c28d1e9fb3121c87d4fd789b23a1a7e7c4dd05f93ec665b852c9f5714bc2968f9980ba40e41f54f8387220d1a7b8c5e516193dbe0178033094127f60ae89fc9ed70e143774f65817213d27aac48708b93cf62cc85a09e7715fc6944f398afe14d279ac01f00660faa0bccec302f20e146f0868d0b3213ba5e7c5d70a1a2f3a49cc9390ac61594490418383060bca49ccb030ade24e252bc5e30bbe295a799c2e10bc60c025a4c2c707312bfe5988b4909862bfa742c119202a1ec40ca40bb8be20dec60a900d091e13bc05d8e849e63121c2448df493a7178c2f089d29e5f024c04a83489bf70e142fc8efb068a050c6fd4f0f85da0bbc01a46b38d663052742c1bb1d093bee17383850bf239c41934c1586f6172a5e1c50b0b0e2f0c60a4b9986a6175c3098b989def046426784b09de307741d94dbf823238a22d8c4950b6236fa775c2df05e53b962bf871a9a5f34bc3134e4386f2390a770c20b05e53b7e24a84a89db708f4763c5570aa63b162468fde9d0b07048014dbf9b7e12ba377c5f505ce0d4c742428786a61af43778399073a0d740e28345032e098c04c82869d870b9c1c283469d7b0b9c1c283449d77082c3324eb78a1a14c2742c345046e3a12758c3c708b53a9e3758e9f9f8a1d5c2d790ee9d2b16b43c24e9386ba38e2746c11909613a2e2688e87865e3f32540c58115013a161968b929cff084c10788d49cfb17ec28a85d29cf7084c10788da9ce308dc1a249138ad2244a72ec5dd1cb9398610988d29cb3142472c4e5d8bc22d5272cc5dd0d86250a214c43b086a10a47cc4e519f8617fa726c4590aa92d5e2618b569c93082c4a74a0f8986283a722c4890b4d05be06b816e87f717ec1fd49f18afe16821fcc57f21f6116c24489f107f1390e1948b929c37084c70d4e418b0227c271cc6490c0138d62d0818d0b4d38b6173834c8e430d9c3904bf597ea3312466c213041e2332715c5810b4138a60ec81969c4f1ab437746258b0e17943124a9d85c2430c54e4e23841a3f12710c56b1285387e2da85b90aa1386e105893686570b9c5da83790bea0cac11b831e9c33083c46e4e158be640b2709c5070bbe44c2701c2e10bda18e26b0c50b0b0e35826ffc2e70bf60c8a6fec2131a9f353c7dc4dfb846e2e4a6fbc5d519b937d62f886089be7134c8034df18426199617082f287a70f4c3324def9a521554399875887f300cc01083f89bdb122406243f987aa0f1c1fc42f799120bda6f5c2d70b5137a612483989bcf0d741cc4de5878e3f6422e4de3841e2eb2359c5c50d6537861c28ddf8bf2172a477c8ed11e623bc2c38c149bbb113402884509bb7175c5404d4f85c2353a4abc56f0ac6255a17cc2f90c052a063098a809bb3030c1c84aa789822a9a5adc4c316b529de1af8a769baf05443f84dd382a21fba3e5c1510f9537361b38a769b9705443f64dc1805e09e26c8c0c31b2136fe08682f49b770b0c1ce4abd957a180a6dbc5e906ce189a6d9c5e30c0136c60e580c49b5b142c2ef90c31b01369e80887229b3f0d843758d95a0161c8a6c8c279006611726a9cd530edd362e80986269b0f06dc080817c9b031d5c3004d798d9a0bca17cc2f90ead2ede6438bb707391b0e2b586c29adf16d430f46438c8605a216ac2d5055935861fe85449abf134c27d4a7794ee3ee26aec21b0a65354e8a986ea9a9706bc06247a782a21e9a6a2c5dd1f8934f60b2844b02c11df60a8877c8fc305443f04d25810a058268cc1ff04f132be2f885ca995706bc0f54ab19562161c55b4c239846189a4edc5dd0bc6276a651c3311ae900461598010976317a45d847c381961f0a322c1a50c89192e06a864a98cb18646324ca18aca32aa433c1ab10cd029615e80a48cef024433b4c95834e05d2649c04101351b2615c86c88d8f036436346c181ae1b02204c06908111afe01c86be8ff70d9c80c427180ca09c2359c34f0d65156e045808f19463fbc650808d192a2b2c64987fb195e171c2df855a8303184c0c0803120f6030c22e81b9001509ae05f806b00e20f04060861104d613dc20b469783761a5a2c8c04b0b21001e2a180068e031c0436349d9811602344ec455b8a86156c4044d138916222267cc119095d2fa6109828897b7) (q (ReplayFast.packedGroup 6 0x1e6c2cb876e933723bc30f8d51039e21224c0c9810f35261e35b857f0b42260683e85a8920f099c8258ce30af115de234857691df184c832476f8afe16a483b81cf09ee13fa2f2cb6d0d6e15fc2f28d29040e02ec3b7906915d91dbe05d8a9f0eae1d8481186a315be1dbc5518361227a2d24474476f953e1d5c8118981227a25ba2f2c0bb0d6e1dbc2f28aed20f2369a3b7c6b7153e1d8435187551f761d5c36f902301762b7c3b78987120e0d845a4839911de264689e827d0e45241e483890c930f2a7c3b086a30eaa3eec3ab902315460d845588b49227a23ba3b7c98106c23c3c7df46b1812602547f345e59336261c4c8897511b6272c4e683610bca142c2c386270eda1dbc3b990230d621a8c89e8de90a8d369e55a8a231b4e2e2a676c57f0a5d0d1e0e0834695633efc7228ab085070dd40058ced0505425e05982dc95ef187c57b81929f3315fc6c78f991a51424602e852ca1132c742b28926a103375c3e58dd302a23f041b387b2a0fb403416e4feb81720b7235bc357074615fc2eb907d19ba187c35b82d7211d1ade0ec83570326065c83786b683f7173c0fd8feaa0ff06e481a48a3805e228a83ec357074615fc2eb8cdd0c3e171c29981d9109309ac0c98197012641bc07d884900b6002c1e38034977703ac09443f985ae0ab21d1cbbb0bae15fc1ab861f0b220b141fc83a317390fe62eb857f06ae187c1fc800aa0f326fc4a9820b144541ce849817099db417c676506f806600bc81a906f018641b622e800aa0d73edc67c5069943626dc5558da716f91b4636882f2a0cf161c3f5506586a6187a787c9b50b0e26ca722c6eb0ec21a8c1cc87551f762d2413e8d9f11dd06c618f814b064d05de0bb81910362042a55cc5e915712eee83280551e1e2eec6c7857f21e60384722503186c20e6a787cbbb1b1e15fc2eb83591e1e187c2e3853308b60a6c818506597763ce2352c6650d4a2ae2787c57f0a1e2eec2964e1d8b8a34047874da784ce369a5ddc57f1c3a2eec2bf8d2920c30a6c2d450598bf6415e82285d2a0a30d845174e1d8f6203842d449078ade159454948f7807601e247ac90711ea23da688ce1d1c0a344477a504b841644f2722d00d0b492eee02b8e451776412a4cdc99b1396159c46d504f8996140a822c2e9208933c60378cf0a09715fc82585a4a09b06fc0b4504b9c8a015c80690f2a0830cc40988162a01b02e42ce4f7985c636b270ed00d1c3939167bc829b2082391435c504585d600d2820cf7905360d642bf85d72061391e2ce85a69bf337e425d8e469d5b3ab425d8f4c920f0d9c1b58906a07305443c550318c3e168c818800a9f7f17747df422b8bba08aa816c5650fd52ace1f5850f0a5d2ac65588ab2a027061c0808160a01b09541248e109ef30d645bfc57f0bae2dfc2974f6b9c5e3d241278f28839705dc08881cb031d3bee2b188e29cdb39b47bc84631ef906560cb8195039640d276fc3610675387678b8d111c390bc617886e89b631abc3b740fd81fa03fc2e941d783ae36c2753c1b3071d3a5659d8f1704a6387272ccf7b1cde118c7c04e23865a0c7a6d3d13d06c2369a6fec2e305c228ca6fdc7930aca206a6f9cc7b0dd5357e8098db69ab3208c3c987b91942206a6a9c22f1ff12e1e4a9822f170d33c603680bf071e0c72660c1cf018a02746784b638bbe2d8a59dc25104b63842567cd531ab129662608ae488ab178c22a4a09957e130c56749a5978e058a410c50919811ab61098ea6850f02ec14381db0a0602ea317c0b7072111962e18a2c85f313ec28184e9039d0a1e05d84cb050d0bbe2848576850f0a1c17780bb03c20d4c4104287850e0b9c177c62f0d5a267a143cb3d0a120bbc3178ad1050e269c6fd896a850f18bc2848a031682084c2ee860305f21d5c8a9810d0e561cfc1438bf10586169c2c284650aed1ab65018dfd14a50bbe177862f0d5a28244d28dfd14b10bbe05d83531df617e41c2832b03b60bba356c62f0a12280c4cf82130d5a353c2ae8a5316760e1431646498c923ee25f4c4d7200d2d3e26b847c968f10fc5d5482186f24532317c8210c5e2cfa499c1570a0518be05d862f03c2135c28146ef89a6140a317cb3d168202ec4cf8ad11406084c31785f50dde24cc6f9835d058e2bf41cc83d9205a1bb2317c99f0426294c317902709ba357a510c4d508a50a2e806828a937b17cc6f94821967e02ec2f88df31ed618bc501452587b21492317cb3d133e294c57e821305c20f647e145258ada149a177c14b0a050bb6274860c83bf135c66f418383be182205dc62f0176060c2e882df05da0bbc173852514422e2c4de8a7104260bcc3508761168e178c410881d1a9e18042608569095612a45f48b1e968f2d1c292ca13169e2cdc284818305ce17444d7852514c52d3e05d8a23137e2d3c59b42f784260bdc5f84dfb8bba1b0c4684d8d9ffe0ed25f4c11d07b600d25a7c1830ba20b7c10982f30da619e45f883d719f1060e0c18b6893573a54291418397d2284c72c8be9142614240c189ab0bc21b0c46a418397d2142459b8a1316da2d3c0c185e108aa298a1fbc51307ed2fa605d8b6a954f0f5c76f46bd8a12388a356cd8d0a45060e1098353070a3af477d85f9023237ec131832b032e052c04c84b117d2060c1eb86bd0b5e1ab222ac21308aa1254292c2130bc6) (ReplayFast.packedGroup 6 0x175c2ec8e1aa0d7175c2ec89311666083c5005055841e268a80dc5d70bb22d0c49a820f14093fee72080ba9f8f06a45dd4fad81aa3f9a7abc5d50bb22c127a6c1d3038213f2379c5d70bb21bca796c1d7018a06ec6874f198bae176444f4ac38c322b0a77ccd810b412b0e2d48ac30a053ace2ea85d9166a175c2ec8b330ad624c2756c1e50a053a9605e84ee9b5712dc25a8daa9d3f17ec1934e99841e37ca731c5ed1ff50bfe7948eb305fe3d82359c1b5035e1aca156c09d055939562ec8fc69c2f08346394dfb81fa00d26fcc2130b55379e185868a9b17083c2d54d858b0614ba6c0c48f17f90d1e0dd834687f741141fd44e5845e13923afcd810ebe38326c0cd81049e092c77e4d819df2095478c42838c2e185415382829307095c1248e1690e707dc43946ad8bba1ab24b2c04b1b15232e4c18965041e232a6acc05b095134b61b582e50675343e30d819099673d6c29e8f1a801f14f4007448183ee0c6411f40078902001a63fc0c900f530ce7da835f20352fe61ec8520944f34b465949d78992401a478c95b11e2084c46d497b84160834513496392c6275c105897a92c7083c106896297bb096c03f49ab807a01e2412c24504820c44101482381e604a240ec0f302e1206e1ab81929033067426f47fd833e3a623fcc4b709891fd601c8078867b0b9419e42f1806600c417847e7811a0abc13e90548fab013c110821d0b0614b237ec7ff026d07fe0ff823e802b12141e680a2801f1bf4201800f002a0a023e3c3c71ea90c1603280670609048e2c081228b571f1c2d589aa8f8f3a7c30047c18b2a15423dcc05d1d8e1dc611e821c8e3b13840b890930e391a1633f87708423084489e426b8a1219e4342826b0a451ede1aa8bf88f5f160466e46a58bd21a923d0c3bb0092005a3c9c1b321051e0e0c4817c815b018c056446582e2119403c477788f20efc200462580762f721d0c3a10c3d0b2e12582ca8aef0344138803b0f8112fe0758499097d08ce11985468a830b8c19e44e585ca0c0226fc0d1038e444403c437387c235021b7c07100de3c7c25d8f2685fb408c17185b10c710b2e01e8c330f6d01863c9806110464084030882302a21f9c80b82cb0faa1ee403088230ff20bf405f807100de01b42f885f3104a0e443fe83671e5a12ec75242cb80c2208c0a88fd70fcd09ae808820704c60a9a030c36f1036177c6fd8d8106de206c1358019004a1cfc03082cb0b020b5c1aa8e410b0a2074285857904c60a9c15487db05450b2e030872b06de206c13587a112e620642eb857f1ffa1e0a030c73f06de37ec40d80b500e201bc00c87d500c20b743d082c721e63d5c78c8f4d1cc616142a08577103901861b78dfb1036177c30087610d461d7433f87d509be1884811877700e201bc036806b00c216043128585103a142c2a385450ffa08b468d85f90f8e1ebc193835d0c560e641cd82cb049e071472a8d851bf211fc27283728f5f173c3d7913d040e083c29788188c4b16041b78dfb1036177c2fe86010ec21a8c3ea806f0b460b0c31283311ab118966f3868c89bf0dbc6fd881b0bbe18043aa8fbb104a0304038806d0ff220742ce85870c4a3b2425d8fac86df05441b787e720d61fd21b7c77700e201bc036806b00c200942aa8d0f0b0a209440e86eb159e3f043ab835d035a1cfc83787b918fe0d9c1b787c70faa0d3c83c85c5068a1fe413984df1bf209ec16b90b71d5941e603780710aaa16142ab8d010b9e20641a28263202141be038806f00da17ec1d185cf064d3d5e038806f1eae3d342a18f18a0d715ac40c90698afe419e1f08cbaa0cb153c12050578c22356a33bc1c10ced324e0658c9295ef160c57b502d8c2641ba64dc5f5065a326a320c0650c813f9e219803f00f1309e0458c269e1f144c7ef4e8d8afe39c26c6cfff1b1a3a1630e85a49c8f016c1f54e4589d613fa6f4c4cb0955376e2cc80c49baf13a43ba41e983d20eca6e5c59d0b410b5604e82d49b4f015c02d818e9b1703748794cf18a1e0f7c2964011819a0042559cab30a69320e842800a8d6f173c2e0832088cb424c32743a38bf6155a0fcc1f90d6e363c1ef846506b20e8c2bf85d71b16369a558c5fb1f6e415a4cdc49f20691ade1d186b708ca0d640fc8dcb1bae362c4cd82190436320c5588cf120d5375e08c819702ba12c2558c6b7156211941d183591b16372c4cd821903f2320c10d906a9b97362c0fc846506b20e8c2bf85d707be369e30f8849229e116c0054af78a2208642974ab19bae374c0a89039205a2ac23c7c2eb206907e62328359074615fc2eb8d8b03f2076c30f819703262bdc088907f01861c0e87d800a83f30e8c23283591b161e3c10c857f0bae136c57f81f90552115c38141f983f227326c5c46519c715fc6ed478f8afe0aac3c7852e96c714446764ab182a242048338dca939b09e4154499b8afe0aac299878f8a2209e23b7c78f16c5179613c82aa88cb1dbc6c7899b07be15fc694805d0a1a179410e81f709821194763499b9f321dba4c3c3611b1644f24c0c26705091dbe3b78a590bc91dbe2f284c10ede3a3459b476f8ede15fc35b89808edf02ec35b85e5166e1304742876f0b9a28b23b7c57f0a5e228c81a80c320ee391a2f2c6b7130e363c2bf8d2900ba08742eb802500560e8c2f2876f1335272e26584fc8edf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c3d0807882ef2d8401e875b0b7a16ec097810b05ae17545b08073035e058419882fb0376066416580e90bb22ff427f84db083205dc03c8c3d18f105de3ad85bd0b7604bc0858b61035e06ec30d817705b21064380475b85962d842eb87ff005e17643ad8131028a052c080823f1a1e33ac68a824b10691d6e07485d70ffe2d841658023005230bc5fe8031003a17642c0875b19fe30a462c803b1b8a1064820807919ee193485682a11a0a121c1f88cfb08be33ca6e2c46f0bae17641f78cf308661d4c7f3475b96c20b2c0118029185e2ff4237803d1b8a1e843ad4f2d96c201cc018801d0bae17642c0904107e2113a6e2cb6101d20b2c0118029185e2ff416c858118f23cb432690ad2082369415090bd1b89410624685a09e5b2d84651c7a113552ff606a80d1199e05746b842cb85962d8403985d70ffe03a416b8d03007a2f2417d813102ce31f405781271fb6194c3d0807d04b23742057c2fb015e02a40d487691b120c2c6914bc98baa328a165cb6105b20b5c26085d70ffe008c014827b1792140c27d8bfd0916121c23782cb028636ac6148c41007a1d8a6d5c03b166a1d8c6d284b718f11d8e06a87628597130403985d70ffe03a401781670262040411f8c991ae233ac6b48d6d1a2a022c06a843d077e0b2a5e4c0730baa176457f84191792175c3ff85bd0b7636ac08581431bab406c6754dab9956061c35f901b17dd2f2626085d70ffe175480d904119d52f0659a901b18b212dc67b4b6185b200745e0808505ae175c3ff8023005216e42da85d50bb216042d08b610b2e03140978dab1baa155c5e48447066233ac6b38d150a3e093449b4dd58b4204bc0118029005e16d42de861b0b76153c11f8dd515863cb41908153217a05dc6d490c518fa373c25d88aaa18b2cc425b84b319013cb6017823f004600a439e830b1662319c6b484bb1aed2cc62ec8b309bab04bc2da85bd0b76057c0aa83210372042a6d5c1990a6e10640748dc920aa321417d81270d061bfc5e4854f1b5e11cc2038403096e0ee46e8844b1b412f262da85bd0b763a7c19181b902a6042a5b0c58105ae0b645e085a1004600a401785b50b7a09045b0905502620c9c1918c850e7a057c6ea8dd1096a2cd25b0cb61005e090416b8bc10b6a16f42c08f2d21822f24098815f06452f262c082d9003a2f047968bc89b5331c46d48dab166943062ea83311ad214f468a4f2d8b4200c46ce4b618b0216840188b611b3b12340514b619782175c3ff8b611b3a057c6754b6185b22f042c08d9d003a02142eb844b02be05240aa90bd1ace35dc6338d690a3e12ec5b04d9d85b200745e08bc9810a175c2ec840f08992f065e685d90bae103c5e482d720a204c45cf806505f6175c3ff8bab01d2008c014802f0b0209ec5e0804917b2168428f8d8117aa06ac093867b0c7611ac5cb8291176602340f88637042e0ee41268bc520ca2eba5e4cd9d05b23cb45e450518baa0cc45dc4f2d822200c400e85d70bb20fc484d8bc108d62e5a5e4c5d705b2007401880230052176482883f11782117c2358bc9172e121c796909aa17f04bc0855051974e03645ea86c70e1e331e31e81a103911c062eb87ff0e0200f4828470181aa175c3ff801d04f61c0403c864f0cae43ac3308cc719ae324c84d8c12998f00c400e85d70bb21b1c84d83f117d611ac663470181aa312c6148c4704b21c0285ec023005216f42dd8fd5037e06ec0855051807630a27b8cc4918720aaa3d0c7a11b3a10642eb85d907d2366a6dec3e91b411e8616b827b1ee201cc0318437084210e46e88daf20aa0bec85e814b02ae05748288c4b19b603ac13888131fb6305c148829b1a9234247f7808d03e21e846de50bd9ee210e46bd4f719b3a3dc45e650558baa415285cc03300423192828cb9f087232127b8cd9d08320b6404280511b3636746e484351b86057c6b84d9d9b3a10c421784331ba22f647b5c15f1af51bce02b86f29b3b10642eb85d907d2368421f843b178236740af8d669b2f175c2ec83e89b2730046c98fef08c6365a74ac013080138be74a8f051e52092c7174e959d2a094c1268e049d2b3bd412c8e1099d30d2c0dc8344992b074c27e4a339d2a3daa3afc36106ce28ca12dc75f19d2096c64a4e0f86ce4142470c8e1119a246a674c75f04ae09641268e0e8bcf179c7b8465981e6197432c865f217602c431e863119d205d285bc0e5216701440424fa588623e92858c1db10f5427e3f9909f02321e023e0c5cd0b861f0284fd09f0f02076c401509f8122024c84f500b9f72402c7da50af898e140a5d2c3e1174a323a855c4c715d11d1604880950e89289e51387faa1470ae43204193812200a400d8093023e053c0c94ef389aa114212dc25304b6096477950a185ce1ac2634c0b318d20b7284fc18f0f0138060c685a09a43025404983851c5932566908e008cd702f42ce4349812a024c1a78348881310243358c94a13b160438d50999ca23312842c56b1b15420e308861e9abb160c1f38d5ca0f32f6483c8dc8a103109c67b5079884e36ba0fac1ef03ea0bca11cc1ef049608e2837c5d50bb22bfa835c5e321ea199282ac3311af539fe4748a1f041a25ba724ce7f1c9226ea759c5af05e52cd675990550bae17542ec8b35166641ac2d550558bb2280270dce1b0bae176482a88d09c37) (ReplayFast.packedGroup 6 0xc2c05782fb005e0a44002803d197232d41258633212a19342074007815e0b5c2ea807706620bec002803d01ee052c0ab80071986309462a81a901d6049c7ed86530f42336c12c807c800f05f403b85d505ae03dc0a580f518d60ae40cf80d1000a07c404685bd0b6a0cc4193806f005e00f413d87a1190a26ac12c864d0c9e02b4885863b08de1b2410b80f918a2147c0dd8c6f1902001c23d8c7481eb0344002817d03e202342de85b505ae175403b833101ee052c193806f02ae0bec01e827b033a07ac61b818b057230843d08c4b13560964326864f0d9e442c856863b08de09bc093812b042a085c07c833501ea451c28d81bb0d9a311c25e863883d7034400282d70baa01dc19882fb007a0b2c138417d85ae175403b833101ee052c0ab80af05f600bc1488005007a31846188cb90e0209c207bc0af00520012057c2d70baa01dc19882fb005e0a440488005004616d42de82d904f6053c0ae814301ee074c0ed81eb02fa0d2c11d832721d211bc27d848b1b5631f40578d891b8603ac06a8d4305eb0234851423b8b6a1764185879304761e346eb8c0c83d730c460e818b02fa30820c5c1f105f618c433d868121ca41743648c3706161e6461640f7a0360012052c6750d3901de03b8005014a076c80d40a580ee00bc0488005007a0b6407b81450e9e35d423780a481ef1764011802f00ee062c1488d330122001416c82d701ed075600f909a81ef30d4633807302ce07c4046806304f635c45fe80f703d632ac0cc81b5036632646bb8d6308ea0ae488c86c881ef018c27c8d7708ea075432680f683ab35dc0d580eb011a42b40508bbb05420ae415b82bb06de35a46b18d7f091a30320c5c18b023d01de002807704b235ea07bc5d70bb226ac7f3841907d2359a03bccbf01a2001401782911a6607c4048803d05b20b0c2c0827b00ee1934327910b016218ec10b821509ce1194086818919321b240cd81d507321bb4811914705ea03dc0ba4465807a32fc06880770cae1984039816100da343c0db84650bae17641f484191ae21b1c7ea8d7689cf21f4232cd670a3e35ea207c7a100f900be002803d00460b5c3d086bf01aa01e432690ad0d1e2fec2ea8331005e0bec5ef840f02ba052c5f5827117c5103e80d850303b6175419882fb0286103c5f1863117cd103e0d7817c847709641258d2a800b00142dd823b0866103a11dc5bb000a119414690b909ce175c2ec823b01aa300422f8fe7180e195c33086e518361d6e23b84928dcb122422e45bb8f4216ea35fcc0b0d1f1e8427345bb800a302c273c27b0d7d1196002827b17de1e8435f402788ea1d8a002c29b0b76009c002841908661bcc6794005804e16ec273829b05223394046800505b21604232818703163234614803b01da01c404880630b4212346c08079118a1d3c6068d050c9a066462c8cef08ea42b405880a102ea0da40934465804e16ec14d846500ae33cc7f787fe88cb0b6484d40278b76139c14d800500e60b6467b84271c563424013844f08c9047e029811e88cb175c2ec8f5707e32c042b58920804f109c14d80910bae176402b83f110fa009c0c3818b1b0232346148d0501da00ec0d38464800f015c2eb85d9000d16ee14d8cfe89cf0a6c06a8cfe800b0b5c00280d1019232c43628bea800b16ec0028419081e0a6c6798cff0de64202207c4191b2e366c2138d92800b16ec2eb85d905ae001467f8d9b0d8a0a3402e90b907e100162dd827b000a103c273828d2172175c2ec823b80ba0fc2097c46f037603e2002c5bb0bae176414d8cf300ae0014003c3c707e100162dd829b19e6015c1488ce51962018c01185d70bb233ec23886e500f2001401d8c29023e0624646864507d204bc1f8819b19de21ec1e280070d1e05c2003ccf70dfe198468386c70a6e3414120823b000d1b96238864d0cae422c33086c70c9634146818d13025e33dc6838d090a6e14f41208ce08b770b5c01f85bb0dca0a6c67f843300f2195c3ad87ff88be33ea3adc29b19fe19843638fd91a091bd631e827e8dcb0b5c2dd803f0dca302c5f78433051a42e403c86570cc21b1c6098f5508be301a372c27b0d7e10cc2108da51fde119c6da45bb9962333c362846b17d5139e35f8c00881f1afc5f743bb983a324c5f140079a12343467b8ce1057e094c003412f8bae176400f86e482230afc1298c5a81f3175c30d82d90b0230bc273809118a5008e2eb85d505b20b5c00e87ff16c204bc07c80fb00460cc40a7811105f60eec62c8c8d196218c40688fdb0ca61e843fa909b17dd0eee011812f005f055c0a780298a06406a011c12f16c2007416c802301a2032465f86f517f5008e5b085d70ffe33ac0178023005230bc2378031003a17646b88f2d07de359c65184330ea502963b18d70805f030c09780f918ce03ec64c85d70ffe33ac5b08023005200bc05281c1181a35dc65f80d1081e359c65183bb0c9a07bc8568d150c620bec11f440f8bae176420743bb96c2008c014802f025e03e42eb87ff19d603ec64c80a5181a32fc0688c67011600f403180e919461934856863505420eec6b481779fde35b2052cc670b6a16f41908d63047e345412581ef014904be5b080730bae1ffc07485bd0baa16ec16b875b033204bc08581af02c20cc417d817718523164658803b024e1c0606882cb9fb6)) (q (ReplayFast.packedGroup 6 0x436a136c0b91fbd096613c8cf504e504b60968fdd0eed08de67a82370699062e0d0818a84a717ec11e85528497034403c423b8892116211cc41b0e75003612982bf001908d634186ff080d02b606a80ac842b06f409b412b81b204ac01786610d0507ce073874e83d701bc18b85d30dd204147db84a083270efc201418b88ea30aa0c4c06b01ca03120bec19f056602820bbc08d0572436a09ec6e917a504be06a807a823f036c2494111857609b207cc447216503de0468dc6801b14ec0888003001a08d207acddb0b4902be53c8af506be2aea03ec07d14820dac542407d86ce0d8451a4077947e0dac541402999fe33cc2358bee80470d44674400781ae0b3a002c005000e00a45d3807702ba050c5e88b9f166a12dc25a8bc517aa01c40114077800a2ee4014c0070baa0b5c0148331197e01dc0ad8bc880ef0b5c2ea80290662001c65f814118ce01ac59a84b7096a35a46bb8023836a008a014c06b000e16d42de802902b2057c0a38cd318aa03dc59a84b7096a0c9c6648cd70382008a014c007197e00a40ad8d748053001c65f806b166a05040038cbf0b6a16f46338321096e12d40d98d691aee008e24580f8800f00142ea82d905ae001c17d833120a2008c026813b010a05546338419179206746b880d904fe1a64330802f092635a4238817680470b5c2ea800705f60cc461a827b00462fec649865f0c7a001482881c50bae35c40148c670292140c6ea827f03321bf2014c041033a1f0a011c2d70baa001c17d8331000a41440e2829b0b2203d46754007838a001416b827b000e01bc03b807d20a22f345cf80d9033a008c0b08b9b0616204c0758271177a2e5c33d8291053643945d98bab03e20bd4364846f08ea2e8c07c81bb17a9008e2da85bd00ee0b5c002807d20a200a40ab8321173e2f3400380230c3616040578f71047a047c02c87da823f001c16b800500fa41442c0861b1ee208f4037812e815f067406c85d9023e06245d190710c6101f60148155000e01f4014815f00ee186c2c080af03fe08fc6338ceb186a0aac69981ed00ca03ac13880450b22023433d8449089618dc6b483b91acd02be003807d0052057c03b806f0b6a16f430d82d90b020c84057801f00960904097c2ab0b42165c13c838301f102be0af81c5010a21ec224844b0b4233ac0578d7b0bae319c6b48d671aee12ec1bb40af8e7a0704752407d809e028a03bc029000a05240574029838a140c0148077000e35d483780810146375203bc1c500ee05a2014c007038a00142eb85d505ae0cc4187807d02c621cc0148baa81eb21ec80d407d82a6001c16b85d506620c3c03e8c45038a03d203ec1530baa0b5c003833106160c3c03781c504f603dc63e807d1b120674075827105220a6c2c8867b0d06350c681841921ca19840f886c9194e370c06c86c705ea04bc6e740f785ae1754198830f01eb16042ea85d90a062bfc04080a317821684007c48d001d028e2eb8650801f41942a780330145001e00285b50b7a175416b858104f6001c5d7800f1a4634541988153028e0c9c6168c5d166a204c25a8bf31a4e19dc2d0400f82be3452003c005000e003c03b80af82962ee203bc06d05ae0014828813301f211bc0e285d50bb209ec5e8850315fe10645e680d909262ee4385813d21d62e6c649901b172e0a6c5d5400f800e04ec0a38c35038a001c16b813b0292140c0a38005038a186c161827b203633ac362828d032e2fec69980cb192601043788f190cba445c31981f30ac2214c639400784f6001c057800f00ee057c633881302aa057c61a407782be2fea007c0af001e001c16b827b01ea03dc03b817d180631c44098c3a82fb0364017870d0e1642ec87583bb0257067425b812a81ef054c5fd8c671ad235c40ce80010f8503d62da85bd179201f40a98322815f003c00380050b6a16f416b827b20a22e7c5e28b970646067406588131736055c5e884b702561a0c3308bcd005f11cc2118492801f001c0e280050b6a16f430d85d50bb20b6416b858104f601c40078331064e02bc5cf8b9710262e6c0c981570a062f442d0873d005e2f52057c007001e054c0af81c50c36065c2ec8503113901f66078c7d1026311203bcc0b1882204c63c402f896a2cc2007c0050b6a16f416c82d704f60c8c8288bfb18ce204c61a804d010a111c6b8846b1acd001e0e280050b6a16f416b829b000e003c191905120aa33ac2c8824d10f623fa007c5bd0b6a175416b858106620c9c2d0858105b2001414d800f00e20a4424680f9037200bc5cf8bb317b22e8c1268324805f054c6878558801f01c40488bab18b216442248d030b422cd425a873d1a09001e3d085bd0b720a6c14881c5000a16d42ea82d70aae38ac0178331064e001c007824d175633dc2c8815f0cee21ec8628d02801f01dc5cf8bb3179a2f140ce82b701b211cc007407782be19dc6d4853d128d001e5ec8d49190a37246d78153011a0adc0ce80d908e6001c625402f8b6a16e42ab85bd064641548608ceb049a240a003c0eb0c81001603e80d100ee0b5c2ea8331000e0c3418582fb005e0a44002803d004609ec3d089ab0c9a193c85690950c7602bc3b48239057e092c29b81ef0c66085c6a4853d0a3e353469d8d39091a1c12057c5d918ba09c43188c2d1922062408f407d80ee0b5c2ea8331000e) (ReplayFast.packedGroup 6 0x1b948228cb705f60334225819302ca03fc0e18463199a31dc6dc812b1b45070e5f28bed182204ac602419383ee01ac84f865102121d640278447020e0f74822821d0a561b940518a2b001633d413c859f055104b611a8126821307dc027821d05321c62055c0cd01563a02083c1f70e660882066d09f03ee013c035823f044204c465b40ab821a041c05580cd0212013c74d8eab1d6a069475081c301da0e5c06b8965052a071c754869321261d22084c14102b23aba066c481021102ae0868107213e111c20c81f7009e01ac0728c390eb20aec17a829d0fbe14dc110873304f608541ee8cb70dca0d2c07481311d7e3a6c75c8ea91cae11e40c986f7212643ac3a48c931d6a3a840d983a71bb60e3a04dc22700d6013c0fb8447213e041c225841901d6026c3ac82f5053a0bec1108733042a0f74372832102b206947778ee9025a3bb204dc537020e112c2238419009e09c40ac8e6b03ee3df404d84b71ed9026e04d85931f8e3b5a04dc0410cf61a0c87586ff043a09ec04d80ab019a101c7a542719d9a3bbc7748ee71cb63b8c25b80cd0566309c23c8eb11dd9089e0278447020e112c0e281a5044e09c418880eb083207dc3ac82f505f6088413d83dd0e66204c3728e73025a39d2188c107038a111c02781c31d363ae472b8eb5057603b403480cb1d623aa432284791d7d09c604186db0fbe16a2113c1c5034a3e4c7608ed901d6089c73c87df1ea20e5c06b81c70d2a1a4c85d909304e21d2417d81ff1e89089e06580410cb2026c13d82f4838707dc74d8eab1cae3a840cd81c3072e3ad4084ca2b1d5d041e0838c391886013c05181f700d608fc11085291799041e0fb806b213e013c1108cb7020e04242948bc90e72089c22584470146020c1888759048206bc4118733179a139c641908e862307dc66881650ba60c4411f4bc9838a089c84f844b009e01ac3ac8bc906ba028c0fb822102ca14a42958215196e0c4408485d31d62002a5e4c75905f60714113844b088e10645e4865d17a23ad47c48f931f2203ac0ce812c97a328ac69e4bc9888e07dc5e88650844f427c0fb804f00d604045e441c38082070c1134bd18e6609025e6c3dd012632dc0849058846b12dc11a40ff81fe2f3c1104bc9996e0882096c4b70259194602786508ffb140c0da84fa8353015411041a5834a068c0ce81a91d9506963fe819b034a3a723fec7fd1d2d16ee2dd834c978b02547e946e781161b9a5e0cc7b0bfd230e7dc8fbd1b6d210e46188430aba20fa461c5610ad6230a5dec06b009a37ea4bbce1911e6083410789769767182c6c085ca958f160c5638af7196d0a2e163820d0515121e0dd8487206e00c422e4baf8b8a173c2a94ba78c3a3cec14c85a89747081c89e4b9f86b222d23d0c55f0f412e6e17584e2972f0f142544b619c1e2a5a59ac0e308c123b659a89fb0ade23b25a9c5df0aca1802598c36116612d4644a856510652cd62b28efa96630e6c8ae86ea958f2cc42964913922615ac2b78ac69227244c48d4b31950e086c29a4b278bfa0cc219ec07108a21f2a15ec35f0679080e2e7820285730b8c1079002842b173c1758fb0815f0af415c8f1480fb01f4057410382060852530c5e30bba2982542c113023600d21fdc13107f500be06c802e95070d5c77849838ad63a6212ac25513050a0e30982829483034c5ee42d586ae0b52424c613109100460d28010849f093c60f4799899e1e6233ac5b90ce908e62398238837b0c640de4a358122440a506c0c90fe9048e16b8122935700e463f476f8bfa1dba1fcc58107f106de0db905a8bcb16042f248498c2e21224abc0fb20251dbe2ee876e87f30d541fc42e985d239f2497c56912ad240e06f887c9047037c6c1462380b240722c9c1a3104506b60d686230b2523162bf8597081a37ba33ac5c10b9e171c33a4873899e2ba2429c4d1200d1ffe2c08e548bdf15b42f783fd0a0e1f6e117854889cb17b427247d38b2a2e423e1c5f319fa1d64694470588a61c1422847a18a0e2fe2340c3570d011e6608d83e309591e5e1ed84a88f1f132c516478d821a40ca3c1c5d70fa51da62b3822f1e6d103e1aa840e8ecf3be42d4432391461e7a101c20306451d3e2648fcc8d1f0dec3478c1484bf1aa412f473b85ca430a385c2130e56408c75985228e0304c419346fd837e13d2378cfff062d1b3e10f82210b02448a364c5cf05d60ba465b8d408d7f17dc274859b0c111a762ae85df21ed1a3e1d883af1b02182a340c329189d0aee14682ba837b06f41c5467786be0dac566433b8af2315c19d4675879e104a32fc92f0ad62c9a32ec4890d710a2e14585228c8313b40e0862c87ab0f5422d463b8b0237aa28dce5d0bc2177c5a9851b1d1a2d4228dc5e10a3642145064637841e2532319cf611e820cdc76a45bd86a20a9a2ddc797068916962c085a88a37178449e44e7812e01bc6f64415812e121c20a44bd85ce1e3a232c5c30ba20c82207c2d7075d0b3e6eb8ead01890ade03782ce81ef0adc07b43bb8aaa3934205840d08b90ee61338d2c86ef070427a436f86a6184c81443358b9e170418f432581f61e0a139c0d704e50c5e1ab83b2861f03643b342f583ee30e410f8fe91b1d0b3e0fb813c8597106422c41118aea0442155c1ff0eb20aaa097c427025d080e10182408577013c8534273856a))) (q (q (ReplayFast.packedGroup 6 0x1afe2b48b568d271afc328c4d50d2619421d1c23d074503fe08a80fe804b00943b3889310ea216c4c188328ecf00943b3477d89962bca3b3c687112d00963b3878b0efa1e2c5488a950a121774012478b8d0e2c823bec77d16351d9e176876715122c044f9898312411df64fc8983124d1d9e3438b068e930dac17285dd11863ee453b87570eaa1d845d881a10dbe1b5c35184831a5a0c044c780d701ed19de3a48a390e9219dc53e474996c20d7c7078a50846f0b9c0df81bb046e0c9a39ecd87064d1a1e34387399fe22bf2378c20d1c25009601289dc8d3b0b8434e46c98bb23ff2343c687162d1b0e3ff80ba8d771764540469389d63252343c6830d0e1a3e4fc9085124d1a1e57e82ed111d1a0e4498afd05da2c6a338c5651645115628484548cb31ca433490108ca33ab406246458d2e1912233c4670ca2118c22f8e668ca33d9c2358e6888cf39ac7bb84671ed1191683f85ca8c4741fc81a860f89d6172a2c9c59311c516be1eb859b8b622a722c9c213119d0bb62658ae483d313ac11a81e9069508d616d8234839b0dec1a48317150607341a58ffa846b0bbc1a582ec814f038405340fd841a25cc16387310d3608d200cc01901f903fe00c80fe8a9700645e240938032024a138c01904e1033600c80cc8a870064311452b80322eca273c0191509136600c8ac687f700641fd44cd80321d9a25ec0190d91105600c841487ef00641fb44ad80321bc2167c019059d04f600c813c890300645ff40f5803203d220fc01920b1102600c8a86876b00645614397803236321a5c0191bb5075e00c81d6868b0064822433d80323302190c019196d0c4600c8c0c85f3006461741cf8032073a17ac0190e790bbe00c8ffe857700647ea40c58032031201ac01900690a7600c8fb684b71604738425987e60a1a12ac01905f1060e00c85f903050886107850705c2380c6bc415189ae2b92060c37f0d0101862b5855d1255009636189088033006401287e08033018400c80bf83ce413a05ac3f321e501c64eb84c90d0d01be239840080db160c72a406b86b20a9a00cc019004b01c40358ef300c1006605f8019065a05446e9878b0f4e00940a8820f0fd2082c3ce8583040e0a74037806d00d609546c28d290b9e17043f583270aca177c7494025817e00643d3832d1ba605443c580250fd615945a985df0eae1d74811867f05e644f42d787bf1a361fc40608545016a151a060c5870fd902d60a88d1b0fe21fac6e980c100da150c15d87e30b3a12ec764402582a217ec68090850fd10066177815104b21fbc3d3878b016a01bc0358019004a096c0c68221041e1fa40e38ab28443054417787b304b21fbc037806b0f16009412d82c30f4e0a7439087f119be13443f0402582a21ecc3d382e10f160a7400c8025040e088433287b50d9a1fac36b85ed045e354c18087f106ba17c46578be91f9d0bbe05f807100d60cc426c845084b32c9c05fc061017e135412c40d381a2034c55e42bb8a8614f45674259817e01c40358450817f1f8414e80bf05de0aec0e2806d00de0c741ae8dd302a21f8c17a8259098229ea17ac1190ef90aee036806b057605a2177c06d00d60aec0b481510f660714036806b02ce043405f8dd30bc60a74037806b0f4e0b846ab8bb7167640e215dc7e10996018205fc0bf1936018205fc2bb017e327c1c8829d193e01c403781510f661fc41b382ef0b9217cc65987ea85df01bc03682fe8577183c030429d853a01ac19e429d80c213543e54271869e0dec797868e83c7078c1da426d84da09c45c6856d165509c62b38561164909b6496895b0abe257a12cc06b0ce108d62b08fb2844f038c0ad90b3096108562e184cd1541071e2bf84d115f103f62ec80fd094a188a0e1c51103ee14ba0d2cba105dd05667ef848b02b213ec0ad84fe82b33f7c05c854f0b4e021402685910f36056445641939c9239fa0acc5a1015738a40c640a38c321682049c0931a95026e1e2844704d9013e02781f70136021405c8c3901461c7c0554153883e3e92083cfa31f52106c7d740a380d6013c0fb80a3013608fc04280b31872041c2a584572256088405581590bf614ac10e85910f0e0b9c0a9415987be2ac20a9cba71399041e0278c3903ee041c11f412d897a16ec81a412b86a20d1204dc1f701360902084c5e114c103fe7db84ae81d303a425d84b51f1503a67c684b71f2d033654284ac8137026c0fb80ab809e088428687d4813707dc12081f7009e1944295821d20c207dc035909f0ca232dc074804f0eb2111c08383dd0dca152c2fd82fb0a6e03342258419014603fc084815902a628ac09580ab034a026c0968e908213070c07f810903ee01ac84f8651196e03a40278759088e041c1ee86e5208a152c2fd82fb0a6e0334041844b01460c8439e8d73179a2ef4055816517fe166c0c98f4f1e96219c7a941c381fe042402781f700d6427c04187590bf6111c083865107ba32dc822821d0a561b942a580a305860aa45658bcd177a02ac0748537213e07dc12c827914561cf41998f6d1eee3dfc2048ed2825b3a247478479025903fe3ac865100d6427c04180cd0bf6013c1ee904501fe056419088c517fd064e35d879281ff013c0fb806b0eb2111c08386510a96028c07f812b979a21240c040ff80d6013c0fb8759088e427c083865107ba) (ReplayFast.packedGroup 6 0x33b42d0831d0b9a14142888585048204c408984e3064e042c1c4838502da41ec3ff834086430d643c1431f9b3a1cbc30442cd80aa01640cb41eb8a1a33f41e28ec6828f003c021857f0b42166484f85f90c22175c19081470a520ec425e83dd0ba607ac1c4841f075d07ae2eb86110bf214a484f84bd0ba615fc2d085991d1a0c6408282b7059a06c438241478642003c021857f0b42166484f8e8d0bf218442eb8d410b9e3fb41d88147071216a40c4844e828f3504288824107b60c7c0a381ea8643003c02185f9213e3a34676857f0a22090479c83b106423cf41f285a10c5616a41c480c501ce1f14021800f1d1a0f3a1f2c5cf0e010ec6021800f1d1a24e21cbd00917390d065b48aa305c60d044d7413587be04d21bcd09f0a621734287851109ce12ba0f5c5cf0b8206c422941c38a1a17ec84f852f1d6e18541f383df1db613d209ac50d07ce13d2007c00f008607ac1bc857f0b4213541d8848f09f5003e021857f03d60de40e1909f09b2168425e8cbb0bf63cec4628397083e04d427884d50382003c22841c3808615fc0f583790b4216a41fd82dd201240342bf8cbb0bf63cec1f2821d038633f4222850287f707ac0f1837983d6010c2bf909f06f233c420883fb15ee144e14e84e389ce37a2250c48f14b912461d584fe882300741f3846506390fee2fe804303f20de420883fb16a1119667885d7213e14b42e685c70b821e72208c57f19e217ec6c78f3b0a1a1ee21bcc1eb082224e4021857f0a1a0de45ae8b9d0086363c1e287330b2e3cec84f82d90532119418882f509fd119600587828823010c2fe81f91f32222c1fdc56f0ac620fa1bec115095d07ae1fd81eb00860df4205c3e11ded0df61be83ce87f707ac021857f113a0fde1f084cf01990f6e288833584820cd21e7cb450aca24d21d8c57f1b950ebe45184a0872f111c0278cfc86fb07ac0219069166d0de62bf8d410e6e14ba195c4a30ba50c7e2e78318819b33c484f852d0b9a144406641eb808607ac2fe81f9047a224218ed09f0a6a14bc1f38408827b175c84f8409027a350218ccc39064d0c4e0b38b3502c90c2628884e6847b15bc2b1895083d717f402181f90afe363c79d805d0a1a17ec84f81eb19e23b1c1a2823d09ea00d414e84e70302138a0f5c05d0a1a17ec2eb909f1e6a0fac55684db15fe0f1467e804f08222f3c36a81eb0612059a12cc5f90712183a08dc61304b1010e02183130236018485883190aca22fa18cc11b0086018418990b110790c4e0218061023617f4858884284a72bc42b2891a8237010c07d4117822e046a0f1c1e710f503ee5cc80fb129d07461ab8dbe82d3030c2ce411b92ba15945c741178aba15ac4b040fb8aca2e0a030c92f00c224bc338892881571efc484404380860ca42fd863b02360de41be80ab03c602e42cb85a10b4e0e9c08b84ff10f60aa418c889b197a41fc00e80fb1a49045e021811b06520df40f185970b4e0e9c2d080b906f202ac31d85fd03a2094c65e84db036e05940b481170109094e021811b06f202ac44e41d18086046c194837d03c61f4c2fd84ed063d046e021863b065217ec340811b113602ae02180bf0155046e1a7832a8157010c19480ab01860df40e881330d020ec41cb831d08ca1adc30b854f0faa133c1ed40ab8bb2010c19485fb213e0ebc0f185971aa21e6c2d385a107f602ac08d811307ee154c129855106260f3c27340ab874e078c05c87b5015606442c8895720fd078e84f82ef018a1c640f143af8bf6427c0218329075e0bbc2cb87df07f7427c267840d08150ebe38c83ae87ab1d4440d4397a13e1e6c1cb837d0761063673088e6828702dc7b2405f89862502021c18d0086427c0a186fd03821a4c84f81c1099e17ec81f805f213e133c2d3903f0bb217ec3c58553062206242e685150a26114c3cc83fb09ce058a0a1c043031a427c31686fd0286165c1ea81b5215e13b20a1c1430b4e12442a646fd808613c437e47b5907615ac45c46fd9c422d922a6d03f099e17ec84f805f8b4e017c205c7b50aa1017e11e840b081a153427382f9146a062427a821f07c6017a20fd09f05f216921edc5d9213e11346ee83db083d13d62ec829d083d06363f68043213e13d40e0818d0d2716542cb83d4831b427c02187ed09ea07042d3818d1ce216043498feb09dd063684f81c10b4e0f5405c818c89eb1fb4021909f0c5a13d42cb83d50fd613543fe44f58fda427c27a80b90186169c0c6c18d057513d602187ed213e18b41ea85a7092302dc70043d589ea031426a8eac82871e2c2fd8553175e0cd437e8327028621ea18fc597081a0c7c1ea8550863f165c2068490859b0b3418f47ed808613c43f5c9350ad62d0a3f4c055031d1bf62fd862d0dfa0c9a3f1c6190b51003e0078e9e8fc3247c2b58af48fab22e42b488908f6b14542e6851309ce12aa021c7df07e2132c1f887b50faa010c2ca865e80870fc43da87d50b2e13ec31080430a051f562fd85510faa12745cb47b58b9a144c3da83ed09511f7e58a87a78ade15a44a742a98aaa154c2458f0e83530a9c0d482a887e31e9c1f847d59fbe02e471a47bf8ad2243a32fc65f0ade1efa3e5c00520ed1efe2b4895c8f6b356425547b38736071428147a78ade15a449b479d8a8612ba3c9c1cf0a051e2e2cb840d0aa91d9e4fc8569143d)) (q (ReplayFast.packedGroup 6 0x3cfc78d851f0aea09344ac420184a21c520ffc2b10e29070e26784ab099e1e5c273417b88c63992021c04302f6009485883ce8087045c31d817b004a427c02184d9118a3cec0ee81c305f1010e0bd909f0222165c02184c10f261faa021c11703ba0b0c088858504b618ec0ff807d1f7e010c32487e083ff045c0bd858103ba001447741dd8b4a045a0e5c1ff047e07dc15341119c56045a011c5a7213e045c17c825b0a6e18ec13d800f03fe08fc100803303da008c22e807d071a3d7c7ae8f631e7e11dc08841c38d8a072a0d4c279035105ee08b817b016e02e420f417b801e05ec06181170b02009484f81d5038613041e782bb09f5070e0128117213e070c26c801d2136003c0bd85810c7617f4198889d0b42122426a8e6c83ab16042cb878b0f3608fc0ea82aa839b0d5482b41af85f20a34011417b804a045c84f889d0b4a135427882f9036a140a08bc025035e045c0ee81cd042205ea0e6d09f17b6131c85781cd0e0a13ac07180c4842315fc1fb41dd804a045c0ee823d0afe0b3c79e81af0422135438242cf804a078c0ee423d804a070c85881dc8423427c2d490770311073627485990c1a073427f41e98c5607a208bc025022e0844205823c84a70dcc1f084110b9a0df4204423d8422045c2bf81af03ba16842d48dcb091e2f5c83e4211822e0094858817b835e03ea08bc025035e084408b8b9d0afe16840f1907c822f06bc08b8253035e084401281c317b642bc26e81c5047a289c0bd4253804a078c108423d84a615742b5891c84231ed4012889d07c23ce41b985110afe104410e41dd879e06be012800f213e06bc11e81dd042202ec12ac4c704a908461088cd90c5a08ae0e0838a83bb00940d790b1004a08f40d7906903ba02ec007822a83bb009411e81af0176003c84f81dd06ae3bdc08c81d90f62065a164c57f0bae3ff211ec025035e42c459b422b871a01f400785fd043e0cc40c98efe8087003c0214211a13e18442fb8e710b2a18b41c086190b4e0bbc206878b0f821a2a0fdc7590aa9077605b80b903ba0e4c25641cd8ed6169a0e1c8350ad6227a0d6c483035901f6007807d039a15ac3f081c306be24120e6c00f11ea15ac03e41c3922215ac55d41af804a06bc834889a835f06bc416856b10a106be01281af0ad6070c0e6886511723aec2819023038a1bb44f381e3110d07362608fb90eae408c75d88648387003c43841af835e20f4420882f08aa20d20d7c00f106105ee00788310ad621c2021c9050ad629e2012c043035e0bb401240ab8bc602ac549402582f6009484441af82f600945a8417b808605ec1768025047905ee2b1856f004a20fa0a3c2d7039902ae594899901562b22084d05703f102ae13382e11f6a0d7c61986e10dbe0b2480086af0dda451c10883030e4a0e6a02fc9930416248a021c939004b017c02181470bb202ac01280cd8c260fca012c3590bb217f40128583210607e2055c05f0086051c84f80ab0a1a160c57b8d5d19e20a7427188908157017c02181470d76009202fc04300be3a342fe81f9111d017e0a3805f05da010c44980430ad620ca02fc043004a02ec4484043828e427c02185810212017c57b8cf10822144a02fc1470086096c29b863b0ad21764540856f019a197c055891300be1d22084c0430b0215bc0a3909f0f4e143479d8af719e235740d781c31c3a003c12d810906a217f4198909f006a0a7410384e702f63e0c5e383130982180c3ab90231426199447e41c380861e9c0d7825b15ee051c2868d5d213e0a7479d8e2b001e1614103858119e22bdc2b7909f09ce12ac26081fb063906be31d8043828e010c79d81c3059e3fcc2bf8cf1001e363c79d85a10b2e16141f385fd213e3a340fc856f064e387418c82070ade003c451831d04563efc26e835d069a16ec0d789ca864f0e341ad906d20510b3e16781c28633130c41b42cf817e051a0e1c0430386130c74685fd03f222aa0e1c0431d1a17f479d820703f2070c2b7800f11fd05ee0bd90be8387353c431416f85de169a021c1470086070c17686be8087070c02182ed028d010e3b381c3017605bc2f186030eae1b7c2b4856f11ae2564055804304ce197c6528722838715a42b7883c82df15a4066414787e2003c7468f3b040e051c167816f157e2c1c52289f31242070c17083270e4105be2b7816e859f003c18c82cf153e15bc3ab902303850c9e12886cd0dae3fe218ec9051a9e23ca18cca0b1a9e296a167c8e51a9e23ea0fdc8f51f7d051e31d81468387291433289f282df130c49841479f320fc209ec4c3166504c6133900a82272a7c3aa8fbb0ff6230c24183670ec21a8c36b8757204623ac3ca866515723ccc6e68399033a05ba066c00f120215bc5254043804a15bc2b480ab008623ac4ac88d706d6099c6ca8a9e8087003c47c85691201003e84f800f028e05b4021857f19e23a3408985f90c22175c0668af704361ffc120829d09ce0d1409e85d302620f940858389070a41ea0b6c5f904b2132c16740cd8086003c2fc8147022615fc45181fb0b421664678909f1d1a18440b6837f070a41fc1cb81c3019a14a400c905706b6063c36285a88387010c0fd88a3028e003c2fc861108ca175c294832a82db17e418c85cb026613ba089c147001e17e43088043213e0de41f383e107be070c1a288ed0afe) (q (ReplayFast.packedGroup 6 0x178c3008757204602940128ebb1215034e44c88a107fa222a052c02512f901f659b80498092132c00685fd06623e12024c04910c6012400b81670bfa102c0fc8109034e0d4c0ea4049802e178c00686010eae408c2fe8c87021a01248558331026d012602485e302ce0034300801720d6081c00f8f3b112222ec285818107ae22ac2f186010eba19fc0d4850b20d61d5c8118c87008a0b843aa86d70cfa01f41fe81cb0a92110c11780d30ef203ea024c00d02ce005c28c8025081617f408483531545009683585e30c021d5c8118c87008a0b843aa86d70dbe04c41af82bd2016047418180f303e2085c052810e802f003401280170092044e42e8a01098627cc8588a04809308045a180492162227a024c13d1601005e012804910ba003400b889e809300940898a070226012401290b10bc6003430087570e5604920b5c96b0262277a092c82113e5044e0068017004a2ce2024c049004a2d0a024c025001a281400bc5e31726426402486010eae1cfc4e785090eaa1b5c81182e1190e082454e8305002e125c24c871080fb0d940928302804b009403e8113032a0bb445741138bc6003430087572046044c4dd894f1d76287a089c5e30a12064c7e2407d8bfa0cc4006816b004a059c006807d0226064c8358a1e8227178c1188b9280fb003405d822700fa25c409889e480fb178c30087550dae1d5c811906b00fa04c41af811d11ad01f64658ebb121d00962f18167001a18043b086a3004a130403e8503038a36ec2d2407d801a059c01282330982178c30087550dae1d5c811811905da069c25883d717ea253c50f811d06ce2e12012c5d9001a009426582ed150222bc2f186010eae1cac3aa823d00fa0b9442b402582ce003401288b9001a059c01285e30c021d5c811909902fa218a012c5e30c021d5436b87572046069c1088a1f170a0d9c012811d0225065626585e3001a18043ab872b17ea08041eb84b1046e27dc2618194846722e41008862844f178c30087570a12426403e83d719f2125439d89e2842301f450941fb8a161f6a09bc4cb026e089c281416783f6003410881670bfa0cc41198880849b13547c242338afe2e9443f816b0986220a0b5c4cb1f09059e11981fb110104de26584ab02d6059c24f81d3026d08ce10881fb046508f62848521154e18e211bc4cb0a0605345104233801a178c2658233021a12c41eb8bf5110d08ce2f186010eae408c6438858842322140fdc00d15be07ec2f190b10bae17f4176857f021227ac50488ef06b229fc4c48bc1041624520fdc00d15be42c40fd82ed141107ee2f18233216208442ff87570e56408c0fd4211846e28247288210846f076c1ac8197013e1e3c2658ccb096108461088ad28467178c08681191afa27aa108c821157d08062f186010eae408c643906b0eaa1b5c1708305008a18043ab873f0a12273c5fa8209218603c41de8707008d07fe1078664823b178c3328e3904923cca08ac11d022a102207fc3590212007c26c83e115ee086c07f41fb83f6246c4c68ebb13dd07ee63981ef919a2384106896683bb099c2c3901083ab278c098896e802f01244e785090bc60b846438209153a0c141de80f10936005a0e5c50b0b120ffc2a241a98a16162c11941a78c221ffa0cac821142106063ab90230eaa16c4701417d9a9e0f5c28e859a82f7132c8024117870608da088c6130d850186030826c8207036c3ad404d862a040a025d0dd003a060430b8613009601340ca40fb80c642a207bc1a70e39033606b817c81030684187407d8c0a1d5c811872b0a1216bc6624043898e4012012c5871185008e2f085e314bd003602181170b02003401186111ca9008e0128043001a102c2ec8117001e17f431d833100460e3403e8d6507e5008e2ec80cc801b010c08b8581004a0fdc0128043022e160400680231e7a107c07d84eb17b5008e08b80430b0200941fb8117001a010c2c087b50b4212846e5401f87c23ce2006c1170c76010c2c0802520ce096c29b85d9001e17f4198800d06b204440ee807d071a35942cf8022801b045c31d85fd001e0cc40218581004a419c12d853703ba01f41c68f5f003e00342cb80230d8a399487d808080473d7c2c0827b0e323d1c0e581a901b63c6c0f682b1040100367af863b0832427c2d381fb1ec60b643628759081a11dc0628e651e360664067800d1c4a11ac23184471fde3e1a00fc00f022e18ec12d81dd071a010c2c0802520ce01f42fe83311dfe008c38c829f1cca3d7c067828f1e7e007c2cb841f033214dc0bd8f1b049a03dc23184731eba3fbc7ad417b801e045c31d825b03ba0e340218581004a419c03e85fd0662008c38c829f1cca3d7c00f8597047e00cc22e808188c63d72011c01f0b2e003c08b863b04b607741c680430b020094833807d0bfa0cc477f8f5f0a6e008c16c90fb1eba020484d817a804709ec7a381cb0352036c12b8f1b03da07fa00fc00f022e18ec12d81dd071a010c2c0802520ce01f42fe83311dfe007c00781170c76096c0ee838d0bfa0cc40218581004a419c03e8f5f1ec611dc2d382d90a6e427c0ea802321360be478d8e6503320afc12681ef0112033c140401f9ec63bfc2c09067003e084411f83bb1eb9077608b81dd06a2184c02185d90b3e0442040c3e3099e02042294211803e0f8c13c823f1eb2) (ReplayFast.packedGroup 6 0x3c0bc81e1001e1ab437587570e56421485788cf104223620bcc6ad042e20b2021c26d022a054c021825702f223a212bc153022a09b443081e1001e1bac3ab872b04ae42bc14088e284af010c0bcc00f04ad010e4b7800f0dd61d5c395817900860a044b4417982f2231a140c821143109b608a800f02a6007c13686ad11a2003c356828084db25ac00782ab04af1bac3ab872b1c2e2862113c26d1069085e356817882a7054c00f8115139228a44ae820b001e07461948f0482a70454007801f0dd61d5c81181531362074459c8a15042e089c4a74217803e05ec59c41d1936217ec00786eb0eae408c41e8865209621e47218bb482a7045400f81d102a6007c10b800f0dd61d5c811817b129e287c113d04b02222aba0a9c01f022a074400786eb0eaa3eec3ab873f204620f44328ee120960b7c43c834f02a5085e00f8b3883a3268c0e889bb008621420e8c00f1386265c4e286eb0eba19fc2ee8d61135904560068114808b0d5c260811903a207640224115853e007c10b8115044e095c46a4115803e0a7c10b8115138237e44ed86bd1431045600f829f022a0ab410b86eb0eae1cac29383d70d5a14944fc8ef710c50ab600f829f042e064c2d5896e842f253c10b86eb0eae408c0c98a1f0cca29b208ac29f003e045411386eb126e1d5c468870b11d1045600f8115053f0a7c00f80bf12760aae49b88d10d5a239214fc29f05620ab42659005057a0aac385886885571d5c15542bd8996401442a42b1853e007c10bca2914f2085c4e442ad853e007c5a689a71bf2282a155c6011bf2276a14fc0bf003e1bac3ab872b053e0aac35681e30a4a27ca155c6eb0eae408c52a8ebb140d0a7e4d18281a10a25aa136d08510b9095e35688e8844f23744ae8df911e5075e8428a12837b42144314179a10a211a099c1d9062d04565a19085140902f6107869c813f38644ff401f9e76027c00f82aa813f089c12b829f050202f430887ff16c60d642bf81790bca027c55940f59fca152a05ec57f053e0a0415580bd0a66200c08a40bd85560f9c14f82810176089c12b905f04da15fc2eb80f5098228b42e685d1100602f207ac281053e02ec00686050eae408c5518a13135e412c4a140bd823217e430880f50ba6128c09980bd1bbe1dd40de830b03ae0592155c29f166d095e12b8280853f0a7c8588280853f0a7c1768280853f3ce414081db053e175c2bf88ef044e09647fb90351b4e2aca153c7f308110a7e140826d0bfa15fc0fc8f39173a0f8416185a11b96123c27f84fb038a13043b78abd15a104ce05b80c302660e2485981631fa2377a08bcde10d1a045c24784ee851f2d6c58f4281913633b4456850f0a2217343c084e284cb0d5c1948264822b173408a84ae84db09b45ce839f16fd080e2e685c7040509b679d8227065233b45b18334846f08dc59042578bfa07e2126c1e106ae0f5211bc4c316bd03ce2e180f2844f089c5bf8357002d089e113886d1e76089c5b182430afe005c2eb823707f2156441a88a11fc608bc19c4237849a3cec1138a57001a20d411b884c849b2174113c227115908f675d902516a508de87a8eba8467391411a4227817e005a10bc20b20d5084639e8cf4840b41f42d040f58ba6081414e40bd9fca13bc16e80bd01e9082614286ab1691080632c8c728093160402441a987fa1da2097c1a9160900f601e812e82a722fc5e188c080ef054c3af807683f709dc2d041f5a09a190a0eac5070a8a2ea42914153956e2bbc1af8a74820f041c21481d51f42108c7ce4107820e054c7cf84251f350756217841d1f4d072e71b8f95084e3e3a0d4c3d9169506962108f0c82cf06940b38441086a10ec71d41a582ce069421b842f1c9d069671f843d1f41065601883ee82cf059c0ca84310866394a0cace4b08723eba0c8c8db0ada271a0c0d113067105ae0b58e1082fb05f429d853d1ee905f678f85391e5505ae78f84271e45059e7d18f9f087e38f209ec54f04ed04de22c8d9882633c042138f02824b3824705841b1c0d04760d28c7282270fd41db841b078103fe39682771be903ce24f864481571a1c4ff40178156005c52940ab8156005c176886e81a744f451840ab94c6005e00b88b301560bb400b8b3c8157005c5b440a58a16161c731407d8b02325a024c74505f20ab40624045832225944d2402593e6130c5004017808a009400b804902260bb403e885f0986216a03ec3e1046e42aa024ca05141e27e42058862808b00340b38017004a0124456906b040e13045b1906b040e3cec2bf85e30c021d5c8118c87008a1d5436b82e1060a1d8435185fd19da16a42d085350f66090428283cb05863674673836506c60cc431c839d1ee63dec7c08f2901e203641df8473011e07d4843404982ce00348358207004a130400b804915ca15fc2eb88ef001a41ac1038f3b0bc618043ab9023190e043436f807d13421ea454d407d8afe175c47782e1098200345168ae9092a36b405584c316b101262fe83590e8a03fc5b1804921620422024cf3b0bfa0cc449a824119422d12012c049004a2174006802500fa012400b906b040e3cec2fe8331049a178c300875d0cfe228441a80d303f5009603e8049002e059c01285d70bfa15fc858810911de0d640b5402580fa012400b90b102ce00342eb85190bfa15fc08488ef06b2))))) (q (q (q (ReplayFast.packedGroup 6 0x35ac141903b04f6429417a84810eca105c85a90f908f60b42089c021006200cc7f78de5022500de0108123058a073401081230c2600cc11f8339006e242409b817e806f00840918033039a08fc19c85c70b7e184430981d50dba09d46cc803704d20db47f785b70cee0cdc2ab853d05ae191c133899883ab0734010812306ea094449241378b8e16fc11282510aae04dc1ba41cd8042048c123417f945e24241178a928247184430980850172411c381406b8bd20c046d8901880bf14342f987591d8d013e4fa805f158201ac0918a47172216141bf85f9009e2c34587850b124605fc20782711326241c545417f80be2b040918329148d048e491817f1622048c4c9804f047a2c320bfc06b00be40bc5604023840e008a091c06b00be2b0409181cd161501b61b584e480d7223402f8ac10c76048c585805f158207e469a8a4705c215fc58985d7009e2c344c98b0f11de142c2c38a8b04ce0dac19d405f82462c2c02f8b130c2201ac4c98afb00da2232035cb0f00d62a2c4918135858e05fa035c12305ca2c2a02fc04f161a04d431081231616017c0fc888c80bf017c6af9021148d017e02785e700be01ac313876d0e7e013c5868b0f0a1615e2035c367148e081c0918b0b2042007c588405f80d62a2c02785e702462c2c13181d51a5e0d741b38a4705ce04ac02f41d584c6081c161827d1326160c2de406b809e179c0918b0b05c60d840ea89870c4e081c3b687730dbe1a8c76f898f111a098c161827d1326160c03541d5809e2c3409ac587161d048e091820f1245048e0918a8b009e2c34283913d0da619e449185610a45048e199804f0a321a1c58985e7161a141c58785871246083c2b08523040204740ea87290e62098c3bb86670d361bdc37f80a50a8e439432b8a47045a08a45da826f15820b1c1458a0d04c1013e09a804f0d0e2c4c58582cf0b0a2c3c15f8b110bba003415682d51f821804103835d0eae1cfc808826302462b041b08a8b05ce04aa09ac04f0d0e2c4c58582cf0b0a264c4fa8213026a291c6af8ac1035a38545884135826a248a10dc00f0d5904d64fa82d9009f0b3c2ca89f505d617ec2868b130466264c2c18d8515ee14b4103821b03d6013c17585fb026a0af4588413585d617ec2eb87e5001e37cc1238a8b026a0b9c3c3423385d609ec11942eb948e363c79d820705d62bdc4fa823f03d617cc588800d20d50bae52382cf0b2a2c4c2f48b0f0b0a264c1728a8b07720dac61142e58bae15fc477888c859f0b3c49142d5961e1464284868705aa2c4a167c2cf13ea27c416ccb0b161e1424107868716260b5480f8b1085ab00346a242cf93e22c2c1568b11057f17cc15ecbe9161105fe105898102fe412a10cc21b043200d2158c57f0b42339c24486b91a81079e0f388e113de082c4c6415385da054a156c1ad002d089e113859285572de4534822f12950a7e856908b097611fc74a82a084130b1c104429d887e10947184195803a0652140c2eb0a2d09b678f847f1e4d09ae0078fc084cb09ac1328c8e84d7160c28882190a6509962e68d5d0539095e83b8feb09ed08d62bf837310e633c418442338bf6363c79d81eb00ba1dc2118c675207a14b20f7c1ef215d089e107820d12d1085e3438acc831b0634730820d12d908561e9845a83df13345ed41e99e0e3c24213812483cf14640f741d7a0461b7c0de41d18b7e35ba0ded1470f1a15020d6c519031718ec0c0c21f004505e60bc860082f739842d5416f801a218408a82070b5504560bd8115044e21840b7800f1bf21aec427411582de218444d8877001e146c459860117ea142408a416f8046005a099c6110d91044610a902a817f290c57f4045858206b2021c0d90315008e021800d017e0304021800d017e008c2c082d718be0b54099838106963902011c11102a6007c00680bf0222008c022415383ae250a022c0bb1686285455780451c922f02088c043001a02fc0888c6d06ae07a45eb411198da04441c08bd709d205ba05fc63b02f606f402180bf172216140bd801f02a6060473081d08303286442382310402099c4f040bf817e05ec0c080bf10c50606842883a817f02fc41a817b003e06042d685e312c6299c80189d2830305ec0c0820f008605ec00f80bf03c61a1c1f483d91e15044630684e909d60bbc7428110830305ec50c86bd108d05ee00f88ae82a70dec1a48153046a1acc119415386f60d3c088c1e70765010e0068111003e054c0218b85210a25520bccbf5022b1d5c3aa83d705f9010e0bc8115008607841aa82d7024634dc3db826512f20e4c4fe8f4c82f3045402181e1024634dc3db834302f104560a98845008604540a988a682f30d544fe9004822b17643d7811482a7010c0bc82d70b0207640a9417982f206f40bc801f117105e602182d70b02079c0a9c7b706ba45547e04111822228940a9811105da282a0a9c11110d104561aa858105ae048c1fc90291a3215640c083748223003402181110dd61d741aa858105ae28648aa826a8223007c50f801f02220bb44324111803e281a021c11502a6010c088800f1bf2421446e411180862894021811502a604440bd804310d10446505800f1bf2269a021c153022a09b40218179001e1ab446a821702f2003c35686eb0eae1cac4c1820f18e604444c2421782f206f60de883a82f3) (ReplayFast.packedGroup 6 0x11c339807e804f009c7ec8f26804f3c8c0208e5f1e4a009c0c38edd034203640e486990cc2020436340278082397c2ac80268107000c07c40279e4a004c7418e110076009c791408188460b2c78f40419e46093c79182711fde02047928f23019e004c74180411e3e118c79083c701063b747aa8f231e3e11cc79284231e4e1d8c2498e110e120a7c0a08ea28107118c79080cf005e1c3c31e81c903423d5479340819e46093c0408003089642ca040cf23019e38442358f1d0102283432b84630cc23c8404182d31e3d020e222845881033c8c0b582cb04e101fe0098e8301da066c344817080f73a8c07582a080a712cc25d82331e49010e0df81b51d461c4c76e4015847a3c8a009c013002a3c7403f8f228073117c79140159e46014c0098003002a0f1c790887d00f5005678f80811c2200547928423008600e472f40819e3e0054792842308e609f426287171e52422c3bb84071e4219740be40539e46010c72f846301b9010e00180130e95005600a8f2300863c7425380431e3a004c001887d1c8e020c72f401589aa0052021c07f0027345c68a80131cbe000c02980b4802700540408f1d002638440218edd1e4602e40648a0d0136194c6638f268173140c27f8d1302d5010e00981851d9e010c7088f2301723ca2065c1a3215a02c4050863117c20da417d833307163c6a05cc1a3087e283432680b11039004e05c8f23002a020478e80cb02aa3c940e2850101be3c7c211847304ea067438984b700261a4206fc4470e4d032e06581db1db903767f78f208027422c8568401002604a200ac015166d031e001827305663cac17a8f1a80b73844887805a80ff000c063405b941a01fc72f8a330e8638ba00acf2301ba3c9400a80df000610bc21e8f1d1c22016c04240df8232224201cc03909663c9c2318f551e4100e650686530c7e131200ac119083203747928f230006005478f844d08a211cc43e813b1cbe3a8c06787f90d4e13ca00ac11901ba005422985591fde119a00ac11901ba3c8c00184a510fa111c72f8039002a09c201cce110072427c0e18f250006345468b840d05d2037c0138f2681bf07d40da80c481bb129c78e8f2300060464063c74b04c102e60a68edc815b0e5470880d50116345468b80b907420eac78d8f17056628cc05640b980ae000c36d8ef50f622efc14b8f171a221f9c78a40b7828a3a8a041c463078e3c8201ec19f033a3c6c0268ea28007020c79280dd1c2207cc72f80df1dba3c8c0708f1700c608b406380b7023e3c7c239803d1e560ad408187630e12000c01d80a11d06066c1928ece807b3c8c08f8f1f08e607cc72f80831e4a037470880df1dba038478b803d045a02e409c824b0006082478d862b0a060dda104c063019a082209ccf230272047e08f8f1d01ba38440f98e5f01be3b7479180e11e2e00f411683c50e5e14dc7948a331482195432b86cb0cb6198436085710ae6040c78d800f035a3cac315862e823f020c06e81f31cbe3c8c1eb811f08be3c84229845883e708a401e40dd81ba397c01e8f2304de07ca13ec4b704eb04ec751426f81ba020472f424f88d63c72041c03d0106397c114cf2308d607ce78e809b88c61f1c7904083845a03740708e111e2e020c791809b02733c7c239822d018e1d4a08fc0dd1c223c7c0708f171e4611cc1168f2904ea1f2204dc03d045a3c8c6898f1d1e52026c72f80dd01c238445198f170f92195422f865b1e42005429b800d0ae5026e01e8d131e3a02062358f2280f7118c72f403d9e4600f472f82711e4602e423586b91e39010e09c8ea2807b01ec78f80811e4e3c8404780df1dba038478b80691e4608b401e80431e2900f607080dd1e46026c01e80b3852a3fca01ece111a2200f477a409b8cae19841168f2308ea031c2494081817243ea03dcf2700f6020479083cd0136397c07080b281373c9c03d80811e420f3404d8e1101ca02ce78b82b50dca3caa04dcf2308ea08b40638753045a2832040cf2308ea08b4040870d221e026c78b80e101ca08a472f409b845a3c8c0598e5f08be3c7408f809b1c21047e12789aa816708b406e8e11010729047944081845a3c8c2318e5f01c2047c78b407b9e463c9c23a807b1cbe037407080df1e2e020c7088edd1e4608b406380630e1a1c248878081000601e2041c22d023e3c8a03dcf231e4e11d406380b9011201ec7518065035619b4331846b1e3a138425a88891e4901ee7918f2708ea08b406380b90166020c76e80e303e6384478b803904de01ec13ac6570cc2047a137ce11049e3c5a041c0891e463c9c1378081010609c62318f208107018c708808308b109be1168f23018e193423584631e3a3c8422c84470fea3842116cf23017210641168f25085e108c78e871f1e3d08b611680b904de222478e426f9e4610cc70880dd04c311ac72f423d88be3c82116cf2302d63c7c20d8f1d01ba08b472f423382923a8a116cf230172118c35c8f208453283470842098e12192a100cc4d1896187a0eace2712e50736656897282ff003c6fc41378bea388a089c6131b2240da033c2530211010e1578042806f0d841044033811a1d32018c8f1006225ec73d89748063256c4bd89c680130084018802d0066184c3088009024600dc11f833900ce044c00583c31b320e3482490fd04f241fc0478375072a)) (q (ReplayFast.packedGroup 6 0xe9415d40478afe011c2d4405b8afe007c7f9909f0086175c00b80690c223a3427590830bf216842818c390c56016a034c57f00c7095c2d4405ba076228c0968e2d03620d6c2e883450a861fa2029c58513e1011e27484eb05dd00de13380368087010c2bf85d70b52011c80482991502187c8418ea700a5011e2bf80470b5213e42eb83a70922014e158800a808f010c2bf85d709f613342d485a1012e320c1d5859f0532425a022c4cd09f5010e2bf804309ae2be2021c04303b613ec265801f1149010e0218f3b0afe27c433584cc8087074c0f2857f0b420d2c00f881080233d8476a8f411e920044737404192c6237c4648213120100f64bb895d1392082c514403b806233aa01cc1cb053a3e242168e32806700345fa402f870a0b9c2dd40278b9a14a4257401586c209aa009c95315da2e2c4df8ab5026a288a001ccb31ec100060178edd002a3c740008f23004e3c842318e5f00ae000c708841900263a0c01d80d500f2193c83188231d9e03b408740019e46009c7908ca900263a0c0018e11007600041e28fdf1e4611bc01987631e4900ce00083c51fbe3b1481e802f1dba0514000848b1e4e000c7088f2301aa3cac23780131d0600ec0138f21011e3a8c0d580331e2e0ad451980fa80673cac000848b1e4e000c70880d50a6e018c0178edd004e3c840478033008a3c6a019c0c3074e33641c78dff1bb1000e0008083008d0006001802f1dba00040a0816a800700bc76e8f230002000c06a80808007009c79080031e3e1ddc37f8657005e3b7400080131d0623dc040400380063c8c0178edd004e3c8422f8f1d08c6240c72f4003805e3b7400081450006010472f8f2300ae010c78e40039e3e3c942598f27000638440178edd0066076c78f8f25085600e4000810500263a0c01d802f1dba009c7908f1f077e01a404780411cbe02440c38ecf1e4603b406a804300f23c7432683c90c6a07b401a40399e4a02fc7e584ec80671144001c02f1dba0504000cea31e46004c74180eb004e3c8478f83bf00d200bc76e808f0006118c22f8e5f1e3a015c3d888231d9e068c01980d501b6384478b815b05220a6c7928f151dea12dc00081f1054900ce0d180131d0603ac01990730cf500ce0d180131d0603ac0138f211e3e11e4034802f1dba023c5dd82a1096e3c9c79281b502b638440b5803b00f202b4065864c805f004c741802f03423c8c06c81c90d2a42ec0198f1f007201ea019c0411cbe005478e800310fa015c87983590066345c1e2878307d900e67918f1f007a05ac2118038807b009c79083bf221e435479180d900263a0c037803d11ee3842021c027047900ce79180271e4232a40218f1f083200bc0d080131d06111c0198e10808710640178f230342009c79083bf002a3c740218f25096601bc37a86fa808710640178f2301b20684225805b231100f6029802e8073052479240338076092c8888606805f009c790802f08e23c8a017c0331e4e00e403f8f2b005e3c6c0cf8f27004e3c8404780131d06000c01e8e110076034412580930ca602bc31e80430a9500f603f8f2b005e3c6c0198f27038a004c001803d0142026c057854b037e0592050cf27004e3c840348f1f1e46037c654409b805e3c6c0cf80271e42023c050869104fe3c8a049c063012501fe0198f2700fe00e601c8f2280ff00bc78d82c1033e009c790808f00263a0c03f8e1100c600ec0688093a0a6092a03fc0151e3a00bc78d82c11e4e037c78f80691e46067c0138f21011e036483a403d81b23c8a017c0331e4a3c8c0018f270082397c04882f51e5600e401e8f1f004e3c841df8f2917964354386802e807b000c04881c10916031201ccf25083210bc2118f1d0e4e3c7a019cf27007201fc019804102d6164472f403380263a0c79380931c2200ec06880790c9a02c4856910f008e009c79080391e3e11e4034808f0082397c02b803d1d4603ac0ce8127014200cc0dd81c11d9e3c6c1b48120807b3c9c02380411cbe015c048807f009e00e478f80271e4211e41df80131d06024c708803b01a201e4326908b080617ac88780690982023c0018d151a2e06fc019819b007a067c7678f1b02022f1c17a831b1e561ba429f803503da18d407780f10b6612fa019c091004e3c8423c8069011e000c05080c7018a3c5c2478f2b0066306478a4093808e01fc00190b280ff011c20c80271e4200e478f83bf08f201a404780131d06000c2258f231c223ca406c803b00f2427c02d864d0d12422c856840302fa0bd478d819f019a05dc78a854b037606fc7678ea301da048440c8c33024d011e78e8015804e005201cc0271e42344c01c8f1c804f3f640238edd1e46036479381a103923ac478e80270d2a443c7d68e1100fe08ec78f407f9d623c7434a910f1f5a384486a8f2700a608e2023ceb11e3a009c04b80031e46011c708806301aa3eb432680b100fe026c78f84851e52051475180c5082a024c0cc81b31e4e3b3c61f8f1b08ea1b9c1b481748137009c05b802700fe3ac478e80471c223eb432690ad00060a8420a8f2680ff004c74180eb016d011e0ad80279fde011c7938f251e3e12cc13680131d06009c76780ed01ed011e3e38f1d00263a0c0138ecf01da3c94023866f016201fc76e81710152068c3128ea301030504708407f80263a0c0138ecf01da) (ReplayFast.packedGroup 6 0x19c04387d901361e92043c207003e022a033c08b0fba003405287d901621d5c36f80a90afe022c3bd85fd010e0d4c03387ce8163022c057c00d015b00cc30240a598e62e844e7409b841e1e22045c77f101e02940a8809b017602bc046808b015a026c04487d7104e2a8c3d1833f0dc605cc4f88193051102be05685850116023c04687d7104e2a8c40f833f18ae15ea056c0ad1e6243ea056c0ad015e06e459b899b202902be04d808b011e023405740ad8136022c047808d015a02be82f8ed0815b32bc34b9015166d02a63de89d90f49026e5ca808f01120234309855b01522fdc04d8c088153156c8168613226609e42ad8223011e02346318d3f080a121c6a3404589a6011428140a59002203c050c4d71d0d026e6e081128087010c7434097801a37e2049c1ad002e05fc509408383d2049421981a4810315dc642407f8b2a169a025c04b024501ee1aa909c80f30c44295404d8bf20d4476183851d7a37840dd80f50c1500ce0198a5900f2003403d85e10c021d5c395804d116501ee03c885f210a20da03cc8a909861e0444788af046a226a019c8ad166e1764260800d00f60a3c03c8a2d0232184424a85c30b9a174424e849f0962284c1eb88030a3600cc03f801f04320adc05d8ec715463de45b3407f96ae1a0a03dcb3708163bdc5b4851b07ae00cc5b24079915a2cdc260828f046e28b408c849d093e12c42ee83d7006600344018b65003e081c10c8a13017637cc551406b85c2409c1b38d31049201aa03bca19001a31ca037c00d0c0101a628381ff041e1584645404d809a31ca031c561058e08340e6405f83aa2d2202cc519041e087c788404987c2099201cc3590091008e00786ea8023008c6f940038b0601640018d8f1e761f0c1e2805e8007018c31d8a1300060cc42c181fb007200445378b5915d62cdc26881c71fe2081c1c68b8901d21a92008c5830c7607ec01c8af70486004459b8a131bfa2a8c031863b00060cc426881c71fe2401c103838d0bb644f436686d700d229c453a8587130d01a618184e501d224fa01ccaa300c618ec5098003066200e45248927163a139436c9023227a081c0e38b36807318ec5098003066208ac0319043028600e40af90b3020d018e31d8a1300060cc482185d7150201da008c919147e2b140d48adc80072bdc12185830002005c0318fcd193e17242e285c119da14b410380690022000c03b812b051a16a2008c38d1bb20d442ce86b10021000e0008f61000629bc4a88b8915d609443904069888a08c2031cb8714e501761ae84e480b704c4702405982222cda02bc56112e62ea405240558afe094c0fc40518b023cf420f404d840e045201ac47d0afe363c3e18445078a00d2023c47d0087134459b403580be34a2016d02303fd00762c380a50d0a36da008c1af0b45002602d8063001216fc265857f0b8214b479a80690a5e175c10e83f31135002e2bf85c11f55002602d857f00c6132c021801d0a5e14b40348f3507d6002c0048d372075002602b83290011002e031805b0afe0074296852f0022002c51581eb099601a41f583c5155a135c028802d048e0f0419c800d0a7a2de2016c5d70ba60c1c198400b80c6132c02d857f003a2d7400580470b962ab42eb85d300c6135c2bf852f0996016c2968f3500d208740fc82071ab62e7c16f84c1001a18143ab902305e62182008c57f003a14b403184cb00b601a47fb8f3516ba14bc26b8051008e010c2eb802d0016172c0fc879f02c2361c10e8d5b05460a641498011001a2e7a016c57f003a14b403184cb00b601a41f5852f155a135c02d8ff700a2010c2eb802d0f3e0b140b0804d0ba500b6016805b008e15fc2eb88ef03f2060c30882f0803b018c265805b0afe171c288801d156600d4190821c806b1434288857f0482016c03185c7003a014402a8043006a361c0b0805709962acc2eb85cf09ae0cc410e81b103722a0483d4057899615fc55985d71fc6087202ac063099615fc02d801d15661444021815700aa018c0ab813f0bae143402b8203002d015e03184cb09ae2cfa01ac063099615fc02d801d0a22143c55684d70086015c3f980351736005c45240578b9e15fc5598511155a0a9c085814b00ab34dc10e401d80c6135c00e80570afe14d402c805500ba132c44d405d80b6010c2bf85d700dd015e00e850f00c6132c26b805b008615fc2eb8e4700ae0174037c8ef03f2188c0c7405d80c6135c02e801f116901a6848852e80c7011c02184fc80a3016c02380430afe175c031852f1e72171c2e785c100a2272c3c3406380b615fc22b85a880b7011c02187c480a70b9c1084047808e427c2bf805b00d213a4029405b808e3f642bf85d701860704275800b1b962e9c30f405385f216a2023c57f008e014c738806280a7011c2bf909f00a6077c12b806902d2168a029c04700a615fc2eb8ae7129626dc50d8b7d026a2aac47788b4808f27c402383a500a61d1c0dd8169049a3cec02d806f08c226f4452406f808e1d1c0dd81691fb2427c1d282f50016093402d857f0b5206fc79d80430afe175c1d4832302c1016e021904e808f427c0234053a13e014c7ec857f00b6011c03480c3037607040df800b0afe175c66e801f1fe6003426e80431b9616a4281850d1b1e0ea42608d1300ba0f4410e81f707460bfc3198a3680d3))) (q (q (ReplayFast.packedGroup 6 0x9c74580031fae0cbc00585c8804f40840018b9d002600d42bf82048007338c0049021000500060d3800080332cdc48a800915a6006410789ea8033006456c802d147601743ab872b00122b4c0138ad50aba2eb2016c01915b20024569802715aa02f44f5401980d616043e88019008a2afa00cc00915a62454013806b19362b5451d822f13d6083c2f6856104f6141c3e68019014a00b456d80750d521b6439a825d201e398c15a83710b1e0162035c00915a626244f5806b15b2009c56a891512e61cc43508ebb193628ea035cad31312009c56a86f11229009e0358ad9166e002456989eb15ae005c006805d0eae1cac0138c7280d72d3c59b4027841e245200cc5070ace17b401686d90e6a403c68f8e628027002459b8001973a00042bf8cf10026419c1f0831f099e1132009c01300f215fc000806b0c22425c67884e70a220062009c1190025006667680190a59004e013857f00fe004c0c7407f8e8603843d88534802715fc013801300f20dbc0db80f302c242dc67c40798106004c2bf8cf11e7a117400480a7117a003472c40278afe00240008f3d100601e2009c57f00d6009c8048012804f115c85b8534802715fc009852d004e14d2009c0871d1a020c308800100fe007c67685cf0bae128c412806b00120cc40d88385002501fe251807e810f01ac04180010012058c1988feb20ee0c3468e40838002214a03fc5d7010d000603585f9002e17042bf852f0bee17c42fc83310fee0aac000406b801215fc09988ac80cf0d64084405d801e02b202dc87f112e2254435806b0d4a12e41104023804641d202cc02305a1015e4b489ff00ae27ea028c3d913e500be28c8621009a1064028821f00b2063401740598be218442ea862d193a01746f3830b1fe23dbc11f402f80b2251c028805911a640bc03f8621212e41dc7f5804d00ce016c16184190be2184428c85d50a0e024c5d688fd0e621a7c3508189050a44f4131890d01fe00bc0418195093e0a0202cc62100a20134033805b0112327c2f89007011a0162044c621009a106407f405b80fe0b0c81780510c42013420c87ad142e157c5d687310d363fac83b88e71f6627540c4832d01fe016a03fd02f00a218840268519012e157c03f89ed12da087c0c6809b11cd01fe310804d012e157c03f902f00a2063404487310d4202a448b898b1d76408451e40a980a20634310804d012e157c03f8519043e3bf420c80ff1e220ff449e82c71351025e03f8a17012e40bc028851915c626cc109821f128e026e1638efc812f1884026807f00cd024e1098c8b0cc90236789815f084e3832044cc7316ee26d44b9894880cf15b42af894680a3077c028405d8be233642ca82a880a3188402680510126250c64f832d1426083c033805d070e0d443988caf0d423bac1a34067841e0174644808c80bb0f645f88ff516ed0136024804d00ba1a1c0338fe10b0220445be8b73136e02245b58b3f099e42bc5ed809709d201e42d385950696038c38240979436170c2fc84a9095629a41eb810d05c20bda044c08916d5024e3208cd88113030c408865080cf0124026805d0d0e3f844088b3f03de2daa02ec05d0e722c5a02ec00900ba002480b8b6a80bb17c45b5404d809a017430882c9009a019c456405d80ce22b400680c103b206b44a28a651b66285417087570eaa408c36b8ee11362096c0a387b716de0174552406780121a1c85881ad00a70024457404d809a019c0298089011f2854045c00914250226029808901362a92044c053011200244038b3904aa22ba044c0530112081c00f8b64811344f43508761015d014e006805313c237e42d5897f040e04540d38a9880a7022c00680531bf216ac10381150112069c59b408b801a014c6fc851b0c021d5c811913d040e045400b80890bf209643a28dd70679014e501815310c10136026805300cf1a1c0048b1480a7014c00b838500cd014e00b83851a421a342cc8053167222bc0458b6480a73484029896d012605b45014053801e05ea026c08f009a005c1a885f9070a3af412d8c492162014a047c687001201360268016811b1994069408b839e42ba044c9b50a12267c28d817880932db40248b8101122c645a080710e9e053c3774049943a01240458b748093012404b89b8809300345a0808d16ea022458c881700922db2046c6370b5502264a68089170215bc0468b751b162872046c089083207e445b4089811213445a0408988fa02340448a6a811b25340468b7516f628740168735011d02961178567005a083c12f408f8bde2d52046cb7b129a10642bf9021048a29ac5aa82310351022e0048b6c8113326c5b6408783fa3fa2037c5611bc5008e40580230116003403789ce8047008c4148009103d008e045800d004601be3a091530159008e0378809100a022c0118395002e17ec006808f011202342eb8f3b010e184c17382151e8602cc73b408781160034047808d211a0ac47a1406f811e0234285857c80cf17e400481168047022c043806f001a019c0118db30f75019e04581ad00cd008e04580870046003c0378067015220aa037c08701161e440528087102a022c2ee806f011502a63e9803319aa2022052ce8d16a62022043c067010e022c0d68804810f021c2eb857f19b9021e043809b80122a8a043c0090eae1b7c4ec8a1280cf) (ReplayFast.packedGroup 6 0xa4007800b15c2367c50a4015801a09ec0128031001200461768b38801b0094008800d15320bb4551400d804a002c0068ad105da2b7a006c029004a00341ac800700ba1d8435187551f761d5c36f9023001e2cc44c780151aaa00b40d082b501ae16343d5802280230084006c029135e002400689b0800f2cf400d862100560044014805d003e001a015c025101a0152003c7572046002c4d88ae1154a2854825913d05c6001a00fc0250c420d4c850805516e100460088b7100372cf4014815300490046014805d0eae002400f820719c6284c811913d1551002e01481ad0015003602e87570e56003c28c818d18e6006c03b400b805600a40058049001a00cc008808a806700ac31d8025001200c605d8aa280570014014800b009200941ab8b6503c200ac00686eb0eae2a043db8aa506ba075c50a402b830200a60128b3f05da2daa012c8ad001222bc4308839004a22d445684d708fa22c44568c9b00d221ba012c16f0049001e3b086a30eae1b7c818898f000e3b7a012c053115900860028a80803726d410d8b7080270bec00b40058fc60084012801b0026175c2ea8005001a0642010c01b0062008409e802a804300a400d85b90b6a00cc7638bd900423f22019c031003609dc015c02b1b5d00c6014801b0026175c2ea803100c22f6407290b7010a368401084131b5e10747b58dd0806300a400d85d70b7216d42ea85531c3e00cc5ec800d000a087c0188baa80670394042802102b100a600285d90036175400980730bae0fa40b384db043e00cc04c802900620454020861b03b624cc0cb40258bae09ec10f802504f600ce00d80130066372460b859120f22f6437980368067006c00985d70baa00340188bef19fe16445a34025813209ec012803308da35c2012c27b0bb200941d68503166d009601d801b0bb233ac6ba8e1b004900ce00d85d50bb2175c30d83ad02ae065c1f48115006204bc679402b8026175c2ec8dc9083636f200dc0330122006c04a802b18ca31a2019c419006600e401f80e501ce114416d803d05f600142eb85d5043e00c401d8bab1962055c0a58034807f011c00282dc8073106430d861900720bec0078d7b008a057c0ae815702962f6466d8081040100e601c84d5076900e62ec85d7055a2d0a019c4190c36186401c8033001a35ec6e8815d089211140ab814b19b62f646d08201190a00fc2bb819d05f641541ca84de807300e4023c1e30bb22cda01cc03901c23fbc2eb85d5000a087c0188cff19f6118c5f7403980721f2c0624045806600346e8403b8bae175410f803a808335ec6b8843f177100f600287cb0baa0cc42eb85d9043e33ac01881e70082009c1c8803d06ce358a01cc48d014500de2198da0806b31642bb8c288027004c01b80a1007200d45648b03008e01140098037006a132402785c30bb617d42558a4d021a0d9c64386cd20463eec3768629073613743be404f8026275c01b4047806a004c01c87391659011601a89fb0073004c5a78037806e011c0094037963a00d602689f7006a2a3400980030d060b8c492806f041e1e1201ac0370c2600d400985d515021c6c1a9884a806f00dc01a801300720114309871b06a6216a022c0370072004c0018683124a25cc39486690026000c34189dd03ba286201cc01300061a0c49289730e621a848258045145e17d401c8d0b14f900e64b987310d423b8416f80390025011600980030d0625cc39886a11dc20b7c01a86131bee1c6c1a9886b10fe00e602f806306ba089409b4037924a004c01b80030d0500de01a801312e601a407e87290dae01b44f48df713b900d601c8013000602ac50c803513f6161c285804513d216044b48683124a089c035811d08d20a2a01ac01308fa17540018683006e130408d8034806f18740098615213a011401c89e9006e00e44b4403780722864492804f0d060834343803913ba00dc4ff404f8c3a004c30a8ee48073187430a80130072014428c868700ae267402c8a511be21b3488082e1013e011410b80130baa2cbc2848fc30f522c1c1eb8a97009e1be424a84a90982132408d889080b340840094057924a014411380450026015c57e84c908fa249428c86870026013c03889d7023217d402d4057932a2c7c5628891006e02ec5474045924a187430a80130072016402b80450026293c0348e151651016650c8057808a18540098059000601ec3438683044e249470a805705c60ae47e185610d6a29344cc904b0d9a44041dc405780ae274202cc0590c3a1854009892500ce01ac549909d00263a1c30e86151dca13043418287006901ae30e86150026158401c40679c2a004a02cc01300061a0c30a807b044e087c1978f0480a3187400986152139011669a801280733b9434140358026222c264889080272c5c009800d00721a0c156805d0eae1cac01a80771432081c662805105da045201acb17007200d434140398012004e01c86830026019c448401380721a0c58b801300ba1d5c81189f9112202ec00f8ba3151d004e01c8683162e004c0fc889080731a3c58b402d966207140164035a10a2492016c3610379009e59b889b002601743ab802d04b2009c6eb80090c220d6401c83f300fa00140e780c5059a0274367402d801e00245018b390e16267a013c5f1167e17e4009c017001718ec009818a8007)) (q (ReplayFast.packedGroup 3 0x1c8481386a501ae068424182b500ca008a002c001000e00bc024800b06ce0bec1ca8025000a0d642c08b95150207441c69017009609a2005c0012042009453182ed14a5002617083670da1001e0008003004a00445b24001804a00a40038049004e000400482ed16c90026003804d005200242b185df0c021d5c39587a08013009400380490052009c0a98009004a001c0248029004e069c000800b142a2b8453289b116de017431687570ec20d741c290230dbe1a8c1cc899115490026014800b0025001e0058029002e00a4012800d000e086c0a98a02800f1884012800700122cdc4018054800f0034003801504ce) (q (ReplayFast.packedGroup 2 0x401284d1202a27b423e849504422b8a004c00900860002004c0a10001001e8108000800b001c002808e800f001c000800513aa326c0054007800e00040178049001a00240028a18801b00340028a16801b00045a7800b800a284a004c5610039001e4738005800a002c0008007005e01240c680091abe) (ReplayFast.packedGroup 0 0x2000c004800515c2001400489170032001c0028009147a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31849 : (runProg 6 (evenMask 217) (s31849,get4 s31849 0) p31849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h84 h87 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have good : Claims4 f s31849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4623 u45 45) u48 48) u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5373 u42 42) u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6070,Z1787,Z1787⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6793,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4981 u14 14) u42 42),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1082,(R (R Z5513 u45 45) u109 109),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6222,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3428,(R Z7048 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),(R Z5096 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5666 u42 42),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6384 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3656,(R Z7524 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R Z650 u109 109),(R Z5228 u48 48),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1589,(R (R Z5837 u45 45) u109 109),Z1589,Z1589⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6572,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R (R Z4092 u14 14) u45 45) u109 109),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z4092 u14 14) u45 45) u109 109),(R (R (R Z4092 u14 14) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4660 u48 48) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5399 u48 48) u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z6106,Z1822,Z1822⟩,⟨Z3211,(R Z6834 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z294,(R (R Z5016 u14 14) u42 42),Z294,Z294⟩,⟨Z1118,(R (R Z5552 u48 48) u107 107),Z1118,Z1118⟩,⟨(R (R Z2131 u107 107) u109 109),Z6268,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3498,(R Z7197 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z493,(R (R Z5128 u42 42) u84 84),Z493,Z493⟩,⟨Z1390,(R Z5692 u48 48),Z1390,Z1390⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6432 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3754,(R Z7591 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5270 u42 42) u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1635,Z5964,Z1635,Z1635⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6622 u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z4226 u48 48),(R (R Z7810 u104 104) u116 116),(R Z4226 u48 48),(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5437,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1838,(R Z6150 u104 104),Z1838,Z1838⟩,⟨Z3324,(R Z6864 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5043 u14 14) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5589 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z6312 u28 28),Z2242,Z2242⟩,⟨Z3534,(R Z7283 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5159 u84 84) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5767 u42 42) u45 45) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2629,(R Z6476 u104 104),Z2629,Z2629⟩,⟨Z3805,(R (R Z7650 u28 28) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z751 71),(R Z5297 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1677 1),Z5998,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4390 u45 45) u109 109)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4944 u14 14) u45 45) u90 90) u109 109),Z88,Z88⟩,⟨(R Z996 u28 28),(R Z5480 u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6186,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨Z3378,(R Z6966 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5075 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5626 u45 45) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6350,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3593,Z7437,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z593 76),(R Z5186 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1557,(R Z5802 u107 107),Z1557,Z1557⟩,⟨Z2670,Z6532,Z2670,Z2670⟩,⟨Z3864,(R (R Z7739 u28 28) u116 116),Z3864,Z3864⟩⟩,⟨⟨Z800,(R (R (R Z5332 u45 45) u90 90) u109 109),Z800,Z800⟩,⟨Z1752,Z6032,Z1752,Z1752⟩,⟨(R u57 Z3021 57),(R Z6738 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4474 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4631 u45 45) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R (R (R Z5378 u42 42) u90 90) u117 117),Z873,Z873⟩,⟨Z1791,Z6080,Z1791,Z1791⟩,⟨(R (R Z3118 u116 116) u128 128),Z6799,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4987 u14 14) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5522 u42 42),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6232,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3445,(R Z7153 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z431 65),(R Z5103 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R (R Z5673 u48 48) u107 107),Z1369,Z1369⟩,⟨(R u57 Z2512 57),(R Z6394 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,(R Z7541 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z683,(R Z5237 u42 42),Z683,Z683⟩,⟨Z1598,(R Z5846 u48 48),Z1598,Z1598⟩,⟨Z2837,Z6586,Z2837,Z2837⟩,⟨(R Z4139 u84 84),(R Z7777 u104 104),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4679 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R Z5407 u90 90),Z921,Z921⟩,⟨Z1826,Z6114,Z1826,Z1826⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6841 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5021 u14 14) u45 45) u107 107) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,(R (R (R Z5562 u45 45) u109 109) u117 117),Z1126,Z1126⟩,⟨(R Z2183 u110 110),Z6280,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3509,(R Z7233 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z515 u12 12),(R Z5132 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5698 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2596,Z6440,Z2596,Z2596⟩,⟨Z3775,(R (R Z7595 u28 28) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5277 u45 45) u107 107) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,Z5972,Z1643,Z1643⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6638,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7828 u116 116),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4923 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5447 u48 48),Z971,Z971⟩,⟨Z1853,Z6160,Z1853,Z1853⟩,⟨Z3333,(R Z6869 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),(R Z5058 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,Z5593,Z1196,Z1196⟩,⟨Z2280,Z6322,Z2280,Z2280⟩,⟨Z3548,(R Z7292 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R (R Z5168 u45 45) u84 84) u109 109) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1497,(R (R Z5772 u42 42) u48 48),Z1497,Z1497⟩,⟨Z2637,(R Z6486 u116 116),Z2637,Z2637⟩,⟨Z3825,(R (R Z7695 u28 28) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),Z5302,(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R u65 Z1694 65),Z6006,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2959 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4397⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4951 u14 14) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R (R Z5486 u45 45) u109 109),Z1038,Z1038⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z6196 u28 28),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3386,(R Z6995 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R (R Z5081 u48 48) u84 84) u90 90),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5631 u45 45) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2435,Z6360,Z2435,Z2435⟩,⟨Z3613,(R Z7469 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z597 76),(R Z5196 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1564,(R (R (R (R Z5819 u45 45) u48 48) u109 109) u117 117),Z1564,Z1564⟩,⟨Z2680,(R Z6542 u28 28),Z2680,Z2680⟩,⟨Z3880,(R (R Z7743 u28 28) u104 104),Z3880,Z3880⟩⟩,⟨⟨Z804,(R Z5340 u90 90),Z804,Z804⟩,⟨(R Z1759 u102 102),Z6040,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z3031 57),Z6744,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4644 u45 45) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,(R (R Z5384 u90 90) u107 107),Z881,Z881⟩,⟨Z1814,Z6088,Z1814,Z1814⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4995 u14 14) u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5526,Z1105,Z1105⟩,⟨(R Z2024 u104 104),Z6242,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3469,(R Z7163 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z467 76),(R Z5114 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1376,(R Z5678 u107 107),Z1376,Z1376⟩,⟨(R u121 Z2542 121),Z6404,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,(R Z7550 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R Z701 u110 110),Z5245,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1604 u87 87),(R Z5859 u117 117),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2848 u56 56),Z6600,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R (R Z4159 u45 45) u84 84) u109 109),(R Z7782 u104 104),(R (R (R Z4159 u45 45) u84 84) u109 109),(R (R (R Z4159 u45 45) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4906 u14 14) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,(R (R Z5423 u45 45) u109 109),Z928,Z928⟩,⟨Z1830,Z6122,Z1830,Z1830⟩,⟨(R Z3260 u128 128),Z6849,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5031 u14 14) u45 45) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5567 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u110 110),Z6294,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3519,(R Z7254 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5148 u42 42) u84 84) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5754 u42 42) u48 48) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2610 u116 116),Z6452,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3783,(R Z7613 u104 104),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5286 u45 45) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u128 128),Z5980,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2947 57),(R Z6648 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4319,(R Z7849 u116 116),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4931 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,Z5453,Z977,Z977⟩,⟨(R (R Z1869 u104 104) u116 116),Z6170,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3353,Z6878,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5063 u42 42) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5609 u42 42) u45 45) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2284 76),(R Z6332 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3566,Z7337,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5173 u48 48) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1535 126),(R (R (R Z5790 u45 45) u107 107) u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2660 u116 116),(R Z6496 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3840,(R Z7723 u104 104),Z3840,Z3840⟩⟩,⟨⟨(R u76 Z790 76),(R Z5315 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),Z6014,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2963 121),(R Z6694 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4432 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4960 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5490 u48 48) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6206,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3413,(R Z7004 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5086 u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1282 u90 90),Z5638,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6368,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3619,(R (R Z7481 u104 104) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5202 u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1572,(R (R (R Z5824 u45 45) u109 109) u117 117),Z1572,Z1572⟩,⟨(R Z2689 u56 56),(R (R Z6550 u28 28) u104 104),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3884,(R Z7751 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5348 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u102 102),Z6048,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z3045 121),Z6757,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4650 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R (R (R (R Z5393 u45 45) u90 90) u109 109) u117 117),Z897,Z897⟩,⟨Z1818,(R Z6096 u116 116),Z1818,Z1818⟩,⟨(R u126 Z3204 126),Z6818,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z247,(R (R (R Z5012 u14 14) u42 42) u107 107),Z247,Z247⟩,⟨Z1113,(R (R (R Z5543 u42 42) u45 45) u109 109),Z1113,Z1113⟩,⟨(R u57 Z2099 57),(R Z6254 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3475,Z7179,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5120 u48 48) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1384,(R (R Z5686 u45 45) u109 109),Z1384,Z1384⟩,⟨Z2560,Z6416,Z2560,Z2560⟩,⟨Z3727,(R Z7586 u116 116),Z3727,Z3727⟩⟩,⟨⟨Z705,Z5253,Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5956,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2859 120),Z6608,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z4197,(R Z7798 u104 104),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4913 u14 14) u45 45) u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z5431,Z941,Z941⟩,⟨Z1834,Z6136,Z1834,Z1834⟩,⟨Z3319,Z6856,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5036 u14 14) u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5573 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,Z6302,Z2202,Z2202⟩,⟨Z3525,(R Z7273 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5152 u42 42) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1464,(R (R (R Z5762 u42 42) u45 45) u109 109),Z1464,Z1464⟩,⟨Z2619,Z6462,Z2619,Z2619⟩,⟨Z3789,(R Z7623 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5291 u45 45) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5990 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2951 121),Z6660,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4342 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4939 u14 14) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R (R Z5469 u42 42) u117 117),Z986,Z986⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6178,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z3372,Z6939,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5069 u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1224 120),(R Z5615 u42 42),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2288 76),Z6340,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3574,(R Z7388 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5179 u84 84) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1546 126),(R (R Z5797 u48 48) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2664 u116 116),(R Z6516 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3860,(R Z7733 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5323 u90 90) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u38 Z1724 38),(R Z6022 u116 116),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6708,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4447⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4973 u14 14),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5498,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1990 7),(R Z6214 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3422,(R Z7027 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),(R Z5090 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5649 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2487,Z6376,Z2487,Z2487⟩,⟨Z3645,(R Z7499 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z628,(R (R Z5214 u45 45) u109 109),Z628,Z628⟩,⟨Z1580,(R (R Z5830 u45 45) u109 109),Z1580,Z1580⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6560 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4051 u14 14) u84 84),(R Z7755 u28 28),(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5356 u48 48) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,Z6060,Z1768,Z1768⟩,⟨(R u121 Z3057 121),(R Z6762 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4594 u48 48) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4624 u45 45) u48 48) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R (R (R Z5374 u42 42) u45 45) u90 90) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6074,Z1788,Z1788⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6795,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4982 u14 14) u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1088,(R Z5514 u48 48),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6224,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z427 65),(R Z5097 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5667 u42 42),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6386,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3658,(R (R Z7526 u28 28) u104 104),Z3658,Z3658⟩⟩,⟨⟨(R Z651 u109 109),Z5229,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1591,(R Z5838 u48 48),Z1591,Z1591⟩,⟨(R u126 Z2816 126),Z6576,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4094 u14 14) u48 48),(R Z7763 u28 28),(R (R Z4094 u14 14) u48 48),(R (R Z4094 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4666 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5401 u48 48) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,Z6108,Z1823,Z1823⟩,⟨Z3231,(R Z6837 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5017 u14 14) u42 42) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1119,(R (R (R Z5559 u45 45) u48 48) u109 109),Z1119,Z1119⟩,⟨Z2164,Z6272,Z2164,Z2164⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z509,(R (R Z5129 u84 84) u107 107),Z509,Z509⟩,⟨Z1391,Z5693,Z1391,Z1391⟩,⟨(R (R Z2582 u54 54) u58 58),Z6434,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3756,(R (R Z7592 u28 28) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z716 7),(R Z5271 u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z5966,Z1637,Z1637⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6632,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4227 u48 48),(R Z7813 u116 116),(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4919 u14 14) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z5439 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1842,(R Z6152 u104 104),Z1842,Z1842⟩,⟨Z3326,Z6865,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z331 71),(R Z5049 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5590 u45 45) u109 109),Z1182,Z1182⟩,⟨Z2250,Z6314,Z2250,Z2250⟩,⟨Z3545,(R (R Z7285 u104 104) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R (R Z5165 u45 45) u48 48) u84 84) u109 109),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1487,(R (R Z5768 u42 42) u48 48),Z1487,Z1487⟩,⟨Z2632,Z6478,Z2632,Z2632⟩,⟨Z3806,(R Z7676 u116 116),Z3806,Z3806⟩⟩,⟨⟨Z754,Z5298,Z754,Z754⟩,⟨(R u1 Z1678 1),Z6000,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2956 121),(R Z6674 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4392 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R (R Z5481 u45 45) u48 48) u109 109),Z1023,Z1023⟩,⟨(R u38 Z1928 38),Z6188,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3382,(R Z6990 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5076 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R Z5627 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6352,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3594,(R Z7439 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z594 76),(R Z5193 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1558,(R Z5810 u107 107),Z1558,Z1558⟩,⟨Z2674,(R Z6534 u28 28),Z2674,Z2674⟩,⟨Z3866,(R Z7740 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5333 u48 48) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1753,Z6034,Z1753,Z1753⟩,⟨(R u57 Z3022 57),Z6740,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4635 u45 45) u109 109) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,(R (R Z5381 u42 42) u90 90),Z875,Z875⟩,⟨Z1794,(R Z6082 u104 104),Z1794,Z1794⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6801 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4992 u14 14) u42 42),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5523 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6236,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3446,Z7154,Z3446,Z3446⟩⟩,⟨⟨Z436,(R (R Z5105 u42 42) u84 84),Z436,Z436⟩,⟨Z1372,(R Z5674 u107 107),Z1372,Z1372⟩,⟨(R u57 Z2518 57),(R Z6396 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,(R Z7544 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z689,(R (R Z5239 u45 45) u109 109),Z689,Z689⟩,⟨(R Z1600 u87 87),(R (R Z5848 u48 48) u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2838,Z6588,Z2838,Z2838⟩,⟨(R Z4142 u84 84),Z7778,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R (R Z5413 u90 90) u117 117),Z922,Z922⟩,⟨Z1827,Z6116,Z1827,Z1827⟩,⟨Z3257,(R (R Z6843 u28 28) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5022 u14 14) u48 48) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R (R Z5564 u45 45) u109 109),Z1127,Z1127⟩,⟨(R Z2185 u110 110),Z6284,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3512,(R Z7243 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R Z518 u12 12),(R Z5133 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1427,Z5700,Z1427,Z1427⟩,⟨Z2605,(R Z6442 u116 116),Z2605,Z2605⟩,⟨Z3776,(R Z7596 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5278 u48 48) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1646,Z5974,Z1646,Z1646⟩,⟨(R u57 Z2939 57),Z6642,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4281 u45 45) u90 90) u109 109),(R Z7830 u116 116),(R (R (R Z4281 u45 45) u90 90) u109 109),(R (R (R Z4281 u45 45) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4925 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,Z5448,Z973,Z973⟩,⟨Z1859,(R Z6162 u116 116),Z1859,Z1859⟩,⟨Z3341,(R Z6874 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z336 7),(R Z5059 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,(R Z5594 u117 117),Z1199,Z1199⟩,⟨(R u76 Z2281 76),Z6324,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3550,Z7298,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5170 u45 45) u84 84) u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1498,(R Z5777 u42 42),Z1498,Z1498⟩,⟨Z2652,(R Z6488 u116 116),Z2652,Z2652⟩,⟨Z3830,(R Z7713 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R u76 Z785 76),Z5305,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),Z6008,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2960 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4422⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4954 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z5487 u45 45) u109 109),Z1044,Z1044⟩,⟨(R u38 Z1937 38),Z6198,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3388,(R (R Z6996 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5082 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5633 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2437,(R Z6362 u28 28),Z2437,Z2437⟩,⟨Z3614,(R Z7472 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5198 u42 42) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1566,(R (R (R Z5821 u45 45) u48 48) u109 109),Z1566,Z1566⟩,⟨Z2681,(R Z6544 u28 28),Z2681,Z2681⟩,⟨Z3881,(R (R Z7746 u28 28) u116 116),Z3881,Z3881⟩⟩,⟨⟨Z808,(R (R Z5342 u42 42) u90 90),Z808,Z808⟩,⟨(R Z1760 u102 102),Z6042,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z3032 57),(R Z6746 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4646 u45 45) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R (R (R Z5390 u45 45) u48 48) u90 90) u109 109),Z882,Z882⟩,⟨(R Z1815 u107 107),Z6090,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6811,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4996 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z5527,Z1107,Z1107⟩,⟨(R (R Z2055 u48 48) u56 56),Z6244,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3470,(R (R Z7165 u104 104) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z470 76),(R Z5115 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1378,(R Z5679 u107 107),Z1378,Z1378⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3703,(R (R Z7559 u104 104) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R Z702 u110 110),(R Z5249 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1605 u87 87),Z5868,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R Z2850 u56 56),Z6602,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4162 u48 48) u84 84),(R Z7787 u104 104),(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4909 u14 14) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z5424 u48 48),Z935,Z935⟩,⟨Z1831,Z6128,Z1831,Z1831⟩,⟨(R Z3261 u128 128),(R Z6851 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z5032 u14 14) u45 45) u109 109) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5568 u48 48) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6296,Z2194,Z2194⟩,⟨Z3521,(R (R Z7255 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R (R Z5149 u42 42) u45 45) u84 84) u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1447,(R (R Z5755 u42 42) u107 107),Z1447,Z1447⟩,⟨Z2611,(R Z6454 u28 28),Z2611,Z2611⟩,⟨Z3784,Z7614,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5287 u45 45) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u128 128),Z5982,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6652,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4935 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R (R (R Z5465 u42 42) u45 45) u109 109),Z980,Z980⟩,⟨(R (R Z1870 u104 104) u116 116),Z6172,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3355,(R Z6879 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5065 u45 45) u84 84) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R Z5611 u42 42),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2285,Z6334,Z2285,Z2285⟩,⟨Z3568,(R (R Z7357 u28 28) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5176 u48 48) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z5791 u45 45) u107 107) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2661 u116 116),Z6500,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3854,(R Z7724 u104 104),Z3854,Z3854⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5318 u90 90) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),Z6016,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2964 121),Z6700,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4965 u14 14),Z141,Z141⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5492 u48 48),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1984 7),Z6208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3415,(R Z7017 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5087 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5639 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2451 u109 109),Z6370,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3620,Z7490,Z3620,Z3620⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5204 u90 90) u117 117),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1574,(R (R Z5826 u45 45) u109 109),Z1574,Z1574⟩,⟨(R Z2691 u56 56),(R (R Z6552 u28 28) u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3886,(R (R Z7752 u28 28) u116 116),Z3886,Z3886⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5353 u42 42) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u102 102),Z6050,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z3046 121),(R Z6759 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4560 u42 42) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4654 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R (R Z5395 u45 45) u90 90) u109 109),Z909,Z909⟩,⟨Z1819,Z6098,Z1819,Z1819⟩,⟨(R u126 Z3206 126),Z6822,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R (R Z5013 u14 14) u42 42) u45 45) u109 109),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1114,(R (R Z5544 u42 42) u48 48),Z1114,Z1114⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z6256 u28 28),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3489,(R Z7183 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z481 76),(R Z5121 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1386,(R Z5687 u48 48),Z1386,Z1386⟩,⟨Z2564,Z6420,Z2564,Z2564⟩,⟨Z3729,(R Z7588 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z707 7),Z5256,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5958,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2868,(R Z6610 u104 104),Z2868,Z2868⟩,⟨Z4200,Z7799,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5433 u42 42),Z943,Z943⟩,⟨Z1835,Z6142,Z1835,Z1835⟩,⟨Z3321,(R Z6858 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5037 u14 14) u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5576,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6304,Z2207,Z2207⟩,⟨Z3528,Z7275,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5156 u42 42) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5763 u42 42) u45 45) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2620,Z6466,Z2620,Z2620⟩,⟨Z3799,(R (R Z7625 u104 104) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u71 Z746 71),(R Z5292 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R Z5992 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2952 121),Z6664,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4940 u14 14) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R Z5472 u42 42),Z989,Z989⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6180,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z3373,(R Z6941 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z344 7),(R Z5071 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1228 120),(R Z5616 u42 42),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2289 u107 107),(R Z6342 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3575,Z7404,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z590 76),(R Z5181 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z5798 u48 48) u107 107) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2665,Z6520,Z2665,Z2665⟩,⟨Z3861,(R Z7734 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u76 Z797 76),(R Z5326 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1740,(R Z6024 u116 116),Z1740,Z1740⟩,⟨Z3018,(R Z6712 u116 116),Z3018,Z3018⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z4975 u14 14) u117 117),Z164,Z164⟩,⟨Z1076,(R Z5505 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6216 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3424,(R Z7028 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5092 u42 42) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R (R Z5663 u42 42) u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6378,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3647,(R Z7512 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z637,Z5216,Z637,Z637⟩,⟨Z1583,(R (R Z5831 u45 45) u109 109),Z1583,Z1583⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6562 u28 28) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4071 u14 14),(R (R Z7757 u28 28) u116 116),(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5358 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z6062 u28 28),Z1770,Z1770⟩,⟨(R u121 Z3059 121),Z6772,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4595 u48 48) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4627 u45 45) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R (R Z5375 u42 42) u48 48) u90 90),Z859,Z859⟩,⟨Z1789,Z6076,Z1789,Z1789⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6796 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4984 u14 14) u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5515,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z6226 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3441,Z7145,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z428 65),(R Z5101 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5670 u42 42),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,Z6390,Z2507,Z2507⟩,⟨Z3663,(R (R Z7529 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z679,(R Z5231 u117 117),Z679,Z679⟩,⟨Z1592,(R Z5842 u48 48),Z1592,Z1592⟩,⟨Z2825,Z6580,Z2825,Z2825⟩,⟨(R Z4130 u84 84),(R (R Z7764 u28 28) u116 116),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4670 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z5402 u48 48) u90 90),Z917,Z917⟩,⟨Z1824,Z6110,Z1824,Z1824⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6839 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5019 u14 14) u42 42),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1121,(R (R Z5560 u45 45) u109 109),Z1121,Z1121⟩,⟨Z2171,(R Z6276 u104 104),Z2171,Z2171⟩,⟨Z3503,Z7218,Z3503,Z3503⟩⟩,⟨⟨Z512,(R (R (R Z5130 u45 45) u84 84) u109 109),Z512,Z512⟩,⟨Z1392,Z5696,Z1392,Z1392⟩,⟨(R (R Z2585 u54 54) u58 58),Z6436,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3757,(R Z7593 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5273 u42 42) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z5968,Z1638,Z1638⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6634 u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R Z4263 u90 90),(R Z7823 u104 104),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4920 u14 14) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5444 u42 42),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1846,Z6154,Z1846,Z1846⟩,⟨Z3328,Z6866,Z3328,Z3328⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5053 u14 14) u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1187,(R Z5591 u48 48),Z1187,Z1187⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6316,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3546,Z7287,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5166 u45 45) u84 84) u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1495,(R (R Z5769 u42 42) u48 48),Z1495,Z1495⟩,⟨Z2634,Z6480,Z2634,Z2634⟩,⟨Z3823,(R Z7678 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z758,(R Z5299 u117 117),Z758,Z758⟩,⟨(R u65 Z1689 65),Z6002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2957 121),(R Z6678 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4393 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4946 u14 14) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,(R (R Z5482 u45 45) u109 109),Z1027,Z1027⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6192,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z3384,(R Z6992 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5078 u42 42) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5628 u45 45) u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2426 u48 48),Z6354,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3609,(R Z7446 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z595 76),(R Z5194 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1559,(R (R (R Z5817 u45 45) u48 48) u109 109),Z1559,Z1559⟩,⟨Z2675,(R Z6536 u28 28),Z2675,Z2675⟩,⟨Z3868,(R Z7741 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u76 Z802 76),(R Z5334 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1754,Z6036,Z1754,Z1754⟩,⟨(R u57 Z3029 57),Z6741,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4636 u45 45) u109 109) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,(R (R (R (R Z5382 u45 45) u90 90) u107 107) u109 109),Z877,Z877⟩,⟨Z1797,(R Z6084 u104 104),Z1797,Z1797⟩,⟨(R Z3120 u128 128),(R Z6804 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4993 u14 14) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z5524 u45 45) u109 109),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6238,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3447,(R Z7156 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z440,(R (R (R Z5107 u45 45) u84 84) u109 109),Z440,Z440⟩,⟨Z1373,(R Z5675 u107 107),Z1373,Z1373⟩,⟨(R u121 Z2535 121),Z6398,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,(R Z7547 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z692,Z5241,Z692,Z692⟩,⟨(R Z1601 u87 87),Z5855,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2839,Z6592,Z2839,Z2839⟩,⟨(R (R Z4150 u42 42) u84 84),Z7779,(R (R Z4150 u42 42) u84 84),(R (R Z4150 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4904 u14 14) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R (R Z5414 u90 90) u117 117),Z924,Z924⟩,⟨Z1828,Z6118,Z1828,Z1828⟩,⟨(R Z3258 u128 128),(R Z6844 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,(R (R Z5565 u45 45) u109 109),Z1128,Z1128⟩,⟨Z2186,(R Z6288 u116 116),Z2186,Z2186⟩,⟨Z3515,(R Z7246 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z519,(R Z5136 u84 84),Z519,Z519⟩,⟨(R u76 Z1430 76),Z5701,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2607 u116 116),(R Z6444 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3778,Z7598,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z725 7),(R Z5279 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z5976,Z1649,Z1649⟩,⟨(R u57 Z2941 57),Z6644,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z4284 u45 45) u90 90) u109 109),(R Z7832 u116 116),(R (R (R Z4284 u45 45) u90 90) u109 109),(R (R (R Z4284 u45 45) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4927 u14 14) u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,Z5449,Z974,Z974⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6164 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3351,(R Z6875 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z337 7),(R Z5060 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,Z5597,Z1203,Z1203⟩,⟨Z2282,Z6328,Z2282,Z2282⟩,⟨Z3563,(R Z7302 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5171 u45 45) u84 84) u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1499,(R Z5778 u42 42),Z1499,Z1499⟩,⟨Z2655,Z6490,Z2655,Z2655⟩,⟨Z3833,(R Z7716 u116 116),Z3833,Z3833⟩⟩,⟨⟨Z787,(R Z5308 u117 117),Z787,Z787⟩,⟨(R u65 Z1698 65),(R Z6010 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2961 121),(R Z6688 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4429 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4956 u14 14) u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5488 u48 48),Z1046,Z1046⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6200,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z3390,(R Z6997 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5083 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5636 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6364 u28 28),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3615,(R Z7474 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z599,(R (R (R Z5200 u45 45) u90 90) u109 109),Z599,Z599⟩,⟨Z1568,(R (R (R Z5822 u45 45) u48 48) u109 109),Z1568,Z1568⟩,⟨Z2682,(R Z6546 u28 28),Z2682,Z2682⟩,⟨Z3882,(R (R Z7749 u28 28) u104 104),Z3882,Z3882⟩⟩,⟨⟨Z811,(R (R (R Z5344 u45 45) u90 90) u109 109),Z811,Z811⟩,⟨(R Z1761 u102 102),Z6044,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3033 57),Z6749,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4647 u45 45) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R (R (R Z5391 u45 45) u90 90) u109 109),Z885,Z885⟩,⟨(R Z1816 u107 107),Z6092,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z3197 126),(R Z6813 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4997 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5528 u117 117),Z1108,Z1108⟩,⟨Z2083,Z6248,Z2083,Z2083⟩,⟨Z3471,(R Z7168 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z473,(R (R Z5117 u42 42) u84 84),Z473,Z473⟩,⟨Z1379,(R (R (R Z5680 u45 45) u48 48) u109 109),Z1379,Z1379⟩,⟨(R u121 Z2548 121),(R Z6410 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,(R Z7568 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z703 u110 110),(R Z5251 u48 48),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,(R Z5871 u117 117),Z1606,Z1606⟩,⟨(R u120 Z2856 120),Z6604,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4167 u84 84),(R (R Z7789 u104 104) u116 116),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,Z5425,Z938,Z938⟩,⟨Z1832,(R Z6130 u28 28),Z1832,Z1832⟩,⟨Z3317,Z6853,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5034 u14 14) u45 45) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5570 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z6298,Z2196,Z2196⟩,⟨Z3522,(R Z7260 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z531,(R (R (R Z5150 u42 42) u48 48) u84 84),Z531,Z531⟩,⟨Z1458,(R (R Z5759 u42 42) u107 107),Z1458,Z1458⟩,⟨(R Z2612 u116 116),(R Z6456 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3786,Z7615,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5288 u45 45) u109 109) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u128 128),Z5984,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2949 121),(R Z6654 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4936 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5467 u42 42),Z982,Z982⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨Z3357,(R Z6881 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5066 u48 48) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R Z5612 u42 42),Z1222,Z1222⟩,⟨(R u76 Z2286 76),Z6336,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3570,(R (R Z7360 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5177 u48 48) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5795 u45 45) u107 107) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2662 u116 116),Z6508,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3858,(R (R Z7725 u104 104) u116 116),Z3858,Z3858⟩⟩,⟨⟨Z794,(R (R (R Z5319 u45 45) u90 90) u109 109),Z794,Z794⟩,⟨(R u65 Z1704 65),Z6018,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6702 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4442 u48 48)⟩⟩,⟨⟨⟨Z160,(R Z4967 u14 14),Z160,Z160⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5493 u48 48),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1986 7),Z6210,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3417,(R Z7022 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z402 1),(R Z5088 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5642,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2452 u107 107),Z6372,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z625 u45 45),(R Z5206 u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1577,(R (R Z5827 u45 45) u109 109),Z1577,Z1577⟩,⟨Z2735,(R Z6554 u28 28),Z2735,Z2735⟩,⟨Z3918,(R Z7753 u28 28),Z3918,Z3918⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5354 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨(R u121 Z3048 121),Z6760,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4562 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4658 u48 48) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5396 u45 45) u90 90) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,Z6102,Z1820,Z1820⟩,⟨(R u126 Z3208 126),(R Z6829 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z287,(R (R (R Z5014 u14 14) u42 42) u48 48),Z287,Z287⟩,⟨Z1115,(R Z5550 u42 42),Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z6260,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3493,Z7193,Z3493,Z3493⟩⟩,⟨⟨Z484,(R Z5122 u84 84),Z484,Z484⟩,⟨Z1388,(R Z5688 u48 48),Z1388,Z1388⟩,⟨Z2570,Z6424,Z2570,Z2570⟩,⟨Z3752,(R Z7589 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z710 7),Z5257,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5960,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6614,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z4206,(R Z7801 u116 116),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4915 u14 14) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R Z5435 u45 45) u109 109),Z958,Z958⟩,⟨Z1836,Z6144,Z1836,Z1836⟩,⟨Z3322,Z6859,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5040 u14 14) u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5582 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2208,Z6308,Z2208,Z2208⟩,⟨Z3530,(R Z7276 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R (R Z5157 u45 45) u84 84) u107 107) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5764 u42 42) u45 45) u109 109) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2623,Z6468,Z2623,Z2623⟩,⟨Z3801,Z7627,Z3801,Z3801⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5294 u48 48) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1668 1),Z5994,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2953 121),(R Z6666 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4942 u14 14) u42 42) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5473 u45 45) u107 107) u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6182,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3375,(R Z6954 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),(R Z5072 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5618 u48 48) u107 107),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2401,(R Z6344 u116 116),Z2401,Z2401⟩,⟨Z3589,(R Z7413 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z591 76),(R Z5182 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1553,(R (R Z5800 u48 48) u107 107),Z1553,Z1553⟩,⟨Z2668,Z6524,Z2668,Z2668⟩,⟨Z3862,(R Z7735 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z798,(R Z5328 u90 90),Z798,Z798⟩,⟨Z1741,Z6028,Z1741,Z1741⟩,⟨(R u57 Z3019 57),Z6724,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4978 u14 14),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1077,Z5509,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6218,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3425,(R (R Z7029 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5094 u45 45) u84 84) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R (R (R Z5664 u42 42) u45 45) u109 109),Z1355,Z1355⟩,⟨(R (R Z2503 u110 110) u128 128),Z6380,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3649,(R Z7520 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z647 u109 109),(R Z5225 u42 42),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1585,(R (R (R Z5833 u45 45) u109 109) u117 117),Z1585,Z1585⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6564 u28 28) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4074 u14 14),(R (R Z7759 u28 28) u104 104),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5359 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z6064 u28 28),Z1773,Z1773⟩,⟨Z3071,Z6786,Z3071,Z3071⟩,(R Z4602 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4628 u45 45) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5376 u42 42) u90 90),Z864,Z864⟩,⟨Z1790,Z6078,Z1790,Z1790⟩,⟨Z3107,Z6798,Z3107,Z3107⟩⟩,⟨⟨Z194,(R Z4985 u14 14),Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5517 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6228 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3443,(R Z7150 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z430 65),(R Z5102 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,(R Z5671 u42 42),Z1368,Z1368⟩,⟨(R u57 Z2509 57),Z6392,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3668,Z7539,Z3668,Z3668⟩⟩,⟨⟨Z680,Z5233,Z680,Z680⟩,⟨Z1595,(R Z5845 u48 48),Z1595,Z1595⟩,⟨Z2836,(R Z6584 u104 104),Z2836,Z2836⟩,⟨(R Z4133 u84 84),Z7770,(R Z4133 u84 84),(R Z4133 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4671 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,(R Z5406 u90 90),Z919,Z919⟩,⟨Z1825,Z6112,Z1825,Z1825⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6840 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z5020 u14 14) u42 42),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1124,(R (R Z5561 u45 45) u109 109),Z1124,Z1124⟩,⟨Z2177,Z6278,Z2177,Z2177⟩,⟨Z3505,Z7224,Z3505,Z3505⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5131 u48 48) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,Z5697,Z1393,Z1393⟩,⟨(R (R Z2586 u54 54) u58 58),Z6438,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3763,(R Z7594 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z720 7),(R Z5276 u42 42),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5970,Z1640,Z1640⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6636 u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z4266 u90 90),(R (R Z7825 u104 104) u116 116),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4921 u14 14) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u87 87),(R Z5445 u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1848,Z6158,Z1848,Z1848⟩,⟨Z3331,(R Z6867 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z334,(R (R Z5057 u84 84) u90 90),Z334,Z334⟩,⟨Z1193,Z5592,Z1193,Z1193⟩,⟨Z2279,Z6318,Z2279,Z2279⟩,⟨Z3547,(R Z7290 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5167 u45 45) u84 84) u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1496,(R (R (R Z5770 u42 42) u48 48) u117 117),Z1496,Z1496⟩,⟨Z2635,Z6484,Z2635,Z2635⟩,⟨Z3824,(R Z7688 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5301,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1692 65),Z6004,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2958 121),(R Z6680 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4394 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4948 u14 14) u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R (R Z5484 u45 45) u109 109) u117 117),Z1032,Z1032⟩,⟨(R u38 Z1931 38),(R Z6194 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3385,(R Z6993 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5080 u45 45) u84 84) u90 90) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R (R Z5630 u45 45) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2427 u45 45),Z6356,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3610,(R Z7456 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z596 76),(R Z5195 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1560,(R (R (R Z5818 u45 45) u48 48) u109 109),Z1560,Z1560⟩,⟨Z2676,(R Z6538 u28 28),Z2676,Z2676⟩,⟨Z3875,(R Z7742 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5336 u90 90) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1758,Z6038,Z1758,Z1758⟩,⟨(R u57 Z3030 57),(R Z6743 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4486 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4643 u45 45) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R (R (R Z5383 u48 48) u90 90) u107 107),Z879,Z879⟩,⟨(R Z1813 u107 107),Z6086,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6807,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4994 u14 14) u45 45) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,(R Z5525 u48 48),Z1104,Z1104⟩,⟨(R u71 Z2023 71),Z6240,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3449,(R Z7158 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R Z5109 u84 84),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1375,(R (R Z5676 u107 107) u117 117),Z1375,Z1375⟩,⟨(R u121 Z2541 121),Z6400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3692,Z7548,Z3692,Z3692⟩⟩,⟨⟨(R Z700 u110 110),(R Z5243 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1603 u87 87),Z5856,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2842,(R Z6596 u116 116),Z2842,Z2842⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7780 u116 116),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5419,Z926,Z926⟩,⟨Z1829,Z6120,Z1829,Z1829⟩,⟨(R Z3259 u128 128),(R (R Z6846 u28 28) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5030 u14 14) u45 45) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5566 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u110 110),Z6292,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3517,(R (R Z7252 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z520 76),(R Z5137 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1439 76),(R Z5704 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2608 u116 116),Z6448,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3780,Z7602,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5285 u45 45) u48 48) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u128 128),Z5978,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2946 57),(R Z6646 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4286 u48 48) u90 90),(R (R Z7844 u104 104) u116 116),(R (R Z4286 u48 48) u90 90),(R (R Z4286 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4929 u14 14) u45 45) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R Z5450 u117 117),Z976,Z976⟩,⟨(R (R Z1867 u104 104) u116 116),Z6168,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3352,(R (R Z6876 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z338 7),(R Z5061 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R (R Z5608 u42 42) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2283 76),(R Z6330 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3564,(R Z7322 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5172 u48 48) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5789 u45 45) u48 48) u107 107) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2658,Z6492,Z2658,Z2658⟩,⟨Z3835,(R Z7718 u104 104),Z3835,Z3835⟩⟩,⟨⟨Z788,(R Z5309 u117 117),Z788,Z788⟩,⟨(R u65 Z1700 65),(R Z6012 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2962 121),Z6690,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4431 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4958 u14 14) u45 45) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5489 u48 48),Z1047,Z1047⟩,⟨Z1977,Z6202,Z1977,Z1977⟩,⟨Z3412,(R (R Z6999 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),(R Z5637 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6366,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3616,(R Z7479 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5201 u48 48) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1571,(R (R Z5823 u45 45) u109 109),Z1571,Z1571⟩,⟨Z2686,(R Z6548 u28 28),Z2686,Z2686⟩,⟨Z3883,(R Z7750 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u1 Z814 1),(R Z5346 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨(R u57 Z3034 57),(R Z6754 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4648 u45 45) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R (R Z5392 u45 45) u90 90) u109 109),Z887,Z887⟩,⟨(R Z1817 u107 107),(R Z6094 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z3199 126),(R Z6816 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5001 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,Z5531,Z1112,Z1112⟩,⟨(R u57 Z2097 57),Z6252,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3472,Z7173,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5119 u45 45) u84 84) u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,(R (R Z5685 u45 45) u109 109),Z1381,Z1381⟩,⟨(R Z2556 u117 117),(R Z6412 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3725,(R Z7578 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R Z704 u110 110),Z5252,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1614,Z5954,Z1614,Z1614⟩,⟨(R u120 Z2857 120),Z6606,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4170 u84 84),Z7791,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4912 u14 14) u84 84) u107 107),Z35,Z35⟩,⟨Z940,Z5430,Z940,Z940⟩,⟨Z1833,Z6134,Z1833,Z1833⟩,⟨Z3318,(R Z6854 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5035 u14 14) u45 45) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5571 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6300,Z2198,Z2198⟩,⟨Z3524,Z7262,Z3524,Z3524⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5151 u42 42) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1461,(R (R (R (R Z5761 u42 42) u45 45) u48 48) u109 109),Z1461,Z1461⟩,⟨Z2613,Z6460,Z2613,Z2613⟩,⟨Z3787,(R Z7616 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5290 u45 45) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5988,Z1659,Z1659⟩,⟨(R u121 Z2950 121),(R Z6656 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4340 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4938 u14 14) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z5468 u42 42),Z983,Z983⟩,⟨(R Z1897 u45 45),Z6176,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3359,(R Z6912 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z342 7),(R Z5067 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),(R (R Z5613 u42 42) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2287 76),Z6338,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3572,(R Z7365 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z588 76),(R Z5178 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1542 126),(R (R Z5796 u48 48) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2663 u116 116),Z6512,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3859,(R Z7732 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u76 Z795 76),(R Z5321 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4443 u48 48)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4971 u14 14) u45 45) u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1074 u117 117),(R Z5495 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),Z6212,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3418,(R Z7025 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z404 1),(R Z5089 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5648 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6374,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3644,(R Z7496 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z626,(R Z5207 u90 90),Z626,Z626⟩,⟨Z1578,(R (R (R Z5828 u45 45) u109 109) u117 117),Z1578,Z1578⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6558 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3947 u48 48),(R (R Z7754 u28 28) u104 104),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5355 u45 45) u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,Z6056,Z1767,Z1767⟩,⟨(R u121 Z3055 121),Z6761,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4590 u45 45) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4659 u48 48) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5397 u48 48) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1821,Z6104,Z1821,Z1821⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6832,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z290,(R (R Z5015 u14 14) u42 42),Z290,Z290⟩,⟨Z1116,(R (R (R Z5551 u45 45) u107 107) u109 109),Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z6264,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3495,Z7195,Z3495,Z3495⟩⟩,⟨⟨(R Z491 u90 90),(R Z5126 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1389,(R (R Z5689 u48 48) u117 117),Z1389,Z1389⟩,⟨Z2576,Z6428,Z2576,Z2576⟩,⟨Z3753,(R Z7590 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5269 u42 42) u45 45) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1634,Z5962,Z1634,Z1634⟩,⟨(R u120 Z2908 120),Z6620,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R Z4224 u45 45) u109 109),(R Z7808 u104 104),(R (R Z4224 u45 45) u109 109),(R (R Z4224 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4916 u14 14) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5436 u48 48),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1837,Z6148,Z1837,Z1837⟩,⟨Z3323,(R Z6861 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z327 71),(R Z5042 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5588 u42 42),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R Z6310 u28 28),Z2212,Z2212⟩,⟨Z3531,(R Z7278 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5766 u42 42) u45 45) u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2625,Z6472,Z2625,Z2625⟩,⟨Z3803,(R Z7643 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z749 71),(R Z5296 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5996,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2954 121),(R Z6668 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4374⟩⟩,⟨⟨⟨Z87,(R (R (R Z4943 u14 14) u90 90) u107 107),Z87,Z87⟩,⟨(R Z994 u28 28),(R Z5475 u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u38 Z1925 38),Z6184,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3376,(R Z6961 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5073 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R (R Z5625 u45 45) u48 48) u109 109),Z1235,Z1235⟩,⟨Z2418,Z6348,Z2418,Z2418⟩,⟨Z3591,Z7416,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z592 76),(R Z5185 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1554,(R (R Z5801 u48 48) u107 107),Z1554,Z1554⟩,⟨Z2669,(R Z6528 u116 116),Z2669,Z2669⟩,⟨Z3863,(R (R Z7736 u28 28) u104 104),Z3863,Z3863⟩⟩,⟨⟨Z799,(R (R Z5330 u42 42) u90 90),Z799,Z799⟩,⟨Z1746,Z6030,Z1746,Z1746⟩,⟨(R u57 Z3020 57),(R Z6726 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4467⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4979 u14 14),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1079,(R Z5511 u42 42),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6220,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3427,(R Z7030 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5095 u48 48) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5665 u42 42) u48 48),Z1358,Z1358⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6382 u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3651,(R Z7522 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5227 u45 45) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1586,(R (R (R Z5834 u45 45) u109 109) u117 117),Z1586,Z1586⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6566 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R (R (R Z4091 u14 14) u45 45) u109 109),(R (R Z7760 u28 28) u104 104),(R (R (R Z4091 u14 14) u45 45) u109 109),(R (R (R Z4091 u14 14) u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5362 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z6068,Z1782,Z1782⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6788 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4618 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31849 ok31849)
