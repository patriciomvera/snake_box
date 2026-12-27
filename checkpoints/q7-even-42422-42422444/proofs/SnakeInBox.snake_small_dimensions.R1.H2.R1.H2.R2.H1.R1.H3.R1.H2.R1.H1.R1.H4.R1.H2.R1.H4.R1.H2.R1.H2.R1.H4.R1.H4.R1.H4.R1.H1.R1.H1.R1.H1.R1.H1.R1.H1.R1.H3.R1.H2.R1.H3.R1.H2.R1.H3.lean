import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s19467 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 13422362676) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 855787295844155546) (lf 134705745363048) (lf 855787295844155546) (lf 855787295844155546)) (lf 57731273498697) (lf 116557561364534)) (node (node (lf 14161207443) (lf 128649974693942) (lf 14161207443) (lf 14161207443)) (node (lf 127007486189767) (lf 909820592613048362) (lf 127007486189767) (lf 127007486189767)) (lf 2023603) (lf 85768618278940)) (node (node (lf 14966841503) (lf 109957874368584) (lf 14966841503) (lf 14966841503)) (node (lf 981901281160872082) (lf 936859784308146214) (lf 981901281160872082) (lf 981901281160872082)) (lf 17249018049) (lf 105557411676200)) (node (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (lf 15101304989) (lf 3539285) (lf 1116987273641377836))) (node (node (node (lf 2483200005) (lf 123151745466420) (lf 2483200005) (lf 2483200005)) (node (lf 12819325103) (lf 101166210940966) (lf 12819325103) (lf 12819325103)) (lf 61030076604459) (lf 1008922874092453972)) (node (node (lf 14295408773) (lf 900822185827434554) (lf 14295408773) (lf 14295408773)) (node (lf 128107132035269) (lf 7453178242589612261398) (lf 128107132035269) (lf 128107132035269)) (lf 7986798647) (lf 85767678951452)) (node (node (lf 1351717) (lf 9150639012831959007304) (lf 1351717) (lf 1351717)) (node (lf 6376054807) (lf 999910180299456586) (lf 6376054807) (lf 6376054807)) (lf 3293463) (lf 105559827677224)) (node (node (lf 8707709976289488437388) (lf 8634085152666482901082) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1153045214564942032) (lf 3457387) (lf 94564711497772))) (node (node (node (lf 1368199) (lf 954865381221548086) (lf 1368199) (lf 1368199)) (node (lf 5570601027) (lf 127557308579944) (lf 5570601027) (lf 5570601027)) (lf 7315742765) (lf 15033524320)) (node (node (lf 1270046982634954770) (lf 123157785346106) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 981897982089117834) (lf 936859783502839834) (lf 981897982089117834) (lf 981897982089117834)) (lf 1007675) (lf 119857237147676)) (node (node (lf 1324114368224616482) (lf 1053962166686400588) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 1794139) (lf 3457325) (lf 1053958868151468072)) (node (node (lf 3691421747) (lf 1117021358502264932) (lf 3691421747) (lf 3691421747)) (lf 15772442787) (lf 3219847) (lf 119858310889516))) (node (node (node (lf 1695883) (lf 119852807847990) (lf 1695883) (lf 1695883)) (node (lf 55531042086981) (lf 693636815382593558) (lf 55531042086981) (lf 55531042086981)) (lf 1007735) (lf 981870486713860124)) (node (node (lf 1946378261) (lf 136352327729216) (lf 1946378261) (lf 1946378261)) (node (lf 123709085573321) (lf 7453250308979743342630) (lf 123709085573321) (lf 123709085573321)) (lf 17248936159) (lf 1008900880973791272)) (node (node (lf 129204361732267) (lf 14227783764) (lf 129204361732267) (lf 129204361732267)) (lf 999919527894007962) (lf 3408193) (lf 136347495727144)) (node (node (lf 1531963) (lf 101166076616740) (lf 1531963) (lf 1531963)) (lf 131407277777123) (lf 10470088732) (lf 442420)))) (node (node (node (node (lf 1335429) (lf 119852807847988) (lf 1335429) (lf 1335429)) (node (lf 12685107373) (lf 93467884716074) (lf 12685107373) (lf 12685107373)) (lf 66527500738633) (lf 9060515894)) (node (node (lf 1220629) (lf 1117012562409111606) (lf 1220629) (lf 1220629)) (node (lf 1035941177416278150) (lf 127555697999976) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1108019663920054450) (lf 954848888547098652)) (node (node (lf 2885984291) (lf 981894676641169480) (lf 2885984291) (lf 2885984291)) (node (lf 6241820693) (lf 909828291207708714) (lf 6241820693) (lf 6241820693)) (lf 3260675) (lf 123151745204264)) (node (node (lf 130303739125925) (lf 1117012562409111638) (lf 130303739125925) (lf 130303739125925)) (lf 123710025195727) (lf 3473755) (lf 864785693166534700))) (node (node (node (lf 10000343173) (lf 136347495612468) (lf 10000343173) (lf 10000343173)) (node (lf 21475369022) (lf 108863463424070) (lf 21475369022) (lf 21475369022)) (lf 131407546245291) (lf 1117009264881107028)) (node (node (lf 152837887811602) (lf 981886979388571706) (lf 152837887811602) (lf 152837887811602)) (node (lf 1044949476249747652) (lf 828753600967917590) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2023655) (lf 10469605404)) (node (node (lf 55528894308389) (lf 116554944118860) (lf 55528894308389) (lf 55528894308389)) (node (lf 5839167561) (lf 7453376422963449479230) (lf 5839167561) (lf 5839167561)) (lf 3277083) (lf 13422362664)) (node (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (lf 140752589668560) (lf 3482023) (lf 8043735273822407524396))) (node (node (node (lf 1155211) (lf 105558217064502) (lf 1155211) (lf 1155211)) (node (lf 13624713411) (lf 747678911399510036) (lf 13624713411) (lf 13624713411)) (lf 15906726061) (lf 15436144742)) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (node (lf 12249124504285601153092) (lf 828753601907441700) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1711434936395595868) (lf 1035913683048103964)) (node (node (lf 1035923583015338118) (lf 1053965465221333068) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 104576584825608357357961242) (lf 3424565) (lf 6711590952)) (node (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 107598678076773038304280612) (lf 3441021) (lf 1053936877919043628))) (node (node (node (lf 1695903) (lf 622646) (lf 1695903) (lf 1695903)) (node (lf 117111478853765) (lf 96767359156250) (lf 117111478853765) (lf 117111478853765)) (lf 1007699) (lf 10469310492)) (node (node (lf 121506572181645) (lf 109957874286664) (lf 121506572181645) (lf 121506572181645)) (node (lf 123159329751240) (lf 855785095410728998) (lf 123159329751240) (lf 123159329751240)) (lf 16577847487) (lf 3624304680)) (node (node (lf 129204361715875) (lf 8634058127770183745620) (lf 129204361715875) (lf 129204361715875)) (lf 6241869901) (lf 3178821) (lf 94561624293420)) (node (node (lf 11585104751532957909034) (lf 134702523793446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 131407277777063) (lf 1105960) (lf 1053944574500094004)))) (node (node (node (node (lf 1597575) (lf 622644) (lf 1597575) (lf 1597575)) (node (lf 12684992669) (lf 96767090688022) (lf 12684992669) (lf 12684992669)) (lf 136904835915977) (lf 12483387450)) (node (node (lf 46732801122309) (lf 1117015860944044086) (lf 46732801122309) (lf 46732801122309)) (node (lf 57729259987013) (lf 936833394820726804) (lf 57729259987013) (lf 57729259987013)) (lf 958517) (lf 85768618295324)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (node (lf 121510330785941) (lf 936859784576581674) (lf 121510330785941) (lf 121510330785941)) (lf 3178773) (lf 442408)) (node (node (lf 130304007577741) (lf 1117015860944044118) (lf 130304007577741) (lf 130304007577741)) (lf 15101321375) (lf 3375461) (lf 900814489246040108))) (node (node (node (lf 11074117765) (lf 14630469684) (lf 11074117765) (lf 11074117765)) (node (lf 141300197744817) (lf 111063023550538) (lf 141300197744817) (lf 141300197744817)) (lf 1071986469458690250) (lf 1138774)) (node (node (lf 12416376981) (lf 8265096210403906191418) (lf 12416376981) (lf 12416376981)) (node (lf 1044949476249747592) (lf 828753601236353050) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 136905775456441) (lf 8634031075386093895708)) (node (node (lf 11544076450) (lf 119852807929932) (lf 11544076450) (lf 11544076450)) (node (lf 8120885321) (lf 8560199085085080240196) (lf 8120885321) (lf 8120885321)) (lf 3326247) (lf 6711509032)) (node (node (lf 12819226791) (lf 1053965465221365856) (lf 12819226791) (lf 12819226791)) (lf 7181475939) (lf 3539315) (lf 116559775957036))) (node (node (node (lf 95118293049477) (lf 109956263641142) (lf 95118293049477) (lf 95118293049477)) (node (lf 14161600707) (lf 855765302456598548) (lf 14161600707) (lf 14161600707)) (lf 201218077835366) (lf 16644137080)) (node (node (lf 120409073901723) (lf 116561118134336) (lf 120409073901723) (lf 120409073901723)) (node (lf 14966989007) (lf 7010528450110397169700) (lf 14966989007) (lf 14966989007)) (lf 2105533) (lf 128653330300956)) (node (node (lf 1333122667058085924) (lf 819276) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 122610245066955) (lf 3359031) (lf 1053962166686400552)) (node (node (lf 1387172460461703188) (lf 134705744773224) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1892455) (lf 3383707) (lf 128654404042796))) (node (node (node (lf 1812111379) (lf 116554944118838) (lf 1812111379) (lf 1812111379)) (node (lf 116561454579844) (lf 891797398010511386) (lf 116561454579844) (lf 116561454579844)) (lf 679987) (lf 8043555121041219354652)) (node (node (lf 990895282651873420) (lf 954873077937373256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6107603027) (lf 114361558679590) (lf 6107603027) (lf 6107603027)) (lf 140753999085758) (lf 116553870114856)) (node (node (lf 8633859947400709554314) (lf 123159530176596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6510321693) (lf 3211591) (lf 94563771777068)) (node (node (lf 105016045559979) (lf 16443375800) (lf 105016045559979) (lf 105016045559979)) (lf 9076870068535266394310) (lf 116557292929076) (lf 105559827677236)))) (node (node (node (node (lf 1335443) (lf 116554944118836) (lf 1335443) (lf 1335443)) (node (lf 106115691405471) (lf 855774098281185316) (lf 106115691405471) (lf 106115691405471)) (lf 136355080093896) (lf 123154631229516)) (node (node (lf 14295408787) (lf 15704342582) (lf 14295408787) (lf 14295408787)) (node (lf 110514274869385) (lf 909823891684802580) (lf 110514274869385) (lf 110514274869385)) (lf 8121147495) (lf 8043618171436002656284)) (node (node (lf 12013854883) (lf 13422592072) (lf 12013854883) (lf 12013854883)) (node (lf 1098995421161226388) (lf 909835988191756358) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162391) (lf 102261292744744)) (node (node (lf 8707709976289488486564) (lf 15704342614) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1843297) (lf 3539301) (lf 109962706092076))) (node (node (node (lf 13221798021) (lf 136347495727156) (lf 13221798021) (lf 13221798021)) (node (lf 1153027620096901296) (lf 1044942874817134660) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1071985919098699946) (lf 14630871130)) (node (node (lf 12349259924) (lf 8265123232001670463546) (lf 12349259924) (lf 12349259924)) (node (lf 120410416439491) (lf 909828290133966874) (lf 120410416439491) (lf 120410416439491)) (lf 1153058410315284664) (lf 85768618557468)) (node (node (lf 11544076420) (lf 704588) (lf 11544076420) (lf 11544076420)) (node (lf 8120967241) (lf 1044949476047650886) (lf 8120967241) (lf 8120967241)) (lf 3195179) (lf 116554004594728)) (node (node (lf 105564995961004) (lf 128657893703776) (lf 105564995961004) (lf 105564995961004)) (lf 15772475619) (lf 3424633) (lf 1053936877918928940))) (node (node (node (lf 94568470126730) (lf 109957874253878) (lf 94568470126730) (lf 94568470126730)) (node (lf 8338874188302428700867) (lf 114359142547476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040911055) (lf 864776894657396764)) (node (node (lf 8043618172539944263818) (lf 123158187999296) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16040714443) (lf 999895885306118180) (lf 16040714443) (lf 16040714443)) (lf 1941725) (lf 864785690750451752)) (node (node (lf 58827831877675) (lf 16643981388) (lf 58827831877675) (lf 58827831877675)) (lf 999920078253867210) (lf 3391803) (lf 15033172008)) (node (node (lf 11437512784544503578662) (lf 134704134275094) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 57731273252903) (lf 954848892238331932) (lf 5100716084))) (node (node (node (lf 10403094675) (lf 119852807929910) (lf 10403094675) (lf 10403094675)) (node (lf 12027736550504451858498) (lf 855774098549620772) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2007251) (lf 85767007666204)) (node (node (lf 12819095707) (lf 8486457146985404858440) (lf 12819095707) (lf 12819095707)) (node (lf 14295916739) (lf 7453340380972290916390) (lf 14295916739) (lf 14295916739)) (lf 2105593) (lf 126450682724392)) (node (node (lf 1417261) (lf 14227898452) (lf 1417261) (lf 1417261)) (lf 15101305051) (lf 3457357) (lf 1116987273641361452)) (node (node (lf 105015911211163) (lf 1103509465208782916) (lf 105015911211163) (lf 105015911211163)) (lf 9076870068535266164902) (lf 126452897726516) (lf 109956934729780))))) (node (node (node (node (node (lf 1106053) (lf 1117002666804314164) (lf 1106053) (lf 1106053)) (node (lf 846779546229620890) (lf 1103509466953613406) (lf 846779546229620890) (lf 846779546229620890)) (lf 57731273498665) (lf 9328836662)) (node (node (lf 12013756563) (lf 704566) (lf 12013756563) (lf 12013756563)) (node (lf 927851487757353094) (lf 111062486712394) (lf 927851487757353094) (lf 927851487757353094)) (lf 1859795) (lf 1035913683047710748)) (node (node (lf 6510092317) (lf 1053952271081717832) (lf 6510092317) (lf 6510092317)) (node (lf 1744981) (lf 1044949473900167206) (lf 1744981) (lf 1744981)) (lf 17248821441) (lf 5100716072)) (node (node (lf 97318390292621) (lf 119853479051350) (lf 97318390292621) (lf 97318390292621)) (lf 14832803997) (lf 3178841) (lf 8633913990591875072044))) (node (node (node (lf 4630683653) (lf 6711590964) (lf 4630683653) (lf 4630683653)) (node (lf 12819325087) (lf 909818393321357350) (lf 12819325087) (lf 12819325087)) (lf 109412288176133265261609034) (lf 116557293060180)) (node (node (lf 117108525670533) (lf 8265042167208377647162) (lf 117108525670533) (lf 117108525670533)) (node (lf 114912455598217) (lf 6272631657866327261206) (lf 114912455598217) (lf 114912455598217)) (lf 7986667575) (lf 1008892084881031196)) (node (node (lf 55528894275619) (lf 136352864600136) (lf 55528894275619) (lf 55528894275619)) (node (lf 5839052823) (lf 127557308973160) (lf 5839052823) (lf 5839052823)) (lf 3326231) (lf 12885426216)) (node (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (lf 123709958095056) (lf 3285391) (lf 1053936877918847020))) (node (node (node (lf 1630343) (lf 1008908577555300406) (lf 1630343) (lf 1630343)) (node (lf 5033746499) (lf 675621317361451028) (lf 5033746499) (lf 5033746499)) (lf 7315693645) (lf 126452897726564)) (node (node (lf 1270064574820999186) (lf 1053944574500438074) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1053955576127045770) (lf 8560199061995336056858) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1007725) (lf 1008892085149630492)) (node (node (lf 1324114369164148775) (lf 14630469708) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 52232909840411) (lf 3522861) (lf 14227767336)) (node (node (lf 3959857203) (lf 16643981412) (lf 3959857203) (lf 3959857203)) (lf 59930162520101) (lf 3375485) (lf 1008900881242652716))) (node (node (node (lf 1433735) (lf 123151745384502) (lf 1433735) (lf 1433735)) (node (lf 97926090784102505085681668) (lf 738675010679635994) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974947) (lf 1008892084880736284)) (node (node (lf 86322065875085) (lf 954873077803089992) (lf 86322065875085) (lf 86322065875085)) (node (lf 123159329751240) (lf 101166882275366) (lf 123159329751240) (lf 123159329751240)) (lf 17248936127) (lf 1035922479140667432)) (node (node (lf 102815948431523) (lf 1117009263874195540) (lf 102815948431523) (lf 102815948431523)) (lf 1810525) (lf 3440961) (lf 15435874344)) (node (node (lf 34638576115739) (lf 882795695173042212) (lf 34638576115739) (lf 34638576115739)) (lf 128108608643271) (lf 10470121500) (lf 102259682132020)))) (node (node (node (node (lf 1597573) (lf 123151745384500) (lf 1597573) (lf 1597573)) (node (lf 12685107357) (lf 111060070760522) (lf 12685107357) (lf 12685107357)) (lf 66527500738601) (lf 9328951350)) (node (node (lf 29139004465171) (lf 123152013983798) (lf 29139004465171) (lf 29139004465171)) (node (lf 1035941177349128326) (lf 909831587729326142) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 991349) (lf 85767678771228)) (node (node (lf 6644080675) (lf 8634058121173113978952) (lf 6644080675) (lf 6644080675)) (node (lf 5704818709) (lf 7453367404769078444074) (lf 5704818709) (lf 5704818709)) (lf 3318163) (lf 6711328808)) (node (node (lf 130303739125901) (lf 123152013983830) (lf 130303739125901) (lf 130303739125901)) (lf 15101321435) (lf 3490139) (lf 105564659515436))) (node (node (node (lf 11074084997) (lf 1008926169741606964) (lf 11074084997) (lf 11074084997)) (node (lf 106115691421881) (lf 111062486679626) (lf 106115691421881) (lf 106115691421881)) (lf 131407411962059) (lf 119856096297046)) (node (node (lf 152837888065559) (lf 102261292892218) (lf 152837888065559) (lf 152837888065559)) (node (lf 936859236700815496) (lf 7453250300183650320406) (lf 936859236700815496) (lf 936859236700815496)) (lf 2039929) (lf 954848888681562140)) (node (node (lf 55528894341157) (lf 1053958868151468108) (lf 55528894341157) (lf 55528894341157)) (node (lf 8120885333) (lf 936859785918758974) (lf 8120885333) (lf 8120885333)) (lf 3277089) (lf 116553870311464)) (node (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 140752589652176) (lf 3359091) (lf 954857685714108460))) (node (node (node (lf 1269899) (lf 1008911876090232886) (lf 1269899) (lf 1269899)) (node (lf 14161584323) (lf 765693309909024788) (lf 14161584323) (lf 14161584323)) (lf 15906717868) (lf 15436177510)) (node (node (lf 120407060603027) (lf 1008911876090331200) (lf 120407060603027) (lf 120407060603027)) (node (lf 1495254456089550916) (lf 7453232293481722200100) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 2105589) (lf 1053928081826021404)) (node (node (lf 126455045701766) (lf 15033172044) (lf 126455045701766) (lf 126455045701766)) (lf 104576584825608357357895706) (lf 3473717) (lf 704552)) (node (node (lf 12550824083) (lf 16443179131) (lf 12550824083) (lf 12550824083)) (lf 107598678058756990325784612) (lf 3473789) (lf 11543543852))) (node (node (node (lf 1695919) (lf 136347495530550) (lf 1695919) (lf 1695919)) (node (lf 116561655931074) (lf 101165405667354) (lf 116561655931074) (lf 116561655931074)) (lf 1007667) (lf 1116978477548240924)) (node (node (lf 846763051944411276) (lf 1053952271081635912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15034097864) (lf 882806693175001126) (lf 15034097864) (lf 15034097864)) (lf 16577716415) (lf 102258474123304)) (node (node (lf 129205167055019) (lf 119860995244116) (lf 129205167055019) (lf 129205167055019)) (lf 6241869853) (lf 3195205) (lf 864785690750517292)) (node (node (lf 11585104751532957909018) (lf 882796794684669990) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 135805324288199) (lf 1138728) (lf 12482723892)))) (node (node (node (node (lf 1204363) (lf 136347495530548) (lf 1204363) (lf 1204363)) (node (lf 1564735) (lf 909809597228335126) (lf 1564735) (lf 1564735)) (lf 136355080093896) (lf 13422878792)) (node (node (lf 10182836931262867980292) (lf 126450683117622) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7047028807) (lf 828753600833699860) (lf 7047028807) (lf 7047028807)) (lf 2040053) (lf 10469425180)) (node (node (lf 12013838499) (lf 9150593976835685220424) (lf 12013838499) (lf 12013838499)) (node (lf 121510330671253) (lf 111063023878218) (lf 121510330671253) (lf 121510330671253)) (lf 3195157) (lf 136347495350312)) (node (node (lf 103915460010125) (lf 128649974808662) (lf 103915460010125) (lf 103915460010125)) (lf 14967070927) (lf 3391845) (lf 8265042159511796252716))) (node (node (node (lf 13221601413) (lf 123152013983796) (lf 13221601413) (lf 13221601413)) (node (lf 106115557171377) (lf 909831587460890686) (lf 106115557171377) (lf 106115557171377)) (lf 1071986469458690218) (lf 136348502523990)) (node (node (lf 12416376969) (lf 954865382295502906) (lf 12416376969) (lf 12416376969)) (node (lf 1044949476249731208) (lf 7453232287984164061210) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 141303956185273) (lf 116558702215196)) (node (node (lf 94569074278532) (lf 123151745466444) (lf 94569074278532) (lf 94569074278532)) (node (lf 6510256201) (lf 1044949475913433156) (lf 6510256201) (lf 6510256201)) (lf 3408169) (lf 128649974612008)) (node (node (lf 16040452263) (lf 15033204832) (lf 16040452263) (lf 16040452263)) (lf 7181492323) (lf 3252619) (lf 981879282807259180))) (node (node (node (lf 774704907278172292) (lf 954873077803057206) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15235342531) (lf 882786900220870676) (lf 15235342531) (lf 15235342531)) (lf 16040943847) (lf 774704900767809564)) (node (node (lf 120409073868947) (lf 105559827857472) (lf 120409073868947) (lf 120409073868947)) (node (lf 16040730831) (lf 101166882258980) (lf 16040730831) (lf 16040730831)) (lf 2007277) (lf 136349911810076)) (node (node (lf 1333122667058085924) (lf 136347495727180) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 122610245066907) (lf 3408183) (lf 14630469672)) (node (node (lf 11363716796102272647188) (lf 134701181403172) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 57731273482279) (lf 85771235426332) (lf 9150638997438796218412))) (node (node (node (lf 5570207763) (lf 1035944469373550646) (lf 5570207763) (lf 5570207763)) (node (lf 116561655931012) (lf 909811796520026138) (lf 116561655931012) (lf 116561655931012)) (lf 111830139851395718072385586) (lf 774704904525938716)) (node (node (lf 8117414155484147122316) (lf 8043735289215570313288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6107619411) (lf 999900283486847014) (lf 6107619411) (lf 6107619411)) (lf 140753998954686) (lf 119852807651368)) (node (node (lf 8633913991695816810634) (lf 9150593983432754987092) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6241820749) (lf 3260743) (lf 981879282806980652)) (node (node (lf 103916399583387) (lf 134705745166440) (lf 103916399583387) (lf 103916399583387)) (lf 9076870068535266394278) (lf 116557561364532) (lf 12885426228)))) (node (node (node (node (lf 1597587) (lf 1053958868151468084) (lf 1597587) (lf 1597587)) (node (lf 12953575611) (lf 114360216256548) (lf 12953575611) (lf 12953575611)) (lf 136355080093896) (lf 9328951372)) (node (node (lf 117108525670547) (lf 1117021358502264886) (lf 117108525670547) (lf 117108525670547)) (node (lf 128107132035271) (lf 114361021661204) (lf 128107132035271) (lf 128107132035271)) (lf 8121147479) (lf 105563585773596)) (node (node (lf 15235080355) (lf 1117002666804543560) (lf 15235080355) (lf 15235080355)) (node (lf 9003002017000365523092) (lf 114362766721098) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211543) (lf 1053944574500093992)) (node (node (lf 8707655931444491223180) (lf 1117021358502264918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 794719) (lf 3359079) (lf 954857684640301100))) (node (node (node (lf 7231862348606289805445) (lf 15435874356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1597507) (lf 114362497957958) (lf 1597507) (lf 1597507)) (lf 1941613) (lf 123154631262304)) (node (node (lf 12349259912) (lf 981886980059775034) (lf 12349259912) (lf 12349259912)) (node (lf 129206509461699) (lf 7453340374375221149722) (lf 129206509461699) (lf 129206509461699)) (lf 1153058410180968632) (lf 10469687324)) (node (node (lf 1368103) (lf 136347495612492) (lf 1368103) (lf 1368103)) (node (lf 12691900407449786155080) (lf 1071971073811923014) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3244331) (lf 981901273039798312)) (node (node (lf 11879694508) (lf 136354475212896) (lf 11879694508) (lf 11879694508)) (lf 15504007363) (lf 3449251) (lf 11543429164))) (node (node (node (lf 774704907278172292) (lf 1053952271081603126) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1613893) (lf 999880490532716564) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 85767007567900)) (node (node (lf 8043618171440365453450) (lf 12885721152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14966972615) (lf 1044931881579905060) (lf 14966972615) (lf 14966972615)) (lf 1941693) (lf 94563100622888)) (node (node (lf 1342130966025822242) (lf 1008922871206690900) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 999920078253867162) (lf 3506491) (lf 1117015860944044072)) (node (node (lf 11437512780695877238806) (lf 1103509462121775126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 65428391780423) (lf 981870490002604060) (lf 116553870131252))) (node (node (node (lf 14161191059) (lf 123151745466422) (lf 14161191059) (lf 14161191059)) (node (lf 1468229559387742274) (lf 1044925282899525668) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 2007219) (lf 954848888547082268)) (node (node (lf 14966579355) (lf 8634031099575349706824) (lf 14966579355) (lf 14966579355)) (node (lf 14295916691) (lf 7453367402570055188518) (lf 14295916691) (lf 14295916691)) (lf 2105569) (lf 426024)) (node (node (lf 164933992292394) (lf 1117009263874310228) (lf 164933992292394) (lf 164933992292394)) (lf 14832853205) (lf 3490125) (lf 1008900880973873196)) (node (node (lf 102816351084699) (lf 134704134668358) (lf 102816351084699) (lf 102816351084699)) (lf 9076870067985174806694) (lf 1105972) (lf 1008916274136809524))))) (node (node (node (node (node (lf 1138821) (lf 116553870311476) (lf 1138821) (lf 1138821)) (node (lf 855786745484361882) (lf 81373256810516) (lf 855786745484361882) (lf 855786745484361882)) (lf 66527500755017) (lf 119856096297014)) (node (node (lf 14161240211) (lf 136347495612470) (lf 14161240211) (lf 14161240211)) (node (lf 8486430125394151096454) (lf 107764488699972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859763) (lf 10469408796)) (node (node (lf 158336117375004) (lf 13422477384) (lf 158336117375004) (lf 158336117375004)) (node (lf 46734814781461) (lf 1071971071664439334) (lf 46734814781461) (lf 46734814781461)) (lf 3195139) (lf 116553870131240)) (node (node (lf 130304007577771) (lf 1053962166686400598) (lf 130304007577771) (lf 130304007577771)) (lf 1826911) (lf 3359067) (lf 7822284272944942678060))) (node (node (node (lf 4630814725) (lf 128649974693940) (lf 4630814725) (lf 4630814725)) (node (lf 864796144299262110) (lf 909820592344612906) (lf 864796144299262110) (lf 864796144299262110)) (lf 109412288176133265261609002) (lf 1035944471588290644)) (node (node (lf 954848892909928580) (lf 109963645616186) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 128106595131529) (lf 792723704437309462) (lf 128106595131529) (lf 128106595131529)) (lf 2040055) (lf 85768618475548)) (node (node (lf 29140078370853) (lf 981901273039798348) (lf 29140078370853) (lf 29140078370853)) (node (lf 52232641372183) (lf 7453367415764194721854) (lf 52232641372183) (lf 52232641372183)) (lf 3162395) (lf 1116998268757737512)) (node (node (lf 11879702695) (lf 1053962166686482522) (lf 11879702695) (lf 11879702695)) (lf 140752589668572) (lf 3309935) (lf 11543347244))) (node (node (node (lf 13490004101) (lf 102261292744758) (lf 13490004101) (lf 13490004101)) (node (lf 6644392003) (lf 693635715870965780) (lf 6644392003) (lf 6644392003)) (lf 7315693613) (lf 1106020)) (node (node (lf 102815008792731) (lf 12483067962) (lf 102815008792731) (lf 102815008792731)) (node (lf 1053962173398212746) (lf 6272640672762163413028) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1007709) (lf 8634085118581622439964)) (node (node (lf 1324114369164140578) (lf 1117012562409111628) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 50033349713947) (lf 3375413) (lf 1117009263874179112)) (node (node (lf 3557187603) (lf 128658296356966) (lf 3557187603) (lf 3557187603)) (lf 57731139018789) (lf 3391869) (lf 8634085127377715462188))) (node (node (node (lf 1695879) (lf 6711509046) (lf 1695879) (lf 1695879)) (node (lf 97926681115941660810297348) (lf 747682209934393370) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 974899) (lf 85768618180636)) (node (node (lf 121506572230797) (lf 109956934762568) (lf 121506572230797) (lf 121506572230797)) (node (lf 14027440328) (lf 891809494383247398) (lf 14027440328) (lf 14027440328)) (lf 17248805055) (lf 11543085096)) (node (node (lf 129204227498147) (lf 8265123246295321624660) (lf 129204227498147) (lf 129204227498147)) (lf 6510321755) (lf 3522881) (lf 15704342568)) (node (node (lf 34638576050203) (lf 134704134389796) (lf 34638576050203) (lf 34638576050203)) (lf 135805726957799) (lf 116557292929064) (lf 954865381221548084)))) (node (node (node (node (lf 1204359) (lf 6711509044) (lf 1204359) (lf 1204359)) (node (lf 12953559213) (lf 96766956470292) (lf 12953559213) (lf 12953559213)) (lf 57731139051561) (lf 1105974)) (node (node (lf 46732801122323) (lf 1035951066443415606) (lf 46732801122323) (lf 46732801122323)) (node (lf 1646665) (lf 7453160227091591118868) (lf 1646665) (lf 1646665)) (lf 958565) (lf 981870486713974812)) (node (node (lf 2886000675) (lf 119860189937736) (lf 2886000675) (lf 2886000675)) (node (lf 102762974726246480931749908) (lf 8560172049193664806954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326211) (lf 126450682740776)) (node (node (lf 97318390243469) (lf 1053965465221333078) (lf 97318390243469) (lf 97318390243469)) (lf 123710025195679) (lf 3318163) (lf 900814488574951468))) (node (node (node (lf 13221568645) (lf 119853479051316) (lf 13221568645) (lf 13221568645)) (node (lf 106115691421873) (lf 13960085640) (lf 106115691421873) (lf 106115691421873)) (lf 131407411962027) (lf 9328951382)) (node (node (lf 86871553228934) (lf 12482871354) (lf 86871553228934) (lf 86871553228934)) (node (lf 8560226109437932765320) (lf 909828289865531414) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121147497) (lf 8265096193911231774748)) (node (node (lf 88255274378863047984037892) (lf 14227767372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510272585) (lf 936857587298123844) (lf 6510272585) (lf 6510272585)) (lf 3227941) (lf 119852807847976)) (node (node (lf 12819226795) (lf 9150639022727563657306) (lf 12819226795) (lf 12819226795)) (lf 1859683) (lf 3391859) (lf 8486457131592242069548))) (node (node (node (lf 1400971) (lf 12885426230) (lf 1400971) (lf 1400971)) (node (lf 15235326147) (lf 96766956503060) (lf 15235326147) (lf 15235326147)) (lf 1957999) (lf 15704612970)) (node (node (lf 120409073885339) (lf 12885524544) (lf 120409073885339) (lf 120409073885339)) (node (lf 14027448523) (lf 936839992964333604) (lf 14027448523) (lf 14027448523)) (lf 2105581) (lf 10469802012)) (node (node (lf 126455515504774) (lf 1117015860944044108) (lf 126455515504774) (lf 126455515504774)) (lf 104576584816600607743361050) (lf 3506485) (lf 1008926169741606952)) (node (node (lf 102266595197074) (lf 134705744666728) (lf 102266595197074) (lf 102266595197074)) (lf 107598678076771388835266596) (lf 3506557) (lf 1116987273641754668))) (node (node (node (lf 927837191354269830) (lf 981901273039798326) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 954873085387358340) (lf 855768600991481882) (lf 954873085387358340) (lf 954873085387358340)) (lf 811091) (lf 774704901304713244)) (node (node (lf 990878240020267148) (lf 13422395464) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728595) (lf 891813892429758502) (lf 1728595) (lf 1728595)) (lf 16040845503) (lf 105557411659816)) (node (node (lf 129205167022243) (lf 9150566961834990714964) (lf 129205167022243) (lf 129205167022243)) (lf 6510321749) (lf 3342661) (lf 94563100688428)) (node (node (lf 11585104749883086422042) (lf 16443179184) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 128108608413863) (lf 11543863340) (lf 105558217064500)))) (node (node (node (node (lf 1335435) (lf 116554004594740) (lf 1335435) (lf 1335435)) (node (lf 35738356244535) (lf 909811796251590682) (lf 35738356244535) (lf 35738356244535)) (lf 16644907238) (lf 116557561364556)) (node (node (lf 10182981046450943836164) (lf 819254) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7047028805) (lf 7453232284685629177876) (lf 7047028805) (lf 7047028805)) (lf 2007253) (lf 1116978477548355612)) (node (node (lf 15235063971) (lf 1035937872303915080) (lf 15235063971) (lf 15235063971)) (node (lf 1098999269653364932) (lf 127555698294888) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227925) (lf 864793387331960872)) (node (node (lf 130303739076749) (lf 819286) (lf 130303739076749) (lf 130303739076749)) (lf 14967070879) (lf 3424613) (lf 900814490185564204))) (node (node (node (lf 11074183301) (lf 15033172020) (lf 11074183301) (lf 11074183301)) (node (lf 1153027620231151800) (lf 891820487486259268) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1071986469458493610) (lf 1053962168901124186)) (node (node (lf 12416360585) (lf 116560715481146) (lf 12416360585) (lf 12416360585)) (node (lf 1663051) (lf 7453250302382673575962) (lf 1663051) (lf 1663051)) (lf 1153058410315284712) (lf 981870486714236956)) (node (node (lf 11074289796) (lf 6711590988) (lf 11074289796) (lf 11074289796)) (node (lf 8120967253) (lf 8560289157077627813956) (lf 8120967253) (lf 8120967253)) (lf 3457321) (lf 622632)) (node (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (lf 6913024067) (lf 3375481) (lf 1008900880974135340))) (node (node (node (lf 85771370446980) (lf 109956934729782) (lf 85771370446980) (lf 85771370446980)) (node (lf 14161633475) (lf 891794099475628052) (lf 14161633475) (lf 14161633475)) (lf 16040943823) (lf 85765396955164)) (node (node (lf 6862900449933387776138) (lf 12885606464) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13893198023) (lf 891809494249029668) (lf 13893198023) (lf 13893198023)) (lf 2007261) (lf 94561624227880)) (node (node (lf 162734700568612) (lf 15435874380) (lf 162734700568612) (lf 162734700568612)) (lf 122610245001371) (lf 3424567) (lf 123152013983784)) (node (node (lf 1387172460461588500) (lf 90169349726244) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 61029942616135) (lf 85771235524636) (lf 136350985551916))) (node (node (node (lf 1812127763) (lf 14227767350) (lf 1812127763) (lf 1812127763)) (node (lf 1468220762355195970) (lf 114359545200666) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 2023669) (lf 8633850931400998748188)) (node (node (lf 990895282651824268) (lf 8265096218100487585864) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 102157552558725185994768402) (lf 1044936279760633894) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 140753462083774) (lf 123151745187880)) (node (node (lf 8633913990596238000266) (lf 1035944469373681748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6241820701) (lf 3293511) (lf 1008900880973856812)) (node (node (lf 105015911276715) (lf 127555697860712) (lf 105015911276715) (lf 105015911276715)) (lf 8781695141208057757862) (lf 119856096297012) (lf 109956263641140)))) (node (node (node (node (lf 1597603) (lf 14227767348) (lf 1597603) (lf 1597603)) (node (lf 12953575599) (lf 1044925282631090212) (lf 12953575599) (lf 12953575599)) (lf 16644907208) (lf 1105996)) (node (node (lf 10537312389) (lf 16643981366) (lf 10537312389) (lf 10537312389)) (node (lf 114912455614601) (lf 909828289731313684) (lf 114912455614601) (lf 114912455614601)) (lf 8121147447) (lf 7822320292945868685340)) (node (node (lf 12013887651) (lf 126457259802696) (lf 12013887651) (lf 12013887651)) (node (lf 1098999269653250196) (lf 909831590682116158) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227927) (lf 12482723880)) (node (node (lf 8707709976289488486540) (lf 16643981398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123710025212113) (lf 3359083) (lf 94563771973676))) (node (node (node (lf 1122439) (lf 15704342580) (lf 1122439) (lf 1122439)) (node (lf 4765294659) (lf 1044943974328762438) (lf 4765294659) (lf 4765294659)) (lf 7315742821) (lf 1053965467436007520)) (node (node (lf 1269787) (lf 8634058113476532584506) (lf 1269787) (lf 1269787)) (node (lf 129207314800843) (lf 7453367395972985421850) (lf 129207314800843) (lf 129207314800843)) (lf 1007723) (lf 981870487385358364)) (node (node (lf 56628540153895) (lf 1008926169741606988) (lf 56628540153895) (lf 56628540153895)) (node (lf 1549291054145634376) (lf 1071984268622545000) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3260715) (lf 1008922871206674472)) (node (node (lf 12886352046) (lf 15435874404) (lf 12886352046) (lf 12886352046)) (lf 15504007331) (lf 3539321) (lf 1116987273641639980))) (node (node (node (lf 1302667) (lf 13422362678) (lf 1302667) (lf 1302667)) (node (lf 55530505183301) (lf 1044916486806503444) (lf 55530505183301) (lf 55530505183301)) (lf 1076488969238724782) (lf 954848888546983964)) (node (node (lf 8043618172539877081226) (lf 126456722931776) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16040714439) (lf 1044936279626416164) (lf 16040714439) (lf 16040714439)) (lf 1810621) (lf 954857684640038952)) (node (node (lf 1342130966965346338) (lf 116554944135252) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 999920078253801626) (lf 3522875) (lf 128649974808616)) (node (node (lf 16711688377) (lf 1103509462390210586) (lf 16711688377) (lf 16711688377)) (lf 61029808136231) (lf 85771235917852) (lf 5771804724))) (node (node (node (lf 10403111059) (lf 6711590966) (lf 10403111059) (lf 10403111059)) (node (lf 113812943986883) (lf 101166210973734) (lf 113812943986883) (lf 113812943986883)) (lf 2023651) (lf 85767678754844)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 14698569923) (lf 7453376409769309945894) (lf 14698569923) (lf 14698569923)) (lf 2105537) (lf 136347495333928)) (node (node (lf 1351139264859291684) (lf 126458065109076) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 14832853149) (lf 3277139) (lf 94564711317548)) (node (node (lf 855787295844221098) (lf 1103509465343000646) (lf 855787295844221098) (lf 855787295844221098)) (lf 1908841) (lf 1138740) (lf 109957874253876))))) (node (node (node (node (node (lf 1204357) (lf 5771984948) (lf 1204357) (lf 1204357)) (node (lf 12953559227) (lf 90169349832740) (lf 12953559227) (lf 12953559227)) (lf 66527500754985) (lf 123154631229494)) (node (node (lf 7748434236364146507923) (lf 14630469686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035937878814244998) (lf 111063023583306) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1728691) (lf 85767007682588)) (node (node (lf 1335331) (lf 1117002666804428872) (lf 1335331) (lf 1335331)) (node (lf 6241820741) (lf 909823893161197610) (lf 6241820741) (lf 6241820741)) (lf 3227907) (lf 5771804712)) (node (node (lf 103915460059301) (lf 14630469718) (lf 103915460059301) (lf 103915460059301)) (lf 53332690034775) (lf 3440987) (lf 8265006130714777223212))) (node (node (node (lf 9463472261) (lf 704564) (lf 9463472261) (lf 9463472261)) (node (lf 1581121) (lf 107763951796292) (lf 1581121) (lf 1581121)) (lf 109412288167125515646877738) (lf 1053958870366240852)) (node (node (lf 152835740327954) (lf 9150485882748046737466) (lf 152835740327954) (lf 152835740327954)) (node (lf 128107132035209) (lf 792724803948953622) (lf 128107132035209) (lf 128107132035209)) (lf 16712130791) (lf 1053928081825824796)) (node (node (lf 55528357437477) (lf 1008922871206674508) (lf 55528357437477) (lf 55528357437477)) (node (lf 6510272597) (lf 8560172060188781084734) (lf 6510272597) (lf 6510272597)) (lf 3244315) (lf 109957874253864)) (node (node (lf 12819243183) (lf 14630551642) (lf 12819243183) (lf 12819243183)) (lf 1153045214564942032) (lf 3342703) (lf 954857684774584364))) (node (node (node (lf 109960357789828) (lf 12482723894) (lf 109960357789828) (lf 109960357789828)) (node (lf 13356277955) (lf 738671712144752660) (lf 13356277955) (lf 13356277955)) (lf 7315497005) (lf 1138788)) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (node (lf 12249124504285601153092) (lf 792724804888477732) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 893021) (lf 123155772080156)) (node (node (lf 95668720124038) (lf 123152013983820) (lf 95668720124038) (lf 95668720124038)) (lf 104576584825608357357961290) (lf 3391797) (lf 123151745466408)) (node (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (lf 107598678076773038304280644) (lf 3416479) (lf 123156845821996))) (node (node (node (lf 1433759) (lf 128649974612022) (lf 1433759) (lf 1433759)) (node (lf 117111478853827) (lf 765696608443908122) (lf 117111478853827) (lf 117111478853827)) (lf 1007715) (lf 1053928081825529884)) (node (node (lf 103914386137229) (lf 981894675969966152) (lf 103914386137229) (lf 103914386137229)) (node (lf 15034097870) (lf 909823892892762150) (lf 15034097870) (lf 15034097870)) (lf 16577847519) (lf 1116987273641295912)) (node (node (lf 129205167038635) (lf 981901273710936148) (lf 129205167038635) (lf 129205167038635)) (lf 6241869909) (lf 3547567) (lf 16643981352)) (node (node (lf 32439015923739) (lf 1103509463061299236) (lf 32439015923739) (lf 32439015923739)) (lf 131407277777095) (lf 119856096297000) (lf 981886979388424244)))) (node (node (node (node (lf 1335431) (lf 126450682921012) (lf 1335431) (lf 1335431)) (node (lf 12953559197) (lf 909808497716707348) (lf 12953559197) (lf 12953559197)) (lf 66527500509225) (lf 1138742)) (node (node (lf 46732801187861) (lf 15033172022) (lf 46732801187861) (lf 46732801187861)) (node (lf 4899528773) (lf 7453178241490100633620) (lf 4899528773) (lf 4899528773)) (lf 958549) (lf 1008892084880850972)) (node (node (lf 11208532131) (lf 8634085142770878251080) (lf 11208532131) (lf 11208532131)) (node (lf 121510330785989) (lf 7453376411968333201450) (lf 121510330785989) (lf 121510330785989)) (lf 3449251) (lf 128649974431784)) (node (node (lf 130304007577765) (lf 15033172054) (lf 130304007577765) (lf 130304007577765)) (lf 15101321423) (lf 3514795) (lf 7822320301741961707564))) (node (node (node (lf 10000375941) (lf 1053962166686400564) (lf 10000375941) (lf 10000375941)) (node (lf 106115691389105) (lf 127555161096296) (lf 106115691389105) (lf 106115691389105)) (lf 131407411765419) (lf 1106006)) (node (node (lf 10134659209) (lf 8043735281518988918842) (lf 10134659209) (lf 10134659209)) (node (lf 1044945627757707400) (lf 7453223280784909303834) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1693419988264583272) (lf 954848889621086236)) (node (node (lf 94569074278532) (lf 1117009263874179148) (lf 94569074278532) (lf 94569074278532)) (node (lf 8120967255) (lf 8560181070686570725444) (lf 8120967255) (lf 8120967255)) (lf 3309863) (lf 123151745384488)) (node (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (lf 6913040483) (lf 3424627) (lf 8634031084182186917932))) (node (node (node (lf 1663115) (lf 1116998268757737526) (lf 1663115) (lf 1663115)) (node (lf 13624729795) (lf 101165003014164) (lf 13624729795) (lf 13624729795)) (lf 201218077835366) (lf 16644104312)) (node (node (lf 102815008776339) (lf 954868680830386240) (lf 102815008776339) (lf 102815008776339)) (node (lf 14027448519) (lf 8560036937906308562980) (lf 14027448519) (lf 14027448519)) (lf 2105565) (lf 126454307012636)) (node (node (lf 57727112241189) (lf 128649974808652) (lf 57727112241189) (lf 57727112241189)) (lf 122610379350219) (lf 3522869) (lf 119853479051304)) (node (node (lf 1387172460461703204) (lf 16443113608) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 107598678076773038304034852) (lf 3539325) (lf 126455380754476))) (node (node (node (lf 1543675923) (lf 1008922871206674486) (lf 1543675923) (lf 1543675923)) (node (lf 109964384813188) (lf 882790198755754010) (lf 109964384813188) (lf 109964384813188)) (lf 811059) (lf 774704902915325980)) (node (node (lf 990895282651873428) (lf 1117002666804346952) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5839167571) (lf 909828290939273254) (lf 5839167571) (lf 5839167571)) (lf 140753999085790) (lf 5100699688)) (node (node (lf 6862972516324592599178) (lf 8634085149367948017748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6510321741) (lf 3162439) (lf 954857684640104492)) (node (node (lf 105016045559987) (lf 134703731900490) (lf 105016045559987) (lf 105016045559987)) (lf 135805726941351) (lf 9060139060) (lf 954868679756480564)))) (node (node (node (node (lf 1597579) (lf 981901273039798324) (lf 1597579) (lf 1597579)) (node (lf 106115691405487) (lf 96768030212132) (lf 106115691405487) (lf 106115691405487)) (lf 15638249672) (lf 119856096297036)) (node (node (lf 10182981059645083369476) (lf 15435874358) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 128106595147973) (lf 7453250299084138692628) (lf 128106595147973) (lf 128106595147973)) (lf 2023543) (lf 837755297698627612)) (node (node (lf 11476983971) (lf 1053952271081832520) (lf 11476983971) (lf 11476983971)) (node (lf 1098999269653364884) (lf 909834888680128580) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277077) (lf 954865381221548072)) (node (node (lf 6936768500368374268044) (lf 15435874390) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1008928926708908190) (lf 3457381) (lf 8633977040986658373676))) (node (node (node (lf 13221666949) (lf 819252) (lf 13221666949) (lf 13221666949)) (node (lf 1153027620231151792) (lf 114362363740228) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1062978719843958954) (lf 14630838362)) (node (node (lf 10067542152) (lf 102261292974138) (lf 10067542152) (lf 10067542152)) (node (lf 58829979623499) (lf 909823892087455770) (lf 58829979623499) (lf 58829979623499)) (lf 9445854497302812360888) (lf 1008892084881113116)) (node (node (lf 94569074278532) (lf 128649974693964) (lf 94569074278532) (lf 94569074278532)) (node (lf 8120868937) (lf 8781695121958818873412) (lf 8120868937) (lf 8120868937)) (lf 3522857) (lf 136347495530536)) (node (node (lf 106114751783085) (lf 9150621011627589025888) (lf 106114751783085) (lf 106114751783085)) (lf 6913024035) (lf 3408249) (lf 94564711579692))) (node (node (node (lf 94567463469188) (lf 1008916274136809526) (lf 94567463469188) (lf 94567463469188)) (node (lf 15235375299) (lf 909808497985142804) (lf 15235375299) (lf 15235375299)) (lf 16040943791) (lf 85765531172892)) (node (node (lf 8043492070650799079562) (lf 8486511185782886891584) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14966972619) (lf 114361021792292) (lf 14966972619) (lf 14966972619)) (lf 2007229) (lf 837764092583575592)) (node (node (lf 1400875) (lf 15704342604) (lf 1400875) (lf 1400875)) (lf 120410684874907) (lf 3359035) (lf 1053965465221333032)) (node (node (lf 34638307581975) (lf 1103509461987557396) (lf 34638307581975) (lf 34638307581975)) (lf 61029942616103) (lf 85771235541020) (lf 102258474139700))) (node (node (node (lf 10134659219) (lf 1117009263874179126) (lf 10134659219) (lf 10134659219)) (node (lf 1468229558448218178) (lf 765702106002047012) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 2007267) (lf 94568469331996)) (node (node (lf 10671579287) (lf 954873078876897352) (lf 10671579287) (lf 10671579287)) (node (lf 14698586323) (lf 1071957877524906022) (lf 14698586323) (lf 14698586323)) (lf 135255903944894) (lf 6711312424)) (node (node (lf 8633913991695749628042) (lf 1053958868151599188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 6241755165) (lf 3342663) (lf 11543150636)) (node (node (lf 105015911276699) (lf 134704134651972) (lf 105015911276699) (lf 105015911276699)) (lf 9076843046387410583718) (lf 123154631229492) (lf 954873077803057204)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117009263874179124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953575583) (lf 96768164429862) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 116557561380948)) (node (node (lf 14295474325) (lf 7822320309438543102010) (lf 14295474325) (lf 14295474325)) (node (lf 128106595147913) (lf 7453340371076686266388) (lf 128106595147913) (lf 128106595147913)) (lf 7986798679) (lf 109961632350236)) (node (node (lf 15235113123) (lf 128656283091016) (lf 15235113123) (lf 15235113123)) (node (lf 6376054855) (lf 114362766786634) (lf 6376054855) (lf 6376054855)) (lf 3277079) (lf 954868679756480552)) (node (node (lf 8707709974640019669132) (lf 1008926170010091610) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 141302345490641) (lf 3441003) (lf 981879282807177260))) (node (node (node (lf 1237127) (lf 16643981364) (lf 1237127) (lf 1237127)) (node (lf 5033730115) (lf 999910177078231114) (lf 5033730115) (lf 5033730115)) (lf 7315742797) (lf 15033491552)) (node (node (lf 50031738724379) (lf 1008908577824047162) (lf 50031738724379) (lf 50031738724379)) (node (lf 129207314768067) (lf 8560172040397571784730) (lf 129207314768067) (lf 129207314768067)) (lf 1007707) (lf 8634058096983858167836)) (node (node (lf 1324087979945549858) (lf 119853479051340) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1549304248956272712) (lf 3391789) (lf 116554944118824)) (node (node (lf 12886352044) (lf 15704342628) (lf 12886352044) (lf 12886352044)) (lf 15772442819) (lf 3187075) (lf 8634058105779951190060))) (node (node (node (lf 1433739) (lf 116553870311478) (lf 1433739) (lf 1433739)) (node (lf 55531042054213) (lf 1071938084570775572) (lf 55531042054213) (lf 55531042054213)) (lf 958563) (lf 85767678656540)) (node (node (lf 1286173) (lf 128655746220096) (lf 1286173) (lf 1286173)) (node (lf 16040845519) (lf 828755801064947750) (lf 16040845519) (lf 16040845519)) (lf 1153055660864929980) (lf 981879282806915112)) (node (node (lf 102816082665643) (lf 1053958868151484500) (lf 102816082665643) (lf 102816082665643)) (lf 990912328639266970) (lf 3350935) (lf 819240)) (node (node (lf 16644571321) (lf 96768030105636) (lf 16644571321) (lf 16644571321)) (lf 108203214782563847118798886) (lf 1053928084040663068) (lf 6711328820))) (node (node (node (lf 12013723795) (lf 126450683002934) (lf 12013723795) (lf 12013723795)) (node (lf 127007083520195) (lf 909818393589792806) (lf 127007083520195) (lf 127007083520195)) (lf 2023635) (lf 1008892084880834588)) (node (node (lf 14966579351) (lf 9150539933640156676168) (lf 14966579351) (lf 14966579351)) (node (lf 14698569875) (lf 936857585284857894) (lf 14698569875) (lf 14698569875)) (lf 17249018081) (lf 102258474139688)) (node (node (lf 164933992292388) (lf 128657088397396) (lf 164933992292388) (lf 164933992292388)) (lf 15101305045) (lf 3490133) (lf 11543167020)) (node (node (lf 855787295844221082) (lf 1103509465611436106) (lf 855787295844221082) (lf 855787295844221082)) (lf 66527500755045) (lf 116557292929078) (lf 1053952271081603124))))))
set_option maxRecDepth 524288 in
private def p19467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6e0da8b7096330b6c1444b1785b60a0a541c0af1559146628c8a8283d3070c0f445198a3228aa587c2cf05052c2e0e785618a8e15841144b0787ce0a2a0cac3eb0a11064e0ca819309bd2b9e0748054956f091c1414a99803a09ba28cc02716362b9c55b8b07021a02d454c80e100e22d845b48b17053a008c1858b7316310256151829d16162c3c011830b0646025405485190a212fee185802316e52fe6185809496f704041cb45cb8b9608925b9c23d012a145e28b85088ba3091c14545cf83ce2d422e6c50d0a89172e0da84ee8b930c8405445c7859e0a2a2e0c06b0449066e0138054832f066c26d81968b7700c402b45b38b0a0d1a2d8c449033916be126824b091116a627c8b6c8a5b14b429d45a780e22faa2d2c49316e50a7e021829e8b4700fc5bd4427897a109a212c4bd0849108e25e8422869712fc1a54347897e0d1a1e5c48d07950f3624683cc83a712440e941d1892207420eac49103a90c36247830c839f12440e744af891612ba0f4c4c103d10d3625f834c869312fc1a441ed898207b20f5c4c103d50f3e24683ce878f12341e343c9891a0f222cac5bb0b5d15562dd85548b1f16ec2ca45678b8e16c229fc5c70a7d141e2d985068a5b16cc29645158b6614522b2c5670ac915762b3855c8a9f159c2a745438ace150a29bc5670a6d162e2c7858a8aff163c2bf457b8b1e15ea2d0c5a90b4115e62d485788b2f16a42cb450d8ba214322cec5d10b39166e2e8859a8abf157c2d3456d8abe15b22c6c58d0b490bd62d182f48a57168c29545058b8214122b5c5c10ad513262e784c88b8b173426445b18b8a13222d5c5cb099115f62e484c888e716c4239450d8b5611ca17ac57d05e9000628680008a13142400045078a0e0002282c50500012e5e1c18b96828f01040a34bbb89222eea5e6c4bf17992fde2538b9c971301345c444bb892612ea5adc04316b50b0602782c080b7012402d40578092015a161c04f0585052e020814a829301040a4414d808205320bbc04d02ed05be026816e82e301340b84173809a05ca5a7c04d169d05d60268174896b124c25a4317892a0c5a142c043050902b601f80ac80b3012402c431d892a0c7218cc49506310c5624a83148637125418d44b7892612da25cc49309712d160258b4481af012c06b40d58096035206dc04b01b50a1e02182868513010c1444b75849e2dd25fac4fb09bd2fce0da8bb697e301c407080c08a830efc00f40ed8b521502075c0ed09ba03aa5f7c0b315712fb60708a9c97d70794294c52901812fa60ae853b0a3b16cc28e8bcf83ae2f3a5e4c07115190a2e021828a8a5314a40ae45bf84120802294cbc90a5114962df8524814f01bc0534be7803609c25f2c1291699011e01e802b008d0a7e14f804697c70b440364be1835206f228bc5a30a2d0b1602782c497bf01340d1806c97bb01040d2806c97b701ac0dd4bd989462d42162c2cd05892f5e03381ba8b5b171c2d6847297ab01d40f281d701822f3c5d6852697a704440ce45778abe15da5e8c22f03792f3e03a80a6979b0d94179838706912e8e0208ba29797019c0de45598b8e15625e4c5a30a792f1e0c681b8978b06340dd4147834a051a5e1c4af178313242db85c70b892efe2a585358b5214d25d1c1a5174516e62dd85b8977b12440e181d09777070c0e74bb987fe2d325dbc2d300d9155e2e88556976b013c1624bb38922073c5cd84ae96a311cc2648b510b55142e239850b0b2114e62e0853880a7012401380528053009c01480f2828304340a04bb180562dba5d7c04f059a01b25d6c5b30a3914662df8518975704a43bb4ba983622e9e02081468adf168c294405580920152297c5bf0add036602580d88a271704289450b8ba216aa09cc50b0a5d04c609880090271037602580dc827f043409f40dd80fa03725d2c04103622e8e08781469743010c123828696c300b45b045c38b8613225cfc04b01b92e565ca85568233046408d8488973b124c20884b4973716dc2a3c5c70a8d143e2dc850f0ac608a25ccc115003d15462e88550972f027c0774b958ba215125bbc1d10a9313245bb85489727070409e81d88b5f16bc2394b91894a13c2099c0350265156e2c5858f0ab516162e88584971f07fc10081c902e12e362dd85489717083c26f4b89835a05ba5c3c007003609b25c2c1130222080a5c1c21b03fd2d8e1278b62970329041498a3a96ff08241014b7d89fa147e10684de8507010c14143eb8b46147a1f1c3e307d612225bdc0ff01592de6264859516ef16ec2e44115822604542444b7580860b541414b73808612d4253828a96e30b7c036407b80f60c0225dc50109752dbe01e82a7008d2db624984a509712dae16882e896d300f40234b67807a0a940234b65894a12a42094b63809e0b54160439f873e0e7426f4b5d809e09245ae4b61807a0a8c0234b5f807a0b3c14e828496bb0b341604b5b859e0a741414b59899208a42e285c70ac12d5e1b484bf056e10fc5aac34716a713242c28b518ba2170a5a7c11702dd2d3624584af07922d2e2db85938b8e164a5a4c4c90a8216a42e54b47897e0da415b834c85c30b840364b45810a035a5a1cb4312e20cac4c74b43865e0cd44b04b4185f20bec00f485786ca12fc1c382f3068d215642b8855067221ea42bc32f0662215a59fc13d02a1) (ReplayFast.packedGroup 6 0x7040e8412f825e1842115c20f164104be0ee865100920134025863d045604bc2e98bad16522fbc2f380bf14cd04be00a8179000a04bc53b81250c6a01240268a088c6b02d45d685d48c4f17ac20586468457017c0bc81bb045517d65308a6503ae29b21b0c04900962f44589422b8456077432885f5099e137431e823702b21364027804d0096189c21a843709da120c1b08ad08c4f177c1bd83790c4d08ce2a48bba84572f540ee86510c7a2fec11582330c6a178c5d680bf165228665f786388c6b05e402f86350376286231ac1590c692866568804f009a012c1af835d090610e427e84ed046d18d62ef8bef0c4d08ce31a85f4845708cc11585f58092012c534422b8456286405f85f5175a07945894a1982f2001400a812f00be2e9c024804d0bae174c2ea812517d62a8c0f28a788beb05e40028015025e08ac02f8ba7165202d45f786050bce28642fa4bfd87620f225fdc1dd0ca218f40bc805f03762b445fcc04f00960e2c1ae4bad975a012402680e1149529de024804d14ed2b4631c85e30092012c05f8a688c6b05e458f45df8c6a177a30dc4450c3518f6107804900962c8407580f10112027c1b185f3177a153c31e84c109162fe22f9c5f7066a17ca562c2b708452866026812517d62a8c0f28a1895472b4455181d715892fe622384c897e70adc1a34bef809e012c1bd8be8884f0ec40ac82b7084d2fb62a7858097d701240258a6297d30bdc1af4bd197a2075c5304bd580ba004c05643e187c212225e8c049009629925e7c20d009200140268015179304d40cf4bc78b56165c1e34bad809201340258a6696cf067402f81bc9697001400a81348b4f169c2124635817e18d2595c4c10acd2c4e024804b162629b258ec54f16392ca600980050149182e222860a964b070c5bb463d8c320cd430a46278c4e0cd431e46078c020cd43034b218092012c1c080f094eb038453a4b1f80be06ea58ec5bd095d2c4e0708a50962300cc02b4b09823a047c2444b018912047c1014afb80ae084402a4ae784a20a2a565c18300ad0a2616e82889587068c0dd4ac18812247255ec40507fe246255dcb4b095d2ae61d883cc956b0b0421c4ab385e22d5a557c02317f12ab602681ad00d92916037807514892aae0418b9e954300e409a4a9f89f613ba54ec3d504ed01f607b807d0159158e5c68562952f20fc547c6fb081620da546c23915f60eaa545c3af0791166e2cd8590950f0e041d24a8386fe0c52540c07901a929ce17b8314947f077425c42738b1e167a135c26b001609ca519c1c10a9e073a518c37b05ee0c5a512c2f70635288e2d585a1084d28560b38b7e94270df4507c0cd06b5282e17b835893df082426f45c9813e0c5a2d3c5a10b5515060b3843283db170c0e1855703d914f60b381fc8a7715e42c44529838607b228cc04901e1141e0198054875300d409a43a3877210c2129c38101e908c60d482d308b908b6025838f071601b400680d683730ea426783a2827f00b45b3412d87821502082c341072d029e1c184de812b094c128848880a7014c512805315022c4404a80b51611025655a8a9700e20384584802701662da404a8aaa812701ac17340538a0e14640298a1514e62c040498abb15962abc0138ac1014e053c5b78ac2814f2b040498abb15962abc547802115722b2c5578027034e08bc5b78b6103722b0c55e8179078a04b2049cb0114e62a3c58980df014e2abc55081d70125014e283851900a6041409f8a0b016a2a1a09fc105027e0574518413f815e02d458f80b5005e2b9c290822d007a012457d81a7021a2ab45908075027d08b6116823113de137a290c19100ad0416082815d150d04160828a0f144628c4038810d0a5207840d3822f0a42284c1128101147e04fe09f8bad0b9104fe29d813e8a5716542c38346820b01240d3810d007a057458f8afb0a3a2c8454e8179037a03840ad82270a7a14ac1cd81048a3b009c02b415d834e2f42029c05302ba141c2d3851d1461169e05a8b1d17aa2a0a029c50702ba169c51880df015e014a2d3c0b50a3b02c428e415d8a0e04340ae85a7151628cc5594a8b94ae01c45f58a8a94670434059802716d228cc54f807116562d8414e8b2517f62ca2519c10d17aa2f245f545a79466169c507415d821a2f1c0f2815d0a762eb45e78a8d144602cc5f64053821a014c28ec10d1466284c0f28be880a72a1c029817902b614ec58e851d15592a360708a8c978f038454f4bc5807e03f403645bb831a16ea58dc45509dd14860588521141e07840ae853d0ade2fc209fc13f0371148607e81a7045e089209fc17902b5029e013818d00ad024e08680a7004201bc28d85210a2614e409c809302b6049409f4b13821a014c0bc815b0a762eb45898aa197de2a82589c1d7014e2a3c580c0b515712be61b2857c95c306a40dc4ab3963a04345f580711539288e0708a0e8a0f141c5114a7f82020892283ca7f0a322acc5708aef1626141c57c4afd843201b257dc1a702022f8a565c1a7178914b60808b1a825b04240ad852d02592a561dc84368a0f08bc0d381b902f2009c5e380b516d22b2c54a8109004201c40ad8b010a760a74151850715fa08f457d4b1383ca009c05a8a9500e20384294810702122b2c0c6812e8a331464589407780ee02b25b9c0fd007e2fca5b8c2db0515)) (q (ReplayFast.packedGroup 6 0x308e2cf858f0ab93086245848d1071307e27c8bea983b02240e84c1b85de165260cc49309fe137a60bc25b07fa157260ac4fd09dd2c9626084911649304e25483fa98230cd44c6c32b1319303e19583371209303619b8910981707042e685d298130cac413414584360512323c5670afa16dc5c68647095d301e2a281ce91e30cbc19c88f097cb102c5f24c05801604d2601c00f00c605da0a2c4fd028914a62948b95177530061fd83f308220a0a5ffc6d3011e26025fdc48b091e207a511c48d14452fe64ae832d11ed051627a84f3095205125f5c4a509e5241e1998335064e241a5f3c43d12f1288e25e843d144507b626081ec94470ec451147e9898212f43f44829866a0c9c41445e38702178a04bc023012d17661ff85d88c1f134c307422d81f608b255ec43d15792a162248a8495830ffc5604bd186fa2f425b7c37b16dd29ae07d8a6a957310f455c4b83840e2e0a042c0fb0109282627c8a0897ab009c5b44b9189f22e425a7c1ab169d283e5da82c305ee092418d4175976a0b0c00e8255141e05d20fcc4d9099a13bc27a847f03f20d6a5e8c0cd06b92f2626d84d9019a0d6c2438202975b0b7c0d7806c973712040fe4b6f819a19ca5aec21b09e12d462018127088a2a2a594c1a502992c4e2c98532812f0c2c04b4b0b8032001c09a4ad1821e052a217c23d04f1051616c81af085e1172086c10d02892b3627d84f2957b098455c4aa3954626fc2218956954710fc21e8950922b0dfc18b435392362af448a4085810a0d4a54ac02716dd19ce17b835a8bef0f9c2fb466d952a2a8c33681290ce52a8e09281270d012a56329866502561952542c167033129e61078a7789fa08d2538c443078d176624c83af0bb212ba536c1c116a129ae1aa80d6864b0c940544a6996ba299e518826c94cb14542934a618416035a51ec54f03a928e62578b9b03a128d61498295146917be222812b03aa01962f383ce802317bc2ed8043007a019451d803d051a0a3c51b84fb00220eaa032c28d00c9286e51e828f147128661478a289413129425a464b963a174a008c01100060c4c13645ef8bde18fa323c46503a1019603282e48bdf0e642f741538a9614d40a94643852228da319c3b1087a0f221fcc3af078d0fd61fc847d07e917be2f786328c8300fc01e80ba8c770384538463386720cb431946398a8e073a315c12b088a0f3a30dc20b0c3517fe2ff85e48c13070458545ef894a187c27c84b50bd217bc001800f026a1822310c129158d182603280410bf6191409482e7159917e62e681ce8bdf018c0de803d0006003c09a85ef14361884306813d0c9117be01e8a2d0c4217bc0948609027a190a2f7c5ef027a17e2312c5e7039d17fe312813d0bfd1886032841105d1187e0ee85a88c370df430cc0cd01dd185e10382368c2b0df426f46118006003c09a460f89ae2f22305c20903fd181e1be80f48c0b08f414782748c071ae419786c28c030e0c18a45f785ba0a122f9c24905810d4e1a98b9e8bdb04645d34081810202b22f1c21101e2094c03c8b9e8bbf237422988de88570b6421582570585177624d849d110516262d085888bb700fc01e80b68bb316dc2c983c68baf081c26f45d5895213ba25dc4430975147e281851e8b8f0abc2e382b28abb0ec41e3453787020e9a25dc25d08120f1a25cc4db099a08da165c5ab0af20b2a25bc00717cd016e019805a8293013c0268a9480c304bc0308148884f0bb45a84233892208ca1b0c5990a6e05420a4c4150292017c00a8ba7025e183c2f5864b027a2bd20a4c14907fa04bc2f5864b080e12ec328414989520ff409781490c4e19420a4c501096d005e308801702921942030c4a500c10d1621f842682f7013c025837d06b905262528501025e12e2030c5010971014e0e68488802f183c097806106c2005c2f18a190092012c05f8a6a802f17b403083610bc6122c26080170c420dd431d84450992153c2ec85f6802f01841b080170bc604bc024804b14d602fc5fc8638802f17b400b848b02b211041b184c10992150c0bd40178bda01840978361002e0de41b184d9038e1304024804b00a6177c5354053893a122c02f804f0092013400a804b086e0eb41dc814900a615742238b5114d60d1431c455d8c3618545a882f10c2d005e09786190c42012400b80050c7609c41308a8486c308ac32040618bda0124025806106c21754107855c8bab17b4030836117de122c26085db06ca175c264854f0bba17542ecc12b1775175e22285dc86c3175c1cc8361066a17621b0c1c709161304024804b041e03c40758363011217cc0e8854f06c213222ebc3990bae181c10785f58092012c2aec38301e101862f6848b09820dc419a80610c1618042e18bef0b0a181405f8bcd0c05018619a8061065e187a030c5ed09160dc42608647088a13242ae81c717de01840f580bf065e18aa030cbef00c202fc31c406184262fbc5ea839900c2017c02e8049002a012c1cb84fd09e612a40a485f48c9b0e5c27a4647865e18b21b0c4470c3504be5ea81dd0ca204bc30885ed0c7a017c00a8ba70c1e08bc1b0820d0092013400a8647075219340cf43618092012c07585e3175a2c4c0f283608c9b17ac24e843b0892193450481290bf928261d885eb08162d3231ec049009a2d2c0cb46358792179e2cb854a8ba7) (q (ReplayFast.packedGroup 6 0x1e560d78b908f0b2d4c5e643df827a0f7a393cbcd0b16313a199c2d7072d0b1e2c4842282eb05d419987850416124c27c872717f105d6199878502ea0dbc1b2886702ea0d8c1b783330f0a1e841d88795058e033440d87a110be1e6c0e0812b0f5b28240e783fd0c690b1e1b2836f120e325c3cf81c102560b1c0e7479586c60d941b787851012216465942c78a96165c3ca417586661e143d0849309f2082c3d681750ffa1ffc163846708d6219c12e88eb10b713e4249820b10b523ae3df812b187d219e495894107062166066881b85ee31941af42c7891a17142be857b171a163c40d825d058e0ad442c87bf105e1eba3ffc4f909261ffa3fec48d097e1ff42be8b8d103609741654859905a18aa40dc7a3187a219a3fec81b0fa3327c6434175891a082c47d87d1070612fc26f890b02ea033417b839306be027c50747ad86661e843fe87ad04ba12f4246857d0b1e28ca417c383019a2fa23fec785066612f424687a10afa163c3fe87951412312c3c747fd897a12342be858f0f2a1fda3d6c4bd091a15f45c6858f0f2a201442f8797987a1e6a3cacc87182e2822393c38317b10cce3c287970e4e0ccc48b47278f2e0db424784bd06661e843fe879510b215f45c68c3b024a1c9a3cbc30304d60db424787a10f5a23ac19987968fff082c42d882e8f2f1e5c3ff87d1025604c44f147ad86da0ccc25e848f0afa2e342c787ad04c228ce416855c90b70df45ec482d87fa28223e8c85b0f2e28cc3ff47ad8f1a214461e87f48f0b082c640849309f2082c50483fd0822112c26f836307060df43c289ab0f5a205c3d48cc712cd1eb624787a1097a1eb45e489a7097a33223d6c82d0ee6319c379478589f2124c22584df06c628241fe87d112fe12fc3d08785103a12443d68b5917911f4625f87a1091e332c3e8883c99970bc424784bf14120ff43d08ccb17920e6c5ab4bc98f421e945e4857d10ca1cc45c68c7a999712fc40888371993123c1308c5297b3112c26f47ef83820bcc5ec4785919e1fbc3c28cc7891a2f22615c48d185505d61be80cd02ea0d72627c4bd189d0b8e03482e2998b11341c28c4099870b7c1cb464d89fa1932660c4a909e132fe2898570997b16141a44cbb866632e61938904996f00cc0794b59856e124425e85c30b3a0ecc211844d1722084c5ac47d18992153c3e8876518f62262180c019003a0c02640cc93019a320265ac335065e2052659c36f06da2012649c21b192532c64c08327133932be16b82c2981b0dcc4a54991897a159a4b9c36f125925a622684ee92cb07045bb493d82223252060c0710181241e49e89068adf0adc16340c1818215bc284495b85e22d1a493c4bf097a2682483c90706de0d944924907924e0da44b248f5897e12f44b448f191ea241c4788cae9227328c0fe48f591ea303448948f592b625cc19888f49227244c1948990995f258c19688fe993f0e0c04f8c9e995b0cbc3fc4c81894a086c6458b9105be0e5c02e8c80976b2ed4655c2d705b231023eec49d09361f72654c6fb080e20ea653c36f06ca2022652c1ff0402013465146138096013410040118022184a651c1c90396007a650c04b009203ca64fcb1101e9324e10081ff009a12046494c9d87060c725bbc49116ed326e10d8234993312fc25e89ac992f0dbc1b28860992b068c0b84c8181f63202649c4fd04362e3c1008c91835e13c2647c49b093a21ea646c4cd09e1322e27e821b09e5253e2e18585168d1e863d0894e9913253c21f8942990f0e0c63b4c85813e03d263fc2ed08e231fa641c125039d0fde1fb83f305ba0a0a640c06702022e3a63fcc1d063531f60908bb282fb12442d580ed02f931ee0928c3a98930dc41b786a6988313e46204145840e051427e8c488c732d342db846f0c7111962328624946704ac5194c7986de0d944a04c77813e0c7263ac44518dd31ce179834698e304ac09486e098df04ac4ba4c6d825604a4373482b90160da44154c6b840607fc0d68170965b251c1b4899e85270a541498b2c98d312140fe4c67824e30aa632c37b05ee0c54518824918c700dc1374c618112174a3c9c79306621ed262fc1250ea931766218ab898b7316c1b783710d49198e1bb866298b7251c1bb86c28cff316c40583770cfd316e1b783710cf125d62488a328f5b12444ba8bc90f5931665c68c3a8a1f143c2574abb887a2aec2ae4c5785e6258a4c4c2ef1311315609581290db124fe1b38373127d314e5bc855c98a30d9c1b988088b1b16342ba48eb84c2097c4754c4d8a9e3132627c4410b89313623281ce927b0d9c1b9836d1279312e1fe8bc9825630aa0fcc47508ee0fc20bac4d9179205d416c81f89893086c5cd4c478012051a5dcc3af09322ee2622c1c109421432567c13d159d310e2f381d4988312942774c3f8c4a0f322a6c4990a9930f60958c3b8382073a51eca3d0991262e195833513151e8621e87a0987304ac0be4a33946613224a7c94f088a110c3d1494f8f92111c4a747a1888210fc3d046ab865e1aaa61bc43f087a251a4a9c43f087a254a61ac129151530ce19586b88aff0b34161454d87fe12ba234c54d0a9e15fc2648469061930c622185d8985f093c16a82c297372e6c2794c2d86561ada615c4bd076210f4614cb790791309e25383fa908b2ef40e881c1108930964d0832f1309) (ReplayFast.packedGroup 6 0x1df666d8cdd0ebd1da63b487df024a1df23b4c129024e1da266ec3ff0ec5336e203840b137933664e18403138d335e20689c299ab0eac669c3a505a20b92054c0750151334608a83a8999f083c0784ccd961205ba665c2d70be533261a080d6998f2c245c44cbd83ae02aa121c24304ed32266448cae996701a41724caf8a060dfc1d280b7062e329e07f8080993f140c64dc37f0755325e00d800704dd32460e381ea8b5f007400d85ae9913140c1bf898d96c20eaa2c6c211089226320d5c4ff0755045e08b81ab174d113e2c6844e99030654640463986f20e2c1ad41b383660532232c63908c6119231cc639095d04de01c8136990302a40ed4c7f85ae0b02637cb4106290bfe01c82fe98d713fc25a455b8ab60d2208cc1190295319e121827482e701c4061411f82e605bc08f843098bb08f4147830b04c519ce1bd867298b30ee42a04c57890e07fa629c55918952f3605f8bcc98a3023c2e94c4f828a0d62625c1c303d530fe0e381d8984b0e0c5c54b7996f229c2611c5470982070c286856706c631fa610c1c7042a076229ec2090a79306e2a0816718d11506224854097d313f45f447d3887a1f4a47dc43d11f514de28185368abb10f42ae4a8584122a1260cc4ff150d06d627c81b481970df40654a7386f629ca60bc491184129b62488a6c97fb06dc0364beb86d215f21d3c4fb06f20e9a0dac4a509de06d45f5445b8952116c2784bfb811e2ef25b6c4fb16d92fe601b826c835f13c40d785cd0402020c06b4bed843e087403644b989f6087427881a909710e9e1c583a697d3081c64d495392a62722415cca710552f66107825297930bdc17d8b9e973b007c0648ca496b3027c1d280eb010a0c5a5a9c36f0ddd205e628881706d220125a3c09f1461158e09285629603012c0268202957b134407a403b813a00ea17fc04f1579032e06582fe95fb03e45cf4abd8492007a55cc06f0151056e210815a84ab09541604259890e121412c4a1389222fea142c2db0509158e114856317752626657835e92db17e44c4896c936f031c1ad49ab824a05424cdc1251775026e1c18b41003e026c18b41ed892207b22d7c1cd0b5d26361c08c1892d309244a7c2d9058125163ad813d136d0bfe17f835a91d70e045fa4217842e2bf244dc4490702147a444ca1317a20bf41614885835213c2440c8270662200243cc97f06562662414c2db0561209620586e48f4f1e9c19b832b0f211e9e3d383310f1d201e17883670f091fbe03281ce84b3096465147d38762108a200c401138d1f06204840b0e511ef61b388868f7325ac1b4892c8f6b102c39147b38faa04ac41f4785997a170a2a1c54302fd1e0625384ff17391dc63b8836706d224ba3b8c96d06e62512312c26104be239a2fcc2f118ad17361108c9103f90c261c1831682eb05d418489b28b1316245a34309861205d42e4c32f132911b60e0846c861322240bac175090e0c242bdc3830b9111b623683168697108c2c4834a82fb0da44a4417582ea05f44dc456f897a0da44a7446d81122dda232c465079105f61d884bd06122c042e6817588da05f419781750bf20d9425f87b9088a31bc440446d887a05f419781750bf20d9425f848d06120e0c2368383097e082c04f8b97062e1e7405e82ed129d11b621e848d025615f45c6858f03aa2ae4044846c82eb05f41978771104a05f42fc8175087a0cbc1b2848d190e096c62788070af615ba0bac17d02ea0cbc41488148bf31e04184817d160232243c284c50f822af41c1812b013e30941d885f905da11c418d825b0c4a2ae22fcc48d0bf2221a3c2c785065e1eca3c2c32f184a21e425e8c6e8f030c2458088308e4f0e144b4446d84b60c720bec8eb02ea263423680bd02f911b61b284bf0682226c246846d0e4e04ac3de82f30f6911b644d846d07621e144cd472786ca12fc1a0889b091a15f462c872682fb05d4475898d06ca12fc44d848d0416080c0ab817d0762221409587810fde1ef20bec89b02fa1f4a442c98d06ca12fc0ba889b091a15f45c6888518761e02442c48d0afa2e3444248eb91d603344d548eb861205d447589ae96030334475c20b03fe125417b8b6f09d623aa55ec49b093a21e24d6c585069526ae0ba89ae931b05d441f489b888a10f43e94309861226cc44d8309066a25e244dc309111305d44e14885907e30f444e487b88161c12410cc2311f51e1664c848d0f6a0ec43c289ac8f6b15f42e285950b162f344444309910a25c444d8821131a12f421e887b061204ac19587b486130c1c1848c5c90f712342be832b171a1ed461e887a904322144b888210656226e0ba89ba910b1e84442833502ea27240ba888510520db424684bd076215f45c6858f113604ac3de89ab0f01226e0ba8885157a30ec435481384c2204a442c17516862602393c89b0f022214393888894672fb4186498f997a151242dc26104be23b22e6c5cd0f8d16ce2d9859082eb05d44d9817510b626e22fcc1c10bf1216e0ba885b0f8e0ec425e85cd891a223c4d18835131e04ac0e082f30946173461d49e38e5e0da43a6417d825605f22cac1c1094616524d5c1c10946306a48bc3fd0c55242e12d83cc91f70ec421248eb960231aa433c4bd18a5150e2a1859890b312fc25e87be903704ac404c62517f91ffe25f84bd13551ff625f84bd1349)))) (q (q (ReplayFast.packedGroup 6 0x116427740d581aa036c07d835893b302541414969836229fa403c7f504c21fda2ebc5030bad0cf61cd8275863e09d44ec833c8c1712a427945cb8b9613ca2bbcb63055615d616682c08abf01a4173454381e200bc07740f3806a00c407945398afa119c1e3453180f2035a202c02f00a910064b48436821b04342008409080a26f2200c40113850e361c689b68a4704a41a981d488a3150c1e444218892059c104819e87eb098453843e588ce2d321e8c21101dd0d4e2f383ca86672c4c319427b94c207f213bc9430886269a0d2c0fb066505de281820f0469056e2a48c7a829f11240b38436814f082c24a80a6828712fc24788068283083c11b4139899e2af208dc0f901d504361a98ac11245041e0c18ac28157046c05b827b14ba041c52f85b1007a02ac526832514b1041e13d8a5d020e0f441ea8a5516b62962083ca59020e295413d8a5d16c2294c148823d04ee15d409c81411492043452683e5149e290c0eb815d14a1043613d8a5d028604340a78a4b149a291c0d18cbc828305045948a4c8283041c13d844d07ea05045d18a4c8283113413d810707ea045c13d8a5d14b22d84523810714aa294c148823d04ee15c429c85b10156292c526810917ba06941668a57037605e40ad410782ee29340a0827b14ba16c40558bdd149233cc083414184f629742d880ab028229245ee8a4c8283293401e80ab17be292c0a085310abe2964228842119ea295a13dca5904f62932217c24719c105de1678a5882e305dc3058170885b13a4216848887df13bc23e843084f70a9c055803d1a120c9452f8b6900160fbc524827b161e29521f7c2a7188d0c960d48bb684f70f94521832304f5041e0a78047148d02ae52c8a05085e148c08d8a430156295414e8cb28157041c52480ab064a0fba217c5771966342c52e8a05020e2924146829d0546295452983d9085e0c7c1918d0714b5342e50282a71965341e07f8a42948b2c240bb43ef83ae2942192c0fd01f204045218a45064a296a083c1071486046e1f28a04820f019c5d38009140a2da46798a0514aa046c5278a4d14b2019c5d38009064605341f78b69051a043c523810707a201a45b08a53037a08f4012842f045e15c42828a4505ce03ec566411b80ce2e9c0048a0516d2046c0a68d0709520fc265ec18103752d7e07e80ac96b70a7441c8b5e84f72d845298b6916b6295413d8a4f149a15cc0ae83eb197a29425adc00b16b62962684c0050b6229745b48d07854e2962682c03d00d933d61278b5a99e70a7452c4ce3872206e2623cc4716d10f960598a4e84f70f7411e827a83e307c41088b8887c30f941f04ce1852e17da63cc3170af62a0245ec4bd1179287e1048a1e936f0df44db4c7185e60b1a45ec4bf098222f254ec23d153902ae19180aa80df0c8c0374c5f807209c261cc03701490a2e16e828a98070cac4804a2f8926077c4f94a1f96fe03e40fe40838106035250bca1f142d1c861e288f68ddb1bb462a8720943f28bc0a78a1e8ca3110c61c4627805a2da21a7c34f199515be21f856e8b63189c3284347809201342d842c7856e10fc1638346829311240a4463b8c76295202ec05f00ba005c1124be5809a012c5e045bf809a012c2df4bc1840e0802328c82d0ca12ae625483b919e9074e0de819682a7054c0e941cd803a006c0e649fb887e12f424882f3056e16542cf842293ef12f421f83770acd27c60cf81a118062f7a4f3c4c71343102c679417d98f205f44d049e582ce08240e2c055033d022e0e2808b03a1258e130855c9027204c40f47c388f6135c269804d00922c040ce80168ad711ec26b8015009a00140248b010c1e005a28dc44308c9144e24e8b1d1875065637a8833024e1dd2037c827011201bc05b819500fa338a14fcc7118be1f0a0cacbe5032909e623781ce832b12544b0406f92c601bc185819513f22d84500419580de0c2c04b82a5054e27da04bc493083901be03784950e722574094881480df258c03789e717820a9c4f2406f92c6011c146819513e602cc4ed806f1572146c291856b0a2615dc5008b61053a27e44fe823d012e09e20cac047005604d40838bb1053e0a940ca80b313e127662978582832b27dc4fd89d9004608f4037819519c12f065ea89d28a9b2f042a64cfb888a33ea681c50b078d31761d78bc690cf10f4433497d92f20ffc4be42cb88860b2a5f2c08f0d75258e3a58493133a102c4ca4097892612541858023047a099462e809712c61ce41d7844309322f921a5c43f056e0da41a54bbf88920ee421943df89420f7a4d5cbbf135534061dc8453086533fe10a822899fb125410880a699f704ac2324cf98bda0fea67bc16316fd33d622983f09533002454c45ed836217b2679c12908c933c62298c4099df0b7c16b83a299db12a422983f2987f04f461f4ceb89b2136c078400f803a005400780090416244a674c49506f6137a673c4d909ba0672637c38318dd16ce1b382f10762098453882b70b65339601b831497e70bcc5f94a6b8892059c10081fd090a020c535843686370e0c18d4ce389ae13540774ce186462ae266fc45d05be13ca610c4a1027a308258acb1515a6053c5714cdd89fa2fb42794cdb84ba29c266cc48f06ea159a537c0e114dd20e60058b688dfb1df466c87668dcf1d8437e812b0dcd1f7e09281271071) (ReplayFast.packedGroup 6 0x9845938abf01a22294491891d03c612641d78d02835b0344521411d82ae0474476890d08f606b20f6c89f03da1fda0d6c377114a07b4400411d835a04742698449199a12a42528b6509d603440f888e711c61e3447487f510a20d9c63a41f1921a043413580d106d207c42ab842d11ee1e3c63a8852885b09842164557966a2cc41a18abe885b2404195891a83e3200c0f4c7f706561fe208ec1ad04d607a40b7811f023a13b4229842d0926155a0f4c16503d2124c27c81f083d309ac0f48477086213b42298557821a104c4ff89dd140627e41a189090c4a23ca0f4c1650426055c0f884fb120e23b452680d1100211ec2e1855703d2227c4518335114d11ee221891883e3137c0f8869e83f7082423d41f782ce31a40a740d18c8207cc0688911197223f20f9c3790c4503463208a310c82187406886450006129427c837b05ee12d45f7849519c23194244835f03ee19245c8412d800604b2068c64101a203de1bd862281a319041bd82f701ee243c068835e81ef000c3208bef120633841bd82f70c3a136c487835f03e610da068c0030c822fbc4818ce10c3a034417b8495121e03dc1c98921091207ec52b864f00d924860018641121e03dc1c98bef0c3a034424084eb03fa05ac036490f98ca1902481c4bd1242243c1978902953f114c62c4a2587162a7a327c22108ae13c2324c453082d191625e891e8c8312fc4864637991611fc1bc8c4e8c53114c2ea4623871633ca310c44909bd187626088a48c230ee42298433099a1752306c417141117fe25f8b54814b0ee42248439169e309a001c003014a077432045e98382022451c40a5814a17a22fdc443007d17c6281820f0471179621f8ac4814b029430645e1897e290a2edc37714850d0624a837f17e902962ed80890c9e02942db85470ba617ea052c49d095e102c322406386f62892021c341058101060778afb01d5004620a8a168007000c008403f897e2faa001c611000500f60e08c008007018c020803d037a029402180030c8a00fc12d8a730bc217a430e85fb0c6e0ddc22184bf1409148e0e084bf16ed00fe3228641007e00f405b808903be18bc2f485fb0c920ebc291404396f2010c0318041154e17c4314862f037a179431185ff0c412a9e01e803f10b7027c05b463f90b615ea317c411141102961fe8a170bd1010e2f4862f0c1a19040318043008200fc0de81df0c7e1e0405286488c7f0c9c31f40a5827a2a9c1918ae4801b13ec6604003807e00f40068003014a02da5bccb9d0c81289e22183af16f1286650c8a269a170ee466bc453182532de0b68202806f00dc65b447b8892059c50a820108f6121426f84e30a812d1617b8b4494ef0e4c3394a4597da29da2aec499093a1c3214fc1ad148909ce2ae82730fa5065614f8194948f335c5234d0981c202aa0f6c0bf03d9335e0708a62974f2da40048ba68f83335c207c7c11232103c3af4cd79246335c3b34ba7974e01ac1414d07982a08921a8c35105ae0952102c205173d238610481fc8f6b12ac3da42cb86e60984165426591c20e5a011c30b0046099267ac38107a1238627d84f08e8f0cac19a87468f6b236c3da88e099e713ec1d24ced829e0b642a04ce7806204d2331c36f0cc52fee5fd897899632d0c65889ba84f711241e081650865081613d82048d8f1b1c354837112952eb60268bac810703e40fb808299c30efc1e08098997b086c649c20703f91a761bb83730d39324601682708e2703ac07a837d15f911a623481d08e131c2438983350e09310e27e821b02811146222812708a11e9622284430f4930fe4ec83fa9843154461047e7897e13043f34b95891a219a5c7c5d3172a2e3a600c49d1471191e245864697e7114c1d14bdd83be02e22b0c215038e15840e84bc38092065a5dbc01b001602925d1c8ad088623124c7c0bf131e2ef22adc55b19212e7625581de8bef0a6c2fb4b99970e30e2363c36f06ee1b1a5c7c21519212dae0e1880982522022215c42b06b12916240847b090e291203fc07f16bd035606a835e81330264050801e96b7184c5c74a4f8772293a535c20914d52d661b48bf2947f140c52e45018a0228fa543c503150d282e1ce8b6a8c0b0ee4676431f863e18120b9c0e102e5036e27d80da81ef0dec50540dd81ee03725a6c37f063906be11081ae9693082c5ce4809887a2022234c48f08d12c4e2538c0090370e045ac44418882206a2cac4910b29208621e8820961f081c6494ae9826204d40888ce6834b0d540d24ac3806a2e6254ec033049209ba148c29115392b0651d828f146d0e861bf84ff074106c60d8814c957b128461f45d1856617441584a8d86fe01de0408077062d05de2818381041e2a340bb4a7184ce0c52530c36b017e1e1252fc381075528fe2538a3e87bf0ebc1ef4a5d86fe0e9252dc3ab16c202da52cc2d305d1295e26784cd086e10d424184e106b1295652a806d072a337252ac39308aa3052529c377169205fa528c125024e20da527c453074610e42248b4e949b123424788f69497310c545458995be07945744423856e16242114a49893a290e2458bc2940b04a413cc4910b5613242cb854f04f10f26222812b0b26151c13cc2790791216e1c180f501d6082c5e4449f90b623f412e892c88e70ebc24f84728fdf070c3f743e987d206ca06dc4a9071e)) (q (ReplayFast.packedGroup 6 0x25cc4b8436d86da3032451c373128522863a1889f86561d2a395c72b06ee19723a3c3730cb50ef63a383bc8e731ce43a146ad985a1ab2444c2670135219e1b483b118e121761bc84de90a70ddc49447f789821fda428c20f190920be33982d701a9031e107837d018e20b62a18057199d035617b837b01aa01e41af4607841e181a39cc36d06e61cba1dec739065e1cf21ddc3bd09060eec04c8316833b0664673819c9037339418b4803859e276231fc09f0c7d20062238a528ff70dac4c747f989f616440e3c1c7075515fe1c881c6871313ec1c082430b22071a15ec38906b214dc15c82bd0afd1fde25e88c28feb262c4bc47d18412306a3ccc1c118f9085e10b849e8f270d9c1788a3317791e4660188f68f1f140c0a047298a0608e20bbc22b02ee2a1a34fc495184916461c883a484ab082c3e840d199be13c204ac5910b3a23ea042c085012a03443c8869e81a31e3c50483fd01a22464400872904aa28123c7c085012a1a7c3c7879186e20dac48880f712191e3e49189190f8203442ee82551485183608e83168237310c10d8be50f1e333c062847a810b046c042820f012a0e0c24a84fd09be1e442258c850c1a310a3c8c0850236083c04a8383092a13f426f8c850f1f0644621405d80ba113a22ec39108ba13d2042c09502361e3c1078383092a13f426f844b013e083c1c180f5010a11fc588831a810b0e0c10780ef09fa1e4417b82fb01091e461c1820f01ea328424a831b1532325c019812d00a51e3e04a809f0f1d021657e808509e51e3e08d820f012a0e0c24a84fd09be0f4407a8191046e087c5e4857a8f1b2e7c6674649871e0e4410e806c8b1b0e4423d411b812a046c32484f90b1a029c21d80d112322444476848d06de1e343cc885d0afa2e3461e88008f1b163448880950236192427c88ed06de24642468905014e10ec0688449123e20041d8857d0af6217417685948b1b046c04a864904160e0c07b8919120a2434679838511da20043c6891f0b1a1f423c6c2f301a20ec45ac85870b2a217234ecca100d919264918095120a18dc197891083f70e0c066882f14ee07ec5074637870613ec66a411b812a0e0c08d857b013e321c50482f904b60ff431b8799114a2464400844502561fba31bc2110c6e021434e46458b5e09ba31bc4a509f2307c31b85ca82371f0408d8095123215ec04289230c8a02541c1809f05f2327432482110d3b00dc13746498c9233ec3c9832f0f21192665687fa8237025404f869d08fe046c17c864919391a762bd80948c9300cc137411b8272172c08d84f2839b07344ec4645812a13ec31246418906121c61f463781f203ba312c383103615ec04f8c9d074a00cc04280408c47086c27e8c8b198613c230ec4811979183627e8107197a06ec240864e8be32a1c121839103c5173e1c5863684870e0412145b38936290a001c003175916060018a448adf000c5614099800602620bbc00302ed155e0018a548a5b000c5d742ff80060bfa192c0030649142e0018cdc895b000c637449f8006244a23dc00317f9113e0018bec885b000c5a442598006096210bc003042d026e001809a87b7000c651430d80063292170c00317bd0a160018aac84e7000c29641e380062f8a036c00300d9071e00182e0803f000c00f411d80062d0204ac8fd012a246424f89050d3e2004047837505de0c342c0854f0ba6217204ac1c7012a078c48c849f100204742c6879910ba30f42a58a090b2e245a08ec8ed123e0474486838b17a232ac4444257825a150212ac44311d9090e27d83aa83cf000c29b83250be1025604a88fd03e6071e65c8910835b04a41d781c1188a301a052c5dd14850256476890d1232029404a88fd023b20b408e4095812a247a08ec261056e16cc6628272814b23b447e80951546293406888a51232243448f892307620adc178826106e6219c2b78a23095a173a04ac8ed11fa24341788919114a02540f380a5149a071a052c4a5092633c41dc808501f62aac2444095823a11e423f8483090e079c27c81ad048633c42298bf3149e029404a82db1625090e30681e783ce10740f6cab90c0a2d8c52741e783ce23b20d6c47f04aa0d4458d411d823a13640d681ed07722fcc5b183da83db23b447e8243035b047426a84cf09b206b425483b908a62fcc2788b6319f106b6476810d023a11ec0f688f911fe12641b181ac83db104c086826b1232098455f890d114a248c05f869f066a0e04488411d823a2d8c0f68cab0582095c1ed828511d90f6e24984a508a6309c2f68b90850b23f4121c90d149a0bc445281c7123107b6476811d16c6079c20e8ab883cf24341b4810d08f6034421681e392460cac482411d823a078c0f2860c838f24741d780d114120ff442e83f5038e128428541e3823a23b40f2826b03c624320f2c3b908a610e20f1c36908f62934068810d08262464216841f01a20bc41308b0d0aae2afc59881e303ca079c59384ed08722cdc1d683bf1a060a1459783db089e090a0f1c8a70656228208ec157023a078c24984f9094a2e4460f8b0908ae10a41c2816f09be0844476890d0d3a11ec526869f03da03441788a611149078e0f188ef11c60cac47241e3823a24340f184a908a632345f941e386d211ec1358a4d01a20434209891903c610b647f88f903e3126452141e385e2) (q (ReplayFast.packedGroup 6 0x17ee026804916cd14262608a4883f707ec0008509093a010425785b70a8e20f436285d30b2616e42fd8c51133117ee49080410d961ac418584430a711426284849d008212bc2db8547000220f42e9808903f60dfc518831d04b6127402084af0b6e164c2dc848b0bf6244455180410c820f1a2fdc6a70d9617ec35f481597aa0682362c6a718a224aa320c5390ff914260fd80011546090624e8041095e16dc2a3883d048219046288814848309044a4832f126d090612083770d89090624e8041095e16dc2a3883d0ba60224518849d008212bc52485b9091600fc4c2832f124d07ee0fd849d008212bc2db80010a8e090428441fb83f6000460841fb800207ec40ac96f065e257a383c4c1148507ee00087071546027c24e8041095e16dc2c985b9149207ec40a853883f71fdc0fd87fc902b096c64347a98002237a3c8c04d0092067a361c58f12c51a063d08a428c27267c1b586c283d307a419b83311029168e19c833112650c1e5af85a309e50bd6179861280030104340800111ee127425e843d157620741838a428003127425785b70a8e12ac00085d30fea022417a879118a230ca3c8c49d095e16dc25e8be7122d1aae47287908d03127402084af0b6e122c35589890f521a0424e8041095e16dc2a384bd0ba60224518846d1546290a3d4c0410d56262424e84bd087a2aec000825b14e61ea24c4c4ab128d1aae02086ab093a010404f8383063a096c55d890292bb28c42364947813e0bd23d4ca490e371a141b588308d57127425785b70e36000433f86aa8e37122c301868112ba251c19789348d5712f421e8a488ce7096c03140838952020c244456d86ee292228bc4bd0762340a268c4d104161892284c4ab05eb0e045ee807d01de03ac26883a501fe2bec00380ac84c70bdc4c486728483318441e412390e21f6c4f387048117127425e8a4280e71ea43cd4001893a12bc2db85470ba6144c01081c1097a122c21e83b11576048c0398cd9149216b4045895d06d60904284800105ea15b4198826280e7008425785b7097a122c1d88abb024616b403982410a2e2aba287c0410e36143c63d86aa8e3733fc38d47c98eba31ec3e4499992ee1d044c7c1291875143e24e850e8ed7315437681270ed51ab661e86ac901b19fc52446818d0227dc406498b887e21a24b9c36f14911a1e4308687007e1a32419c32f1065033e14382510629004e00980ce92bb12444fb459189f616424a0c20f01dd017610d805c87cb11841f240838902020a49fc50314bd24e61c081aa83ef08240fb429f83ea0a7a461c49118451536248854c8b4f12f42d34401880210ca29cc48d0a7106be03381ae884710fc2114473891a11ca1f2c4c307c920be5e48c78858f0da4163478388922792309c491188908ce2608232893f184c24f46ad99fe230a355c2150f05190635683350d5518e623f864081ab03541618069150220ba041c487010618e22c0c4590b01248e0208a42922f25e466c86cc8d7b0d941b886bc92230dac1bb8940921331243628377129123ce07b88bc878f122c2be8a430b1e118c24d849d078e21f2068c21b01a122fe1c08bd900f2333a451c8bf190d228604f838307a1109e5a986f480830104488440f86ce228a020c40f0956109c1c088a1190e027c13488bf17ba01f402048bf813e140c52f8b61195d1c1e4dc836f12ad131624e8706884f2a3c21388a112220dfc2ee8913098a131c48b446d91e622fa213c91111420dfc48989230bba2a8c213846d05ee2422491c1f30ffd2286480840b1141182e27e821b0c1521e625e89be8cf712f443c4679912a0ffc44b437586ea19ec1b9867886eb0dd41bb88049243248435883730d4d24861ba83771255247e604881c923b0cac35d491b8656220a445c88b06e21a42398c66506ee1cc248cc86506ee1a4248bc427122e2542213c1c10916102c3b286690e6a0ec41bb8426922f0ddc3664913912a102c3884427884e11b2488c9030816243e3ac832f0e9523a6474888e921b0b441698d0692132a8c1bf848b12a226544df89a705e60adc2ff838519e5240e2e489b2920325e4195899491ff32d441a48fd8936127443e48fb927210fc4cc486d968a2dfa423c1c1108d1ace436892d06ee1aca47cc269006a0c7243fc11d10e70c5c538809881fb03fc07e84f290c7127424c889284ff0ac4159827f04e10c3661b89b0819f082400d8007093e0c340af80cf00d9214e0448bdc8e8f130425e871a8d5f24fc494836912cd1a9635286ae8e5f126443f46af90a61aba347c88d066a21ca331c68f06e20ddc431465b8cc61cbc1b8865a8d4b0dd41b986a4842f081c10b468f8d0e0dbc34746c598921b12399c281072d1cae39583750e8d199e39983770ccd23de40c832b104511a60e0808f04c211a243dc87b10e121fe24d849d10fd10ae1bc847d085514a606a8a3082b3056405f852891e70dac4d348ef91de1aa41b486c091df0ddc1b5894281070e2c04148ed86621d2a041c083159923a619788828c87190c51d486186ee0dac43048bf8d7a0da435248ab917e0dbc45548e786e621a2436c37506e61aa242fc86d06d2217a472c331066e2572471c4c1097a1e0a215c483071610ac51247a986e60da43d4428b85162dc42774031806200d407a48a7919a111c3c548a58702140c5c5436d86da) (ReplayFast.packedGroup 6 0x443bb81270e9d17860e081c30dfd05ae008821b0b9e19cc47b88c30e5e05ac2f08cfb098e198e67d8a43097e1b7a2f0c71b0bc21bca0b5c4ab002e086c47b88c3165210545ed8bd717ca00440b581a91a0a198c0948a1c82d705ac47b46638eee1f8441d8a51159d07b63628a43024e12fc3b94011802207b2236c7c511ce1c620f6c8fd0ebe20dc33986630f95004641b80110f4223dc3fb88e508da07b43fb87a112222312236c6a508da1254041491194921da411948e590c623943988a4291ef081c10d85cf161e005c5eb80d70032001c00d8c95093d23a61c58a3e802f086c10384fd046d00463398011002e1c6439888e7898207b6521849b0e91005e41b801112020dfc24a84ab09fa005c472845b0c52020c1c881ed038e1072472c4ab082a1f2c092874f80b229ea008c6730436173c23688c310c600442f0874e8023086c46184ab120200445f448c388a600320b5c21b09fa13d4278848119262e0c0b5822c916722cc19588b68f37096c4614783825208ca1c6c22b07020af41c6414f82ce1e0c1a3879b000e002c031814f090a22a450a414f829e33b416048e386ee19a2412cba317f61b323abc49510491d063ab83350e812096224851e8d8b0f943628a42888f29cc223462b904a1f2a2f3c5e70c55237e13088108c2b279c1ba401186fe327c4698615045e06c400848d396c222fe05a831c8c2b185451f8c9f05a20dfc281820717ca08dc66a8bd705c22f040fe8b45039221ca30ac09f02ee1854657414b82962c5450b851d016a181a0a5c117029606cc0d8800900320504266866e8c2b147405a8bd88a53083c30a4263824a2b4a01dc0510075095627d82550c49034e1bd80d304c503562948a3114e6092406a48518706028c07a482d870621423c6c381041e20b239cc381117e1e3209cc20f013e04e234fc75906de1cd230ec7a10e8e1ce45214447888e20c401f88108bd317a45184183842203ac0c182368973229434f822b0702310c3fc84b90346187234fc3810a0633522a9c4fd0d3d111e3bb84471021076e2a981da919f1f7452147e596561f92331c4af0b6e151c63d8c830cc611ac52148bb80c61d42308c39100d9100626e81a0868f1e0c019842083a70594200405f80be06f41a3416f809a012402f81d2823f120c22981ed06a210745a7816f0502304c0b484cd16c6047a149c26b08320a4c04243518c220d440f24093812606f2457c3fd0c0a1df204ac0950c6522a650f80d68c372d8c2ba82ad8c360ab4042486988ae115403642818952114c31484f105022dea396c72d13c51cce1c7847d09d61e3c083852100162ad21f8c4a90baa13c41f881010e6521861dc84490952114c3478bf316c60fea190c3210ebd217e0938c2a8aab155401f445b89fa087422d44998932290a421c859157a210a42cc955088626f2347c453022e2efc34748438ffa2252215c4fd095211242298bf30c5213c416b821f072d020e17b842b0105131624d84c48503114c1dc828105ae293c6094841888624b2414c261144d1ff622188688643110c39a41db8642076a3e4c445088e24d23e2c6e5088e1cd2396c36506de1cb23dfc0ad016d0fd62578a430b6e12fc23384c10d16164c45783f511511ef615487a5859a0b9a22ec4fd00ce01a410f845c8d7b1e943ea46138d7a184a112c4fb08a62efc314800d02c208923dcc8290ba119d633a8958815729bc05547af84b62a0a112c39104491afe1308b9482df05bc5c4806700d6115c13284f6885310a435f47ab886610d41df82c08f53036407c80fb09e51e9622389588f470aec3cfc45508611e6e3c1802f08411b2e4d98443129519c62738c7f08610abe157867101091b1623186968d1f0ee422984a9169e184421989691919126624c849d0d1d1afe66384f08d63123462e438d871a01b2356c1fd01f2080a353c6a713850a4e14986ad16651a8e3518443088a1e6a356c28f16711a9e22189588d471eac22389288d3325f44c04697891a30a2345c4bf098222ea343c94b066a24b233ac261130119ce3d287cb088e254214aca41052a28da338ca35143504e609c8713046d147e1bf851e8cdf10cc21a804f0259051e0a38ba9046d190e0c0893c8c37190c520453396320a2462041558a660552207c40f0f71143e467832b11a5131e263837706d219c2263c66f06d61e7a1e3c3c706ee0da434c43c791520dac34b43c38d9a02fc4d3426385ee098c124835e84830dac1b486a2814b19cc29c40018002226400080a51129048e3de885e814b0294120800100820f0c4738122878712ac4a383c3093607cc430868a8787131c24584af157616e412d8a730d0d090600088e883f7210419a8842814b000425e898b00820292000c49d0f52010425785b70a8e07ec000883d0382144c51c80890482143c1e186cb18a225dc1bf8a31063a1ff44d2825b06d61e841e343c38382010424e8a39011212bc2db8547091633ec33a8c510f5e0dfc5188915063a1efc42c82ed04b60dac2d683c3078d143e28781c10082127451c8089095e16dc2a385b90c361f24020848b19f61e8c3df87a1007d143e24e8041095e16dc2a385bd0aca143a120c00103f620f43d487a10d4e05d412046a78f42010424e84af0b7a15942db85470d5a01043e287a311c625ca320c4af0a7316dc2dc85930a71))))) (q (q (q (ReplayFast.packedGroup 6 0xdf42278393182a11fc1ac8c2f059a0ae41de8415142e32443de8292823f289423f838c820f0df42248b7d179e11d42ab40a580ba004400684fd0282041c0528b42820f13f40a080c7836e08ac2f840a599fa0644416405d802200342558107014a01742258553018e087c10d83a30552187424e8708818f112c2a9801109fa050458f8bd7064a24fc0ba82bc80bb041c22a805d020e115c008811f001902960838011001a13f41be80a50896154c063821309da0e940b540c789fa112c294856b0aa6031c0a08325074e0ef433988ff13421fd2052c011001a0df408384fd0956114c22b81a50426086c27683a5029619cc2ae80a50bc212bc51c85b7011215644a086e5017a0f240f58718829710540a5822f06a1069622b811f89fa06ec0a0410780220034083811f0896154c0d2821b03da0af6483833508da0aa62258553120e22f43398011055212740fd891111fd0aa6483867307e907b6008800d020e047c22583c7034b083c27e814109e22f5c5ed847511d6193208fc4ab0022003408382bd03da13ac1e3821b043a087c33984fd072e2f6c48682d705b6047c39782a90e5a0294331846c823f047c0d242a989fa083c11c821b082a06c450b851d016a20b43898293096e0aa20f6c011001a041c15e83c709fa18a460a849703d90d460d8841503762c520f6c4ab082a086c109867300220034107835103da1cb433180a483db0044006820f0426086c1a881ed02522b741178ada83db0044339882b03d90d4633988370d160d421e3c21b043e0e8e39c80570f1a001c57e42bd841e13f40a084f109ea2f5c5ed8475072e12e439c873311d5041e008800d09fa041c22585530a5211d451284f1042605ae1de867302d6268447f41a597e607942698428820f004400682bd020e06943398b4711fe26841de40a5814a130437541a58436084c008883711fa12bc2db85470ab22114044837d041e03bc05e8c4b1189041e2558011001a0af427e814117b60b9c27e84f10952105423e84f514f2041c05a809f0f722c64149410786fa083c30380ef020e069421c42bd86fa031c27e822b0716289427a847f043a0af40364335920e0cd43d083a30bc21424220874087471e844d04335907a131c483885f0dea0cd4378416b82ea1e8410788fd0fee05ac1a8c351017a2e5c3fa40a5884e02921a8c4af148616dc62988aa82d720cc411401189fa12ac02086fd115e12a422983b9022e13c41a8843309a617b2006c011001a05ac32d832107460f1c1f284c10e390f1e19086fb0cb6083427e821b03e20f1c38784bd07cb131452143c78642196c24e84af0b6e0f1c24e864b149214e404484bf097a096c45d43c78cb6122c4c887408747196c3aa870b066a292439f84c1097a1c640a7875c82d70044006816b074604a41f289e7078e1ff413c43c7802200340b583a30252144a1d1c7e1002200340b583c707461fa4118880c878f0e8c008800d02d6083427e87dd089208c433f848b095e16dc1e387e519d21f9c52143c7866a19fc40582610a710e8e27e8011041a086c0f88aa3001a05ac4d08011001a13f4106821b03e220f425e867f1546233a0b5cc5b02d60e8c55187f7078d0e8e106816b0fea316c27e844919d21a2c1d183c791fa290a1d1c5c90d9505ae10684fd043607c45518c5b112a022c4df400d80220034190816b0df60e8c22e87470b1a23a426284af148616dc2da83c70cce0ec43cd8aba8b1b122c3958a490afa226438186c30e091176190816b0746083427e84490eae1cac26284ab07ea11741c5862908290e8e37d820d09fa086c5f285cf03e2176c22687530e221cd43a58765076227ea0b5c3210dee1cc4385858d093a1c1c38c400d8ca605ac00685dd095e16dc094854717762e8c4d0400d8ca608c40b5800d0fd220f41d188e90fba1c6c52144e796561f8a1d1c615074612743ec86bf0fb50e8e1188a42801b12ac3298231001a05ac008820d09fa11243ab84530c2a10543ee845c8463110c408400d802205ac3ee8653001a2a8c3f4883d1576096c521861514e61c6a006c00d0426083427e84490eae09ec5d4823109520e8c1dc8cd7144a2d8a118c6150fba12bc2da855109561054118845d94860fd44e6885c8463210c5d1400d801a01842ed416b8022083427e821b002e07c40db816b08ba337c11884e70371117610d8be508b9194e00888370b1a23f425785b70a8e211404486530eae2a8c3fb895d1485194e2a3848b0d4a209459588b28bb7083427e84f5071e0e4423d82368b1b083427e821b002e2f942e7816b089a07c44a88895132a269c4df89fb076626f422ec0db0b1a182a0f8c16714d62e6a0b5c21b17ca13f43e8800d09ea11741c7847a814b07c437c4011802205ac33985db1342196c67d86e10daa12743258335095e198c04480a50db9176e37d867f0eee15b609386c4898f1dd419a876e82d700440b586730bb615b436f8653092a020c67d84c70a11194e3958cfb0a131b5c28486d48adb19cc0b586530dd61ba43778655098215b2329c5db095219cc0b5801109fa1ddc0938653092a020c41887a90fd61a1405f805914c5194e1ba86c48bb719cc0b580110bb61bfc67d86d70dc61b6c32984c106ee153237fc5db0dbf19cc4d080108bb719cc0b586df0aba1bac37786550982176a36fc4ab082a) (ReplayFast.packedGroup 6 0x7b40c0817b092a0e0c2a98193031e04e20bdc00d024207b40bd88fe830313f4107821b0282060465e8b9b0402120407d80cd0c4507b604181e38376031e06381e282f705ec23241eb803a30120f1c22b150e19243c74191832210b20ecc2a1062906ee098800c836f340408b8604832305b424f416988a60ee41f84107820e268c1b886c0829f0adc3b2414b8036035a07bc49d0f32018a041c0f70816020c39a40f781ee018c090851300c604843fe846481ef2044041c08301ee1b1c031812108861194255848b122630ec2a5854f171a165c264803f08ce0f3412d8cb114e6261c19789a281ef018c09080f70106052c0a7837706d207ac359414f8242052c22184651342089c24581d9029e12fc233846b039e152c2cb83cd04b629cc3a9414f8b5613242cb854f03d9052e22184651772122c367889706ee30ec0dd854b0a9e25f42cb84c903c6119c4854083951e110c03181210d8a0ddc33f808306e903de07b87b5002203da096c1c3108d03de07b83770886018c09086c481ef03dc008869a81ef1a1403181210a35020e24a806302422ee4362868301061c6a031c06312a2052c03180f7065e26ca07bc0f700c600340a7837703f6052c0c8812d036e05a425f89a682d316c4000896506620224042890106fe245418e848305f209a4679811d071e1fe422b8169156906de27d800109560e2c31486fc825b053c03180f706ee064452484bf134e03dc0fd812d011228c40db41fb80c620da0c8c0631129052e031899481ef064407b80630c06040c36540f7836e00340c880010296018c1bf800d095605ac44a8ba301ee16441e1807710a62e3a0f3c269063906de03189008323003403188da825b018c01e89190259053e03186cc8297053c339406380c606444f3814b102106460c8814b00c6102c0068001036e127425785b70b7a151c2b2898f03ce07ec5428be1045e08a20fdc40b0eda05242b641e7891605ac27341b78fb21ff44d041918296018c0068849093a102c3f68b1d131d052e03184431342064430a867f0e36125404182f702961ebc61841918886018c20581e704c2096c36289a1001a000425581df0322127452484af13ea10540fd81b7034b2a7c1124191801a00043b487db029e1f5c26088ce80c71cd4006800100c60ffc4718a8f0e221d8c0c88453115e18ac08b8bbe80c708c4031872b06ee0da432b8661093a17a2031c231088608e467d800d0956077c00081e7025a096c13080890482069452484bf0982272c081829300c62d343a642938e2e1cf439d86dd09f60de422489ee834b022467d800d00021c1436a8063169a053c43081a50e19090632e865700c6292425f86608473003411880010e02003432c8377088633ec52481bb0db2130438f814f0e2908c611883770ca908c622181e704b6098437486f1149212fc53986f2845f084c3e8419182f231d402c819083f712fc47f8a73106106960448cfb001a00042a684bf034a040c34480630d19069626084bf0ef621bc0a781a483db07540e7808908de242c5a641d98bba0ff422180010916247c0f6887b0382114c46184a90c0a2894109813b12d615540ec41ed923a06ec48d41eb892a020c36041e7891619042318461178d078e5a68a730112148c4d441bb86ee110c23441b78b72122c223881c835b09743f741a59172018c4584191825627520bdc4430d0d05ae11888368297203c1bb868282931114221876c825b191c230846b1471047e20183de82370efc3d1410786ca0902074c3810d3903962488c0a814b12fc2954087891a340a03cc4d90235018624782ca80bb12440d6400d8022003402e80a5010e018422984590291018627e8011001a083c02e80a504360394255808701d201e411784ed043e018443481e7029503a611784ed043e083c0bd83250b02105459140e5814a021c2768011001a13a402e863d0436142c1698537043e03a45a1408780220034107805d014a086c083808709fa01e4072821f0baa047c0a480db1546241c09683f48293086c10f820f089e012c0248ceb13e1047e224814919de11ea072c4fd00220034107805d014a086c083808700f208bc10e821f0956105403089f308f6047c072814a80f30e0c67e819100f203c20a5caa3002212ac20a89f5120e126208fc73903222292072c44901ca078c59140e587de0b3459140878022003402e80a50436087c0748011001a017431e80a50436041c22780e5010e036c5518907023e04b624e84c50fba23f43c181fa823f0044006805d0c7a029410d8107089e039406d8907010e2a8c1fa40e5814a086c008800d00ba087c07280e9870620bc45040e5814a0044006805d020e021c551863d0436113c07289070e5e0fd2072c38f150d021e255863d089e021c08f842b082901e607a807915f9021e107863d09fa11242a981a1089e01440a582d705b610c4241848508ee0efc0968b7d04e203940748239010e02cc157414b80a211242a9827b041e18f427e8c1507de11fc240847505762df400f827101ca03a411c861b0166021a08fc89b071e11d460a4107814a0174008800d041e13f4255837d020e047c2ea8393089e012c28c411f845e10544f9852903222a22083c0a500ba13f431e81070baa0e4c2274107802200345a380a5036212ac008800d00ba18f410e811f020e)) (q (ReplayFast.packedGroup 6 0x153c07685850a1a31cc15a80c10ebe0ec43b281a503ca1b940ab86510e6903060f9875305e612fc13a40b98e22128c37d84bf00ee19a406083290ebe02141d787810ec5021e2e9808914b62d3203bc087070213ec074874314ba0e4403b809f017103a604385a9113e1d9a043c71102ee077c3a584a303e61d4c17984a509f61bec63581c107fa03a4312874304f6084413281f30ea612fc3c087350f8a021a13dc1f30ea603a438e871102ee1c8c10a81df18320e1437d874b05e613ec312874306ce156c05e838101de02243c9873504c21d7a074c17703be129463583fd0e221bec0e0874b094607cc3a982f3092612fc1c0820b17ea10ec07484870af61d0c13d87810e6a021e3b1875f075e0984043427b81d2121c2bd874304cb0abc04240e9841605dc0ef8c19071e0e442f5874b094a13ec1c085cd0ff203a4042809f06521d0a0bbc2650df605dc451874284cb09940eec1dd16d909963b3826511da0212132c6fb02ee1d0c51f8c9f05a20dfc19086690bd61cd40318377024223e443f801d0222085c119871c82ef1d2c44f876704ca0bbc0bb86690e22070462885010a9e09d63b184730ebd05de44f81770ecd099625f81f30ea5098e24583a2833b07240ce4257928a224212ac3b30bc9093e2298d01153e0584132415582520f240aa406584ba110c206812900ca263a121c5af18c5047e08f859b07f108fe27f84a51966172a03fc4f300fe122211ec2190c2d08ee336819502060e32114c7e1027a1bea0bfc91f104e05fc197883482ff17f41bf88370bba22040418c7704aa096c1178173907a056e0208aba825711243cf41098922056a07fc0410b65039e54585990a9e073c235827881872b541918aa48177030c05d80e70f961d7c41b81250a262252073c0c301760a4c07387770a261dfa073c0bb01860a4c07380ff0fba12ba07fc44502fe16da073c0bb018633ea070c38100c5030e05d8c17026218ac54b81df1226030c2228c3d081604ac041854f0e6a278426483730d3e09543a140c3837e098c3af40bb837e04c41d381df15a502be13c8228815311ac3d6407189fa2d72013cb03167a0f7459c4025960a0f6459d402395e20094549802715de008c0578aeb00e22ac403e80ba80e301c40708343155e29940b9402380462bdc579802515e229f45718049064a03fc05c40239442008c5758af315e20b4415182e4804728840118a7d051a2f52011ca21004a2a4c185825b15e62bc453e8ae3152a2bd401185690a5e0a44576829d008e282c564831d0e41008e0138aef047e00945498023078a16ec5644027804a29f451080270152030c57582990485030e07380df0152093c16a8109156200945498071155e144429280430185039e11d8a7c815329f4510802700aa08f45798aed144200945498109156201c406f80a915d6039c578423d94fa08f40138a20847b095c5758a7d00aa037c0128a9302122ac40388aaf0a2a2bc411e80ff0175095e0848a7d004a2c441a783d10a0d0926434825682132bc4160835714fa0b1408489b70475042653e852d021208ee0cd8a2082130b0453e82c515e60b3402780cb04760b0c51080270a3a007c084827a84770e6c0128a93047609241278aeb15da0c2c1478274858329f41628af3059a009454985f316c60b045758aed04760c2c147833c858b013c1aa80fb077a0b1400d800b077e2e7c02b88690a8109ae1bf826a848709245338b62847b14b416680251526149c5f88ae305c2069c2c4410983522b8a073c249005a0a8c53440bb804a02e2054c31f197e2aba03aca83176d00961b080a90486288401282cf053a0b92012caed01762bac11e8a7d01c62ac4073802f015227a402b8ae30a420634565839f15922b7c579802502120c7c2b880750a0902ee57880af96c22882054caf10f4a02a40578a2081532aa457883c701520c8c576829d017502a65548aef15e20f1c1468a21053a2bb4633857307d602a455883cb01c629f21e5c19b14f90f1e1e385a911e10f1e04f8361880a29f20bdcb4b02f501d603a80af1551099627c84a5188229fc278424593ae137a085c36116a1000e142800304c903965ff883e81830bc404780e48043070425f849114da13242e18b770bfe09142a78585039e0d240858021018105160fb8a6b02890f0e1798594877b0d5463f43a78dce0e9c3ef8c6d0ef10e9e3b087df0f990e8e2648c4d148505de0ee8176872f26ac63d438d8ed61bb43f881250f110e2e26e84d9033e06840d1c1a303790d461f4835086f30044000417f8a7e05fa0e6c1cd05050dd62488a3c84a7027c268825286e32a64550428987ce0a22180c30102290d66514832314210d465c8896918810cd603581bc8367069c5c841b1836206cc5c8431b96320a2427742cb85a6310215ecd0914ea2a42055c0ab051e18ea15dc3c31189071e1bf81c685730ecc16342af86521d2a154c12918550a4e1498bab0dc90a4e093812b0df5028e1c180a3006e0c6a12fc9bb06de2562120c25f100908e618c8ae7055508c61b88365065e1ad20c7c18f00c5003e0b1800e845f11246438b470af609a424181d3023908ae0288850845330ac41e4225809a2f0a0fdc889095907b61e583cf075e216209cc40919f50046008813883030b6c16e84f482f707ac2b74139810600340dd8b0b09fa) (q (ReplayFast.packedGroup 6 0x36e585800c8097083c0258015000a012411480f081a3078c050c063024213f412b82b501a200f405082810022184c14680a7097e12ac24588630dfa08dc0b58513020d028601e82b504ae018c0988757089205940f5813518be01142bb8bf304ee0282068c1bb09fa081c10d81f104ae0344254860b01b6188c00b80fb0402190c03140d189fa081c10d81f104ae03442408cbd00c6190c00b40d189fa06bc06842b580220abe04283311329036e06d845b0436182c5f28610854711ec1c8850a820f041c432425783e600444814025804a0f5c1ea8afe841b08344e38257027a213c0818694853312fc57c419184160642131c26308c211ac5d94293871e000a08bcad1022d09de30f84148483201c12e824082d3111413c40f981f203ec60f4065934e20c405388870ea601944a140a7814e20c44d7808502d21e044d489a7075e1d4c0948887038209dc3d64169934e268c41881690ffe28241fe82930ea505a64d1883102d226a41d78a0907fa1d4c09480a90527037c4a140a9898602a20b4c4f9082205a2053c0a70022269a053c277134e20c44d080a6828b086c1498144852b2b0415580848297036406b800702950a4e10d820f09fa059c5cd87d1040203ec4344273880630d2113c227000107de0818834839728540b381cb0402088c124417983e62ed2029c273010a0ce4139801106f205e414a849501060e0c09382110bea08ac3008a99192e07dc04284090532110c12d85d9191e230425785bd0aca014c46b8cff1119014e14c827306f205e414a849501060e0c09382110bea08ac3008a99192e07dc0428409191e12bc2db859309760eb4254805282f305e414987c6853309cc2d1808483ef07dc54e82ff084107de0b3844903ee138c21a422b85f60bdc17c81650456007a14ac29312e209cc607429386720214139c08316860de41398291802209ee25580ba84e708442fa822e82f3004425581790175099e0b2813484cb26d409e888e8297127c0a58200847b2f4c0d04165803a059211bc4c91486153c33c8c3b1951059622483c102c90866026821882cb059410c4231803e0f6c67b41119602044400f422989b204d43c842198866253c21b421785261f2a106c7250cd6040c3ad400f801e05d20c7c03900560aaa089c31d005a1832088c113022222a45c240d381a602120bec17d162d045e08b8b29033105f616d8b71082216920b9c4bf05e9056e2f38c3c82b304a42018a4a825f08a441d41078886225206ac3b907ce2d8c21840d397022e8414a40a183d6317c2e3408b834200ac574404184e608da01ec03d0116034c0008c9f147e228c16880d5020e02840978041089e0562020c8f30936010434041598a060834132818f046d0286069808b0002228c51f850306fe125410385d70142019c11e80fb0432063c5ad40a18116034c0008c9f114628fc168810706fe234c65780a102b212542eb8531002e063c5874159892a0dfc2eb8bef00c604c40f58189042d041e08380d301160004451820d0e52063c1a0410781a6022c00088a301ff04c403140d58116034c00080d5040e07cc1bc820d1146264c35c882313061d2445b87b7024a056206ac0d3092a022c1bf8bf50b22000451f8c9f05a2140c318844f046e11ec22540d3820e0cac4bf80d50116041c19580d3007a10f407f40d58116041c19580d3007a25dc06a80fe820f041c1bc8992820f041c33d803d00820de4524887c820f10f421f893481ab10f448040d383e623d2045c37901160cbc4d884bd0936034c01e89228117034c1bc803d008221f4045899281a7034c19788fa81a70c3461b8443129100f601e81f306f2034c1b4895081a7269c069840f00821774643825b157605cc4f3875081a723bc0f9803d82fa00f419c832f0462034c482403d82fa041c0be836d008228c404480d3106a00f442a40d386da29cc12d82f714622fbc24a826701aa242403180d318b615bc24b815a82fb0db45a3836d04f60db4643817d0bba096c0ad8b2c84f70dbc1b2832f168e24c20fdca2906b20cec0f0c5830a5e319c51541b387ce2c5c620414f835206ca093c2110c41042e1d7898f0252100c31a40ed8806049c08540df88860dbc50240778e9601dc3ac80a7065e187c3b340a7829e008619087110df6008404485d3171a01dc3ac80a70e3a082c39a8491007e1d4c066874b064e2e5c3a140a780ee1a7c01080890df6070c260832116ed00863a580770eb20a4407681fb04f61d4c1b286fb0e22037c0f084a305e60e1c053802084f7082c1c18618814f0a440fd80ed0876029c14c84f90ecd07ee0fd827b0ecd07ee30f814f8cd201dc3ac81030e4503b6151808505220c843af8a310ea601dc34f87350e3a130437d84910bd608cc2d582930af20abc334822b061232740fd848304b603b40a782c8855f0c8403b869f0e3a130437d84910eb2170c2c28bcd0e950a8e03b8759065a1d2a14cc077121d0a463a1874b00ee0c9c3ac4077810e1d9c03b827b81061d7a060c48d018109d623c86388457084411540b980d202e2132c4950a3d074e0bf883e82ef123441440ed8892074a074c47d0ce1030621e8516817301ac48640878e961bec27f81f30ea61c4405c874306fe1644546808706fe33cc1c28711094607cc3a982f30382124403b866906d612fc0bb854b0a8a) (ReplayFast.packedGroup 6 0x1faa095c36b017e1fec1a4883d0b0e163c3198836822b004c06e8391161602b401580b681bb025c169802b002616a430f84a509fe2b340da83a502ba136426e823d0bf60ea45e280b6812f03740098a0903d6038c04b8c4081c713fc0be40dd8056004c14a803903d606ac1bf82708057004c50481f3094a00ac5d881ab06fe045409a4055810a06ac1bf8ac1170e2e643df40138026053c30f81bc802712940098197028233cc0f983910525004e00984d909ba0664112805119c601541c781b880ab01b4142879480a30e040cd84a5080a0e745668c4116e602da009ca0919e60e3c02a8051082e004c153893880a31e041728938802713fc1128cf3071e0e44036805503e61294009800502f201441088a090732105c071829b02a204ac04480ef01ba02da095c5a9141a02c4095415184b21732095ca09082e0a342558a2906b2078419f40e389fe297c02a401380aa084411281f3094a33cc1c8838f00da000c27f898d025608840098201015a038c05b412b80aa01440a884a50f0204aa0a8c4ff00aa282420b82a114bd015667984050722066c02a8007800e1efa0a0c4d9080104e613581aa80eb31041c7853303660fb455b827500e9036608081f301b208841164137855612dc0568c39016d04ce1bf81f319e601941c282550572167c1768471171a307448a40e183e60192002c00501c104ae0028644824f00141214123800a049a03fc00500fd04660028802822b00141804111800a0732087c00502f504360028620820f001447540f7800a2762075c00507c103a60028cd081b700142d740d1800a0462064c005032502e60028114816700141cf40a7800a137a052cc7b00ed01be0028b75162e09441f181f503c9013601082af00a618dc04140418412044200ac2b10566174413e82708003000400a877d07fa0084302804109b21124031810f026e04cc18e4041802a0ff400081b70ef9005607b817e800b013400a84d5099602d400283ab014d001605280050082013426a84d70996124c26982a7053a07e437e89fd13b601bc12240a5809a02cc00a40418082132c26a83a5014d01060268015016a0102002c04d000a135c26980b9102a029205cc047009902960268bd513a602e424983a68083013400a80b3000a135c265849317ba1f0c020409785ba2c1a026c005139d005600289ec80171d141308736800b013400a8493083a00540028c4713a1001600a847708ea001404b83f710722742002c00b000a005423a84930832280419282d314b22f2c1518bd6801700540428493014a106408689d10c4e2da44fc800b050e0a3c4fe40a5812e005423b847509260fcc0fc80a50f822742052cb6900162e9a04bc015012d013600a84930f8100560528005800a013400a80490c1e2c7a060c33302a10296060847509960292060c4d50ff2029a05cc4950041029e2498495196102960d388848143112412740918a26041c131408d839232da039c20b009201440e580c9018a0922010cb430096023401082111642024427d8381007a049c0d284ab00e6104c517407380e600f2048c03d00960694255810d00e711241c081f30ff201ac22b81610f55008601081f3014e0cdc4b54021897e01cc0108367004202844804021809605fc04688d1116a21d43d882150ac60082039c4bf00e60d9c04880a182fe0cac4418c750f75024601e807309f600fc327808d065618b41c486aa80e7258424d897903e601cc43d817f081e31d43d84073891612bc03985b6811f012c13d40738b261a8c0398567097e119c4b380a719b62492039c8170d5e0f24039408d8106240201fc4a503a602e401f80a103e6129450984a9092e0cdc19580a7132e12fc1b382f1011e02341ff8cfb02ee1e72046c32b0f6e21f43e48a6d038229244b285c3076a0edc1e98091011a1544640408f817200fc195804b014a028427d847501a2038404186b90a1e21f445b808f0ac1029625281d3014200f425281f30ee212a44e380db193225b450984971392270c44e899d135e256433a81c1056e27ec06085ad014a0f5c0ed403f814207cc25284a9007e271c4b6881f10ee25ec02e874481c30e04093403f8096000405084fb08ea03840418381024e00fc3d38085027207a201fc0a109f6012c0008083070211d409386a3094a07cc5098497051a03a405384af097e16dc2dc8a430a8e00fc40b8797024503860258001014213ec0f984750d5e21c440c8967097e03a42898a4902421a8c070812700c503a625484a50d31034623e848101a1036e1d783b31381034629e84e90a8102e605c84a5138502e605c84a50ece129425489c700ba0344177810b088624ba068c4a51339017602e84c3021502e6252889c814312946584027897e1e12012c9c705d6106c0128026809713f4050804b043e00440a080d10376059441687f4809706ec025803d089203a410e80b908fa13a42968430817300f4074821b043a112402580b9179e01b2025c12b01d202841078257095613f40258141046a11ec0c0811b08fe059400680db0c8607ac075857b18bd046e27982df09e103ae24084a9040a105407580b5055903a6050825709fa1124025814108f6115408d84f101d213d2095c0a109fa012c227818d007a049c434847508ee13bc16b812a831b02841c1801101a21fd20b2c18d0019)))) (q (q (ReplayFast.packedGroup 6 0x560008013076210f40e9848d01b20244007c07b097a0bcc00782b70afa17fc2ca838700bd003e04384a314d9002e009841f041601ac27e80c7001e005c0a3800b19162e6c01f81850aa5002e27e8be9002e004c20f80c7001e16fc012847b05ce01e406285530062015c4788183089a02d404e801507fa055c005402582360b7c16d847f095200fc012838310e501ae035815f0b7e004c0e9820b00e6023c066811103fe121c0328119023e01b2047c1570002025427a84fb011d0256000809502ae023c27d8391038e18da047c07b076210f425e848d0afa288c15b808e812b0ec421e84bd091a00fc02b809709ee13ec1c2807b0afa2d5c047407380d6055c0008013076210f425e81d3089a10942cf8073017a033404781550845023e04383c3010501ce0398001002601ac226820b087a0ec40ab848d0b4e0d8c053818b19d501ce0008013087a0ec40358157089a123410584cf09f6138404781ff090e01cc032408f89f60004009843d07621234066807380f6169a035c00100260ec421e820b040207f405e80cd090e12040358073099a0252039c4f309e20e14226834b028615ec047406b841607f42408201019a02f40008013076201ac26684f309e20e14226815080d7082c08381fd0902080406680c5037a01ac0d4810509ed004e0378a9f002601cc37e8415169605140ef8a8882ab0bcc0484151869601fa0a5cab300a104ce0668111026503ee1198054800f000405580770192001c0ac81d280af00fc27840078296001c0ee80ca800f2a1c0448bd90702083c07780fb018e14740038056829702246448b4c8273018c42b8090826f0044087831680f70d941b4807a810b0cb4042406586b60192099c35d00c904ae1af806482430afc032411f872a019208cc39300c903360668064822b0bf4032411186fa0192087c37b00c9040620881b281ff12845c9407188a612a403840ed80fe0ddc03a40e5810a09740ad40e38d22199409e86c881bb100c08f40958412067200ac27f0029002e00080950016208206ccb6f00c9000600089c281af000410640258002009206ac00104bd032e00080e4819300044e340c180021eca059c0010d7902ae00086a6812f00042fc409180022672047c001125d021e000886a8107000449d407f8002256203dc001129901d600086d280df00044e44063800226ea02fc0011121015600088c880a7000434a405180022602026c00112a5012e000889c807b00043ea402181960192008c2f700c9000604780010042012c01e821100be08bc026400180aa012c000817f00a201dc00888931116018c203805280ab008407f803d002207cc1bf82af00c623e4133405382420242028c08f007a112400882af009600840db8a9f0d1e342c14b8a7301a9010617b82f90906112410c822a80230044221817f134201da008c04100222332020c0830522089c2248211020e014a006cb4b02dd002e090800d1386204c094800a8063086c5e0402b8896041a00dc4910b85004e03984208007129427f80030026006c125824d00562d84018838106fe0e7461c807f016d00c6504800300560a8427f8cd28057004c00d800319c602b449c8a0909fe326c61c80b7054a04e2009c02b000613fc00980311272338c64d826d005a0152018c013000600c41c88041192e02b2020c00316c2004c63180b68063000c5b080130c3e129427f8acd047e29741118b8717f21efa009ca090006004c1508ce30061004e30f800314120a8467182a5051a004c0df802b03e612ac1cc8303151a0e8466581fa8063000c50482a112720a9409b802b80062824217824701c63102001c013000613fc5fb8077005600c4097883b01da20da018ca0907fa00c444a8897075e1142018ca5114120ff463d854b0a6a00c459f89bc806328241fe8154805719cc3bb87cf0efe042c3e540038006282430f8013010a00ac5c88ae105122862015c02b141200c414482cf1412004c25284ff18820c6c08c811100de07bc22580b2806302142d4815d00062862015c0031412338c0dc8939052a038c144801b00ea1efa001ca0900060a9c27f8cd3073a0b2c1724003835613741c081b903e600ac1c780130a3a16a467184a5016a0af400180d9029500ae009861f005606fc3368ad6805704c4009c4ff0026025c015804900a20322015c097002607cc27f803118820e740f5802b089204340c38575086900ae0188c41172204040098a09161602b45a581f3012e0e3c1c28ba500560ff40908065094a13fc0208bf70afe2a8c11080b70bc6022408782ed010e23bc03d81d50a9615142cb858506920aec3198a8b138901ee41e812f018220da020c041006a02da020c135017209d420b403181ba13b404b839d07220e145048013089a0ff40f984a509fe07ac2fb8041010a105c2298371006201dc0f98b0b01ae07ac5a5806500f6045405582ed021d00c610885e3014e00c40c4849e822b048403280d711de01ec055803504622a8c08a8aa3107a26fc46381ad12ad045608a8951115a2dac4084115858e0adc22f85fe80f71aa436686bb10ce1b42020c0dd0722004c585809703d62d2c1c2844d03e6129427f8bf70afe115c08a8089006a043c176848700f618fc020812b0d521b3c34281330da104ae0f9806506d62a8c0098a0907fa048425f812b06ea) (ReplayFast.packedGroup 6 0x4fc05b400f801e015a037ca51042d01b634b8a05075e20ea035c0030d0901160058295062a0b6c24380f68053002c18a802905f20192012c025004700c405a8a2d00030004022401b8036008a000c14f0001003600d800c80d302a4000406782fa0002032c1010001018e000801b01410186000801b06a1017e0d8800080b7006c45340599882000202bcc1f0001015600d85de80a72fdc0004051896a0002027c4b30001013627c800080971294000404980361a6a023c01b11b5011600d81bc8087006c46e40418822000201fc01b109900f600d81be8077006c3c540398036236201bc0b50061009600d8001004a2a6a01aca09000100ce00d88d4806316a4000402f801608240868317063a121c17c82fb153209bc089803301ea02dc009807d16be057c0b8402b803a0f6c0b188e08053002c5d080ce804f18bc00040038036000c3f94007800e21ca001c001000607da010c01b0fe5007e5ca883c8037187c000400b8002282400085a900020e0c00f801b0ce6133c5fb810f097e0dfc1b184b100160c3c18982a500b60344000861f016e01f4010400b8002002c1c1861f003e04c41bf80590476281a005c0010036007c339861f099e2fdc08784bf07060dfc1b1819b008a02d418c800b00ce053407c8021847604c41fe8a47004209e4342400b800212c400d801f099e2fdc1fe861f00020e0c08782fb1992121c2418673097e0dfc1b184dd099e06c40118b01001608ec0988a47015e0082011c5cb001e1704082401f8002133c00d8bf707060dfc26e84d90c3e007c17d830f0622008c0cd808b004b053c0de4023816e02b4034855f0471006e000801b07060dfc30f82eb003e0be418783110046066c023838a80470a541418069010202da00dc01b06fe26cc01183830206021435d402380020dfc30f88d5010a236200dc00107fa043c25f838306fe0d8c30f801b11aa02143c3883511960394425401b8046040c042801a804719cc41a819504f1007e011801f000204d425280b8803f007c28380010c3e0e2a00fc001062a137426c8a830632180430f801f080a024c11e83a90341007e00085a90002009418c8315099e02d40148027003d00a600083190566009e25880e8804b180418c840500020c5426c8601004613740e2861f03460502011c0010c3e206c26c84dd004609a401240238002206c26e84d90c3e008c012c319006a00bc0a081a3033d008e40d837f05d6000440d84d900721374019819f028200b4087837f099e187c00f802317960cd40828001099e307c67885d5053e03aa011c81b099e00b420b801f800212d425380d2803719f435b86a10cbe037c35c401780ee04a4462401580060002009c4870d5a2d14101400785f2047404c81e6800b0db41b380e0800300041cc8cb1000a00041cc81d3000e035405584c103862ddc0448136800b00041cc81d3000e035405584c103862ddc04484910b86161403f809102722f3415b807500de005c658804106110006048807f00c603841b481d30922001c26080ab0a92000401e81d3000e266c03b400180c6038417984fb000e074c0e1849100fe1304009800500de000415b83b1002a2ef42a585450b42161428687d316b2125c393401580c6004c00f807e8027018c07082f300fe0da400381d3092202ac03a80bf164a032c1bf8cf3070a009a005c2f9023a006c26d808c800f002c02a807f00ee001c05581d3002612fc25e80e1002e01ba009c03d0922049440080ed0212014a005c01300aa01bc00a800b03a603b425e80ab0049005600a806f0112002c0e980ed092212f405585c50b1601fc0118137056e04e2011c089001603b407082b70002288c0ab837f122a1644243886c802b01bc055800b03a612f4014401380460154224801303a62a7c06480ed01560054000402381c2112402a801304122a7c08b802b03be035c011402b88922f3c0a2402981da012c0658964804b25940254021837e038c563401f81c202241c08369003e01bc0268021056e13442bd8c8701de0bb412d80bd059214ec1a6401f803e0144129857b190e0104588401f803e01840004021800e01fc037804d00a202241b9848f003e01542e1807f0b0a16744ad80bd19ea00f41a28000803f12fc070401781760354059803d00ee049400080fb003e012a003c025002e074c003800b02ea0004222804b00ee007e08580710191001e005820b005602ec03880068037007c0b6866f086e0b6402140138016082c083817500260334088808d014e0084014804f0a86006a014c111019a082c099812b09ca315a010c115024204aa009c00b0166002c105810700260db425f8020804b002c05d40218002012c0e980c112e9006e0c8801f09ca008200bc00b0079004e005803d001602cc025820b020e002c0ba801303a612440318299171a029200ac3af092212fc2e1804b02e60242009c20b0bea0e0c06680110256023405181210135003e08d81048017002c4508025002a0e140008013076210f425e81d3091a02f4066807b001e020c00d82b71359002e0058025002a088c11080130416005c0668111023203c4024806c804b002c00a82230442082c1c78b2100d9005600a838119e50056009820b002a005c066811100ca04cc0108115009e08c40798029006e00ea00bc00100fe018c246839b0295)) (q (ReplayFast.packedGroup 5 0x4002401180020db2007c00112fd003600087b08007005400189b30002000c4bc83271329002e00089788007001c0018077000204a4201801506da21040734003800201dc201800b075e0014003812900d2000a005c00700ee0ebc2018129007e017409e8129080607041828152800f001c03b4009882e00d2003c837000200240038149007a04c401a803107fa01bc4ef8015000a20d403680531975001e000801506da00d4003804100be002c01883fd172a20f4224812f0fc220ec0b586b101ba12fc26089eb089a00ec3f58297054212dc1a38167031e19ba005c8df0013000440e4007800209040008035082e0ff400a806306da007a001c7fd1409000601a80010042005a000c00b0002003c001800d000e002400c802b16be216c000800b001e000c006800702c6082400981d900460c5a007c003001a0004026802f0112005417580248003012c0268011000201440058021000600340038019001e02dc04f806a800300440008c8700d500060008003001a005c01a841700160eec03080150096036c03283fb08b200ca00bc00b006e189c18e40118096005c00880db003600b4137401b8096004400b8c97001e049c05b4011802e0054025804d006a002c18a831d0052004401b829505c6006a00bc04b009a014c028800b0042000c006800700320074007828b008a096c05b808900ee012c02883fd025a01240e88129002e010c2a288951842011a024c12d039e152c2a285970aa207b444a88c5008e26f410a80fe808b002c00a804b009a0c5414a80110abe006a021c077025226f201fc353187500c6027803080770444091403988ce01a2019c2e914590086018800b054a22fa007c04d060d000e03b80030af6004425f8015001e00fc01d803900420d9402d8108801f000c00a8c8704b6003c3e3888f106a00d41fe815b1365003e00180770af60be4008803d001e00cc3dd400f800601dc2bd82f9002200f4007882700670e1c026813100de019a007c00300ee00cc2bd8011073211fc04f8c87024a1824109804d006a015c00740338006027c03b888300e61f82001c06b00e201dc00a803507fa000c44789b3072e0704404815b027609944dc825b1a16010401440038062000c05a80b1011200d403880770066040c01f81c1024a07542a5859707fa0054025804700b6202413985ef00aa010c12d805900820bac022403380ee04941fe803d00921a4c1cb860903ae04c4552400380e201dc001868500e61aea001c07100ee000c0398103006501ce092800b02620c5c17c8137009a00f41c3806795b2329c03380c280e300ec33b801502061f1a02bc04d01fa) (q (ReplayFast.packedGroup 2 0x34007801115462812008c03500ee001c1fe8a0500c619ca007c015000a32ec4d9400d802a002403b8005000e002c006887900c632ec0ca400d800e01dc00584bd001a018c4df400d826200f44ef400b88ce04a403440058012001c005803507fa01dc0948039002a0044154812902d2003c031800c8003) (ReplayFast.packedGroup 1 0x2009c0018007137a005401a83fd00ee002c4da80df12a90006004803500ee0ff400280070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19467 : (runProg 6 (evenMask 217) (s19467,get4 s19467 0) p19467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h28 h30 h44 h56 h64 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u6 := (R u16 (R u8 (R u7 Z336 7) 8) 16)
  have u4 := (R u16 (R u8 (R u7 Z339 7) 8) 16)
  have u24 := (R u16 (R u8 (R u7 Z342 7) 8) 16)
  have u40 := (R u16 (R u8 (R u7 Z343 7) 8) 16)
  have u12 := (R u76 Z546 76)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19467 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1497 u125 125),(R Z6682 u40 40),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2669,(R Z4332 u91 91)⟩,⟨⟨(R u65 Z428 65),(R (R Z5477 u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1797,(R Z6976 u6 6),Z1797,Z1797⟩,(R u121 Z2957 121),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u71 Z751 71),(R (R Z5674 u107 107) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2131 u107 107),(R Z7618 u40 40),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3303 126),(R (R Z5089 u84 84) u91 91)⟩,⟨⟨Z1103,(R (R Z5786 u56 56) u120 120),Z1103,Z1103⟩,(R u126 Z2390 126),Z3715,(R Z5220 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5383 u90 90) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u127 Z1594 127),(R (R Z6808 u4 4) u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2735,Z4564⟩,⟨⟨(R u76 Z481 76),(R Z5523 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1856,Z7182,Z1856,Z1856⟩,(R u57 Z3033 57),(R (R Z5003 u102 102) u107 107)⟩,⟨⟨Z864,Z5703,Z864,Z864⟩,⟨(R u44 Z2196 44),(R Z7756 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3428,(R (R Z5121 u84 84) u114 114)⟩,⟨⟨Z1128,Z5819,Z1128,Z1128⟩,(R Z2501 u108 108),Z3806,(R (R Z5262 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5421 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z1668 1),(R (R Z6876 u4 4) u40 40),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u62 Z2781 62),(R (R Z4664 u56 56) u120 120)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5569 u56 56) u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1919 u102 102),(R Z7383 u40 40),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5728 u102 102),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,Z2295,Z3531,(R Z5153 u84 84)⟩,⟨⟨(R u57 Z1239 57),(R Z5858 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2551 121),Z3868,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5456 u91 91) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1729,(R Z6901 u6 6),Z1729,Z1729⟩,(R u57 Z2938 57),(R Z4913 u84 84)⟩,⟨⟨(R u16 Z653 16),(R (R Z5650 u56 56) u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z2061,Z7572,Z2061,Z2061⟩,(R u127 Z3245 127),(R Z5066 u84 84)⟩,⟨⟨Z1053,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1053,Z1053⟩,(R Z2347 u125 125),Z3615,(R (R Z5181 u84 84) u114 114)⟩,⟨⟨Z1447,(R Z6363 u28 28),Z1447,Z1447⟩,Z2640,(R (R Z4110 u56 56) u120 120),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5365 u90 90) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u126 Z1535 126),(R (R Z6719 u4 4) u6 6),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2680,(R (R Z4346 u91 91) u114 114)⟩,⟨⟨Z440,(R Z5486 u91 91),Z440,Z440⟩,⟨(R Z1816 u107 107),(R (R Z6999 u6 6) u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R u121 Z2964 121) u125 125),(R Z4956 u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z5681 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z2149 44),(R Z7646 u28 28),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3323,(R (R Z5095 u84 84) u91 91)⟩,⟨⟨Z1109,(R Z5794 u107 107),Z1109,Z1109⟩,Z2429,Z3738,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5388 u90 90) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z6832 u4 4) u24 24),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2749,Z4582⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5534 u102 102),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R Z1865 u108 108),(R Z7217 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u127 (R u121 Z3055 121) 127),(R (R (R Z5009 u56 56) u102 102) u120 120)⟩,⟨⟨Z879,(R (R Z5711 u102 102) u114 114),Z879,Z879⟩,⟨(R u44 Z2244 44),Z7776,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3446,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z1165 71),(R (R Z5829 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2505 u80 80) u108 108),Z3830,Z5269⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5432 u91 91) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1692 65),(R Z6888 u6 6),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2807 126),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨Z631,(R (R Z5584 u56 56) u120 120),Z631,Z631⟩,⟨(R Z1949 u6 6),(R Z7491 u28 28),(R Z1949 u6 6),(R Z1949 u6 6)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5042 u114 114)⟩,⟨⟨(R Z966 u84 84),(R Z5734 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2318,Z3566,(R (R (R Z5159 u84 84) u107 107) u114 114)⟩,⟨⟨(R u121 Z1279 121),(R (R Z5869 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2582,Z3876,(R Z5299 u114 114)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1753,(R (R Z6921 u6 6) u24 24),Z1753,Z1753⟩,(R u57 Z2943 57),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨Z696,(R (R Z5657 u102 102) u114 114),Z696,Z696⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z7588 u28 28),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u127 Z3255 127),(R (R (R Z5073 u84 84) u90 90) u91 91)⟩,⟨⟨Z1062,Z5764,Z1062,Z1062⟩,(R u62 Z2356 62),Z3632,(R (R Z5193 u90 90) u91 91)⟩,⟨⟨(R Z1469 u30 30),(R Z6410 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2646,(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z5336 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u126 Z1546 126),(R (R Z6753 u4 4) u24 24),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2700,(R (R Z4412 u56 56) u120 120)⟩,⟨⟨Z460,(R Z5492 u91 91),Z460,Z460⟩,⟨Z1821,(R Z7063 u40 40),Z1821,Z1821⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4960 u91 91) u114 114)⟩,⟨⟨(R u65 Z843 65),(R (R Z5690 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2169,(R Z7673 u40 40),Z2169,Z2169⟩,Z3412,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120)⟩,⟨⟨Z1118,(R Z5800 u107 107),Z1118,Z1118⟩,(R u127 Z2437 127),Z3775,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1641,(R (R Z6842 u4 4) u28 28),Z1641,Z1641⟩,(R Z2766 u125 125),(R (R (R Z4612 u56 56) u107 107) u120 120)⟩,⟨⟨(R u76 Z575 76),Z5544,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1869 u108 108),(R Z7322 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3106,Z5017⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5717 u102 102) u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z2250 44),Z7806,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3506,(R (R (R Z5142 u84 84) u102 102) u114 114)⟩,⟨⟨(R u71 Z1172 71),(R Z5839 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2512 57),Z3841,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R Z5443 u91 91) u102 102),Z290,Z290⟩,⟨(R u65 Z1700 65),(R Z6892 u6 6),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2851 u23 23) u39 39) u63 63),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨Z641,(R (R Z5614 u56 56) u120 120),Z641,Z641⟩,⟨(R u71 Z2012 71),Z7503,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126),(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,Z2332,Z3572,(R Z5168 u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z6022 u4 4),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2613,Z3881,(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5467 u91 91) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6925 u6 6),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u57 Z2947 57),Z4929⟩,⟨⟨(R Z702 u80 80),(R Z5663 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u57 Z2089 57),(R (R Z7592 u28 28) u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R Z3259 u125 125) 127),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z1072,(R (R Z5771 u56 56) u120 120),Z1072,Z1072⟩,(R u62 Z2364 62),Z3644,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨Z1475,(R (R Z6550 u28 28) u40 40),Z1475,Z1475⟩,Z2660,(R Z4274 u90 90),(R (R Z5346 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5376 u90 90) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1582,(R Z6797 u4 4),Z1582,Z1582⟩,(R (R Z2716 u84 84) u114 114),(R Z4528 u102 102)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1848,(R Z7122 u24 24),Z1848,Z1848⟩,(R u57 Z3020 57),Z4971⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2186 u108 108),(R Z7712 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3422,(R (R Z5109 u84 84) u114 114)⟩,⟨⟨Z1124,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1124,Z1124⟩,Z2454,Z3783,(R (R Z5255 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5406 u90 90) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1658 u80 80),(R Z6861 u4 4),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2771 u125 125),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5559,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1908,(R Z7356 u28 28),Z1908,Z1908⟩,(R Z3120 u108 108),(R (R Z5023 u107 107) u114 114)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z2259 44),(R Z7825 u40 40),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3519,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R (R Z5847 u56 56) u120 120),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R u121 Z2544 121),Z3860,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5448 u91 91) u114 114),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1706,(R (R Z6896 u6 6) u40 40),Z1706,Z1706⟩,(R u127 Z2868 127),(R Z4908 u84 84)⟩,⟨⟨Z649,(R (R Z5635 u56 56) u120 120),Z649,Z649⟩,⟨(R u71 Z2019 71),(R Z7519 u24 24),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3207 126),(R Z5060 u84 84)⟩,⟨⟨Z1032,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1032,Z1032⟩,(R Z2342 u125 125),Z3591,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z1363 u28 28),(R Z6214 u40 40),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2623,Z4084,(R (R (R Z5316 u90 90) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5473 u91 91) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1789 u3 3),(R Z6950 u6 6),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u121 Z2952 121),(R (R Z4941 u90 90) u102 102)⟩,⟨⟨(R u71 Z745 71),Z5667,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 Z2117 121),Z7599,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R u126 Z3291 126) 127),(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z1076,(R (R (R Z5776 u56 56) u114 114) u120 120),Z1076,Z1076⟩,(R u126 Z2377 126),Z3675,(R Z5206 u90 90)⟩,⟨⟨Z1487,Z6622,Z1487,Z1487⟩,Z2664,(R Z4294 u90 90),(R (R Z5354 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5361 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1498 u125 125),Z6702,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2670,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1813 u107 107),(R (R Z6986 u6 6) u24 24),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2961 121),(R Z4947 u90 90)⟩,⟨⟨(R u16 Z774 16),(R Z5676 u107 107),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z2136,(R Z7625 u40 40),Z2136,Z2136⟩,(R u126 Z3306 126),(R (R (R Z5091 u84 84) u91 91) u102 102)⟩,⟨⟨Z1105,(R (R Z5790 u107 107) u114 114),Z1105,Z1105⟩,(R u126 Z2393 126),Z3725,Z5231⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u127 Z1595 127),(R Z6812 u4 4),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2740,(R Z4566 u114 114)⟩,⟨⟨Z484,Z5525,Z484,Z484⟩,⟨Z1857,Z7203,Z1857,Z1857⟩,(R u57 Z3034 57),(R Z5005 u102 102)⟩,⟨⟨Z873,(R (R Z5705 u56 56) u120 120),Z873,Z873⟩,⟨(R u44 Z2198 44),(R (R Z7761 u28 28) u40 40),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3430,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z1158 71),(R (R Z5820 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2502 u80 80) u108 108),Z3823,(R Z5264 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5424 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z1672 1),(R Z6884 u6 6),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2789 62),(R Z4674 u114 114)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5573 u114 114),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z1920 u102 102),Z7386,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u62 Z3181 62),(R Z5036 u114 114)⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R (R Z5729 u56 56) u102 102) u120 120),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,Z2310,Z3534,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨⟨(R u57 Z1242 57),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2567,Z3873,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5457 u91 91) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1734,(R Z6918 u6 6),Z1734,Z1734⟩,(R u57 Z2939 57),(R Z4914 u84 84)⟩,⟨⟨Z683,(R Z5653 u102 102),Z683,Z683⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z7578 u24 24) u28 28),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,(R u127 Z3246 127),(R Z5068 u84 84)⟩,⟨⟨Z1054,(R Z5759 u107 107),Z1054,Z1054⟩,Z2348,Z3616,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨Z1459,Z6371,Z1459,Z1459⟩,Z2642,(R (R Z4112 u56 56) u120 120),(R (R Z5329 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5366 u90 90) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u126 Z1536 126),(R (R Z6725 u4 4) u6 6),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2681,(R (R Z4348 u91 91) u114 114)⟩,⟨⟨Z446,(R (R Z5488 u91 91) u114 114),Z446,Z446⟩,⟨(R Z1817 u107 107),(R Z7003 u6 6),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4957 u91 91) u107 107)⟩,⟨⟨(R u1 Z821 1),Z5683,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u44 Z2151 44),Z7661,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3326,(R (R (R Z5096 u84 84) u91 91) u114 114)⟩,⟨⟨Z1112,(R (R Z5796 u107 107) u114 114),Z1112,Z1112⟩,(R u127 Z2430 127),Z3739,(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5390 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1633,(R (R Z6833 u4 4) u24 24),Z1633,Z1633⟩,Z2757,(R Z4592 u107 107)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5536 u102 102) u114 114),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1866 u108 108),Z7232,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3071,(R Z5012 u107 107)⟩,⟨⟨Z882,(R Z5713 u102 102),Z882,Z882⟩,⟨(R u44 Z2245 44),(R Z7782 u40 40),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3472,(R (R Z5138 u84 84) u102 102)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5832 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2506 u80 80) u108 108),Z3833,(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5436 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1694 65),(R Z6889 u6 6),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z632,(R Z5601 u102 102),Z632,Z632⟩,⟨(R (R Z1950 u6 6) u40 40),Z7495,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,(R u126 Z3200 126),(R Z5043 u114 114)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5735 u56 56) u102 102) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,Z2319,Z3568,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩,⟨⟨(R u121 Z1280 121),(R Z5915 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2584,Z3877,(R (R (R Z5300 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5462 u91 91) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z6922 u6 6) u28 28),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R u57 Z2944 57),(R Z4919 u84 84)⟩,⟨⟨(R Z699 u80 80),(R Z5659 u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z7589 u28 28),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,(R u127 Z3256 127),(R (R Z5074 u84 84) u90 90)⟩,⟨⟨Z1064,(R (R Z5765 u56 56) u120 120),Z1064,Z1064⟩,(R u62 Z2358 62),Z3633,(R Z5195 u90 90)⟩,⟨⟨(R Z1470 u30 30),Z6419,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2647,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z5337 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5371 u90 90) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1553,(R Z6758 u4 4),Z1553,Z1553⟩,(R (R Z2713 u114 114) u120 120),(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R Z461 u12 12),(R (R Z5494 u91 91) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u44 Z1826 44),(R Z7097 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4963 u56 56) u91 91) u120 120)⟩,⟨⟨(R u65 Z845 65),Z5691,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2180,(R (R Z7691 u24 24) u28 28),Z2180,Z2180⟩,Z3413,(R (R Z5100 u84 84) u91 91)⟩,⟨⟨Z1119,(R (R Z5803 u107 107) u114 114),Z1119,Z1119⟩,(R u127 Z2441 127),Z3776,Z5251⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5397 u90 90) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1643,(R Z6850 u4 4),Z1643,Z1643⟩,(R Z2767 u125 125),(R Z4614 u107 107)⟩,⟨⟨(R u76 Z580 76),(R Z5545 u114 114),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1870 u108 108),Z7326,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3115,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5718 u102 102) u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u44 Z2253 44),(R Z7810 u40 40),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3509,(R (R Z5144 u84 84) u102 102)⟩,⟨⟨(R u71 Z1174 71),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2518 57),Z3854,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5444 u91 91),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u65 Z1701 65),(R Z6893 u6 6),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 Z2862 127),(R Z4904 u84 84)⟩,⟨⟨Z644,(R (R Z5619 u107 107) u114 114),Z644,Z644⟩,⟨(R u71 Z2013 71),(R (R Z7512 u24 24) u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3204 126),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z5741 u102 102) u114 114),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,Z2334,Z3574,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z1312 u28 28),(R Z6046 u6 6),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2617,(R Z4052 u84 84),Z5308⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5468 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z6926 u6 6),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R u57 Z2948 57),(R Z4931 u114 114)⟩,⟨⟨Z703,Z5664,Z703,Z703⟩,⟨(R u57 Z2095 57),(R Z7594 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R Z3260 u125 125) 127),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z1073,Z5772,Z1073,Z1073⟩,(R u62 Z2365 62),Z3647,(R Z5200 u90 90)⟩,⟨⟨Z1481,(R Z6562 u28 28),Z1481,Z1481⟩,Z2661,(R Z4276 u90 90),(R (R (R Z5349 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5378 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u127 Z1583 127),(R (R Z6801 u4 4) u40 40),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4532 u102 102) u114 114)⟩,⟨⟨Z473,(R Z5504 u91 91),Z473,Z473⟩,⟨Z1850,(R (R Z7123 u24 24) u40 40),Z1850,Z1850⟩,(R u57 Z3021 57),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),(R Z5696 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2187,(R (R Z7718 u24 24) u40 40),Z2187,Z2187⟩,Z3424,(R Z5111 u84 84)⟩,⟨⟨Z1125,(R Z5812 u107 107),Z1125,Z1125⟩,(R u44 (R u16 Z2461 16) 44),Z3784,(R Z5258 u102 102)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5409 u56 56) u90 90) u120 120),Z87,Z87⟩,⟨Z1659,(R (R Z6864 u4 4) u40 40),Z1659,Z1659⟩,Z2772,(R Z4652 u114 114)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z5560 u114 114),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1909,Z7364,Z1909,Z1909⟩,(R Z3123 u108 108),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨Z917,(R (R Z5723 u102 102) u107 107),Z917,Z917⟩,⟨(R u44 Z2263 44),(R Z7826 u40 40),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3521,(R Z5149 u84 84)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5850 u56 56) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,(R u121 Z2547 121),Z3861,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5450 u91 91),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1712,(R Z6898 u6 6),Z1712,Z1712⟩,(R u127 Z2869 127),(R (R Z4910 u84 84) u102 102)⟩,⟨⟨Z650,(R (R (R Z5640 u56 56) u114 114) u120 120),Z650,Z650⟩,⟨(R u71 Z2021 71),(R Z7520 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3208 126),(R (R Z5062 u84 84) u102 102)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5754 u107 107),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R Z2344 u125 125),Z3595,(R Z5176 u84 84)⟩,⟨⟨(R Z1365 u28 28),Z6226,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2630,Z4092,(R (R Z5317 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z5474 u91 91) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6957 u6 6),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u121 Z2953 121),(R Z4942 u90 90)⟩,⟨⟨(R u71 Z746 71),Z5668,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 Z2119 121),Z7606,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R u126 Z3293 126) 127),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R (R (R Z1100 u6 6) u24 24) u30 30),(R Z5777 u114 114),(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,(R u126 Z2380 126),Z3677,(R Z5215 u91 91)⟩,⟨⟨Z1490,(R Z6634 u40 40),Z1490,Z1490⟩,Z2665,(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z5356 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5363 u90 90) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1499 u125 125),(R (R Z6713 u4 4) u6 6),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2674,(R Z4340 u91 91)⟩,⟨⟨(R u65 Z431 65),(R (R Z5479 u91 91) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1814,(R (R Z6993 u6 6) u28 28),Z1814,Z1814⟩,(R u121 Z2962 121),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R u16 (R (R Z781 u12 12) u15 15) 16),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u16 (R (R Z781 u12 12) u15 15) 16),(R u16 (R (R Z781 u12 12) u15 15) 16)⟩,⟨Z2145,(R Z7626 u40 40),Z2145,Z2145⟩,Z3319,(R (R Z5092 u84 84) u91 91)⟩,⟨⟨Z1106,(R Z5792 u107 107),Z1106,Z1106⟩,Z2401,Z3733,Z5237⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5386 u90 90) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1600 u91 91),(R Z6823 u4 4),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2741,Z4570⟩,⟨⟨(R Z491 u90 90),(R (R Z5529 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1860,(R Z7204 u24 24),Z1860,Z1860⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z5006 u102 102) u114 114)⟩,⟨⟨Z875,(R Z5709 u102 102),Z875,Z875⟩,⟨Z2207,Z7770,Z2207,Z2207⟩,Z3441,(R Z5125 u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z5824 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2503 u80 80) u108 108),Z3824,(R (R (R Z5265 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5425 u91 91) u114 114),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u1 Z1678 1),(R Z6885 u6 6),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u62 Z2790 62),(R (R (R Z4682 u56 56) u114 114) u120 120)⟩,⟨⟨Z628,(R (R (R Z5574 u56 56) u114 114) u120 120),Z628,Z628⟩,⟨(R Z1921 u102 102),Z7489,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u62 Z3182 62),Z5038⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5730 u102 102),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,Z2313,Z3563,(R Z5155 u84 84)⟩,⟨⟨(R u57 Z1245 57),(R (R Z5863 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2576,Z3874,Z5294⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R (R Z5458 u91 91) u102 102) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1736,(R Z6919 u6 6),Z1736,Z1736⟩,(R u57 Z2941 57),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨Z687,(R (R Z5654 u102 102) u107 107),Z687,Z687⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z7581 u24 24),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,(R u127 Z3247 127),(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨Z1056,Z5761,Z1056,Z1056⟩,(R u62 Z2351 62),Z3619,(R (R (R Z5187 u56 56) u84 84) u120 120)⟩,⟨⟨Z1461,(R Z6382 u40 40),Z1461,Z1461⟩,Z2644,(R Z4150 u84 84),(R Z5330 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5367 u90 90) u102 102) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u126 Z1541 126),(R (R Z6737 u4 4) u24 24),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2682,(R (R (R Z4358 u56 56) u91 91) u120 120)⟩,⟨⟨Z450,(R Z5489 u91 91),Z450,Z450⟩,⟨Z1818,Z7047,Z1818,Z1818⟩,(R u62 (R u57 Z2970 57) 62),(R Z4958 u91 91)⟩,⟨⟨(R u1 Z823 1),(R (R Z5684 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2161,Z7665,Z2161,Z2161⟩,Z3327,(R (R Z5097 u84 84) u91 91)⟩,⟨⟨Z1114,(R Z5798 u107 107),Z1114,Z1114⟩,Z2431,Z3756,(R Z5247 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5391 u90 90) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1634,(R (R (R Z6834 u4 4) u24 24) u40 40),Z1634,Z1634⟩,Z2758,(R (R Z4600 u107 107) u114 114)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z5539 u56 56) u102 102) u120 120),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1867,(R Z7251 u28 28),Z1867,Z1867⟩,(R u44 Z3079 44),Z5014⟩,⟨⟨Z887,(R (R (R Z5714 u56 56) u102 102) u120 120),Z887,Z887⟩,⟨(R u44 Z2247 44),(R Z7798 u40 40),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3491,(R (R Z5140 u84 84) u102 102)⟩,⟨⟨(R u71 Z1169 71),Z5833,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2507,Z3835,Z5272⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1695 65),(R (R Z6890 u6 6) u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2825,(R (R Z4712 u56 56) u120 120)⟩,⟨⟨Z635,(R (R (R Z5605 u56 56) u102 102) u120 120),Z635,Z635⟩,⟨(R u71 Z2007 71),(R Z7496 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3201 126),(R (R (R Z5044 u56 56) u114 114) u120 120)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5736 u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2320,Z3569,(R Z5165 u84 84)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),Z5947,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2585,Z3878,(R Z5301 u114 114)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5465 u91 91),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1760 u102 102),(R Z6923 u6 6),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2945 57),(R Z4921 u90 90)⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5660 u56 56) u102 102) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z2083,(R Z7590 u28 28),Z2083,Z2083⟩,(R u127 Z3257 127),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z1067,Z5766,Z1067,Z1067⟩,(R u62 Z2360 62),Z3641,(R (R Z5197 u90 90) u102 102)⟩,⟨⟨(R Z1472 u30 30),(R (R Z6494 u24 24) u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2649,(R (R Z4244 u56 56) u120 120),(R (R Z5341 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5373 u90 90) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1554,(R Z6773 u4 4),Z1554,Z1554⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4516 u102 102)⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u44 Z1832 44),Z7101,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4964 u91 91)⟩,⟨⟨(R u65 Z847 65),(R Z5693 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2183 u108 108),(R (R Z7695 u24 24) u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3415,(R Z5102 u84 84)⟩,⟨⟨Z1121,(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),Z1121,Z1121⟩,(R u127 Z2443 127),Z3778,(R Z5252 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1655 u80 80),(R Z6856 u4 4),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2769 u125 125),Z4636⟩,⟨⟨(R u76 Z586 76),(R (R Z5548 u56 56) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1871,Z7337,Z1871,Z1871⟩,(R Z3118 u108 108),(R Z5021 u107 107)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5719 u102 102) u107 107) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z2254 44),Z7815,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3512,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120)⟩,⟨⟨(R u71 Z1175 71),(R (R Z5844 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2521 57),Z3858,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5445 u91 91) u107 107),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u65 Z1703 65),(R Z6894 u6 6),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 Z2865 127),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z646,(R (R (R Z5622 u56 56) u107 107) u120 120),Z646,Z646⟩,⟨(R u71 Z2016 71),(R Z7515 u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3205 126),(R (R Z5058 u84 84) u91 91)⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z5744 u56 56) u102 102) u120 120),(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,Z2336,Z3575,(R (R Z5172 u84 84) u114 114)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z6047 u6 6),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2619,(R Z4060 u90 90),(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z6927 u6 6) u40 40),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u121 Z2949 121),Z4933⟩,⟨⟨(R Z704 u80 80),Z5665,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z2105,(R Z7595 u28 28),Z2105,Z2105⟩,(R u127 (R Z3261 u125 125) 127),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z1074,(R Z5774 u114 114),Z1074,Z1074⟩,(R u62 Z2367 62),Z3649,(R Z5201 u90 90)⟩,⟨⟨Z1484,(R Z6563 u28 28),Z1484,Z1484⟩,Z2662,(R Z4284 u90 90),(R (R Z5352 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u127 Z1588 127),(R Z6804 u4 4),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z4542 u56 56) u102 102) u120 120)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1851,(R Z7131 u28 28),Z1851,Z1851⟩,(R u57 Z3022 57),Z4992⟩,⟨⟨(R u65 Z854 65),(R (R Z5699 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2188 u108 108),(R Z7735 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3425,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩,⟨⟨Z1126,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1126,Z1126⟩,Z2482,Z3801,(R (R Z5259 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z1663 1),(R Z6867 u4 4),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2777 62),Z4660⟩,⟨⟨Z599,Z5562,Z599,Z599⟩,⟨Z1911,Z7371,Z1911,Z1911⟩,(R u62 (R u57 Z3129 57) 62),(R Z5030 u114 114)⟩,⟨⟨Z926,(R Z5725 u102 102),Z926,Z926⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7848 u40 40),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3522,(R Z5150 u84 84)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z5854 u56 56) u114 114) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,(R u121 Z2548 121),Z3864,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1724,(R Z6899 u6 6),Z1724,Z1724⟩,(R Z2874 u120 120),(R Z4911 u84 84)⟩,⟨⟨Z651,(R (R Z5644 u56 56) u120 120),Z651,Z651⟩,⟨(R u71 Z2022 71),(R Z7529 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3209 126),(R Z5063 u84 84)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z5755 u107 107) u114 114),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,(R Z2345 u125 125),Z3596,(R (R Z5179 u84 84) u114 114)⟩,⟨⟨(R u76 Z1439 76),Z6286,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2632,(R Z4100 u114 114),(R (R (R Z5318 u90 90) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1792,(R (R Z6961 u6 6) u28 28),Z1792,Z1792⟩,(R u121 Z2955 121),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R Z5669 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u121 Z2126 121),Z7612,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u126 Z3294 126) 127),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R Z1101 u6 6) u30 30),(R (R Z5780 u56 56) u120 120),(R (R Z1101 u6 6) u30 30),(R (R Z1101 u6 6) u30 30)⟩,(R u126 Z2384 126),Z3703,(R (R Z5216 u91 91) u114 114)⟩,⟨⟨(R Z1495 u125 125),Z6646,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2666,(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z5357 u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1530 126),(R (R Z6717 u4 4) u6 6),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2675,(R Z4344 u91 91)⟩,⟨⟨Z436,(R (R (R Z5485 u56 56) u91 91) u120 120),Z436,Z436⟩,⟨(R Z1815 u107 107),(R (R Z6995 u6 6) u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2963 121),(R (R Z4955 u91 91) u102 102)⟩,⟨⟨Z811,(R Z5678 u107 107),Z811,Z811⟩,⟨(R u44 Z2147 44),(R Z7637 u24 24),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3321,(R (R (R Z5093 u84 84) u91 91) u107 107)⟩,⟨⟨Z1107,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1107,Z1107⟩,Z2402,Z3737,Z5240⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1606,(R (R Z6831 u4 4) u24 24),Z1606,Z1606⟩,Z2744,Z4576⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5530,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1863,(R Z7216 u24 24),Z1863,Z1863⟩,(R u121 Z3046 121),(R Z5008 u102 102)⟩,⟨⟨Z877,(R Z5710 u102 102),Z877,Z877⟩,⟨(R u44 Z2243 44),Z7774,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3445,(R (R Z5132 u84 84) u114 114)⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2504 u80 80),Z3825,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u65 Z1689 65),(R Z6887 u6 6),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2792 62),(R (R (R Z4684 u56 56) u114 114) u120 120)⟩,⟨⟨Z629,(R (R Z5581 u56 56) u120 120),Z629,Z629⟩,⟨(R Z1945 u40 40),(R Z7490 u24 24),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u62 Z3191 62),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5732 u102 102) u114 114),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2316,Z3564,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5866 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2581,Z3875,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5460 u91 91) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1740,(R Z6920 u6 6),Z1740,Z1740⟩,(R u57 Z2942 57),(R Z4917 u84 84)⟩,⟨⟨Z695,(R Z5655 u102 102),Z695,Z695⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z7582 u24 24),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,(R u127 Z3254 127),(R Z5071 u84 84)⟩,⟨⟨Z1058,(R Z5762 u114 114),Z1058,Z1058⟩,(R u62 Z2354 62),Z3620,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨⟨Z1464,Z6394,Z1464,Z1464⟩,Z2645,(R Z4160 u84 84),(R Z5332 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5368 u90 90) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u126 Z1542 126),(R Z6742 u4 4),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2686,(R (R (R Z4360 u56 56) u91 91) u120 120)⟩,⟨⟨Z459,(R (R (R Z5491 u56 56) u91 91) u120 120),Z459,Z459⟩,⟨(R u44 Z1820 44),Z7062,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4959 u91 91)⟩,⟨⟨(R u65 Z840 65),Z5689,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2167,Z7667,Z2167,Z2167⟩,Z3333,(R (R Z5098 u84 84) u91 91)⟩,⟨⟨Z1115,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1115,Z1115⟩,(R u127 Z2435 127),Z3763,Z5248⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5393 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1637,(R (R Z6837 u4 4) u24 24),Z1637,Z1637⟩,Z2761,(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨(R u76 Z574 76),Z5543,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1868 u108 108),Z7314,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z3093 u28 28) u64 64),(R Z5015 u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5715 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z2248 44),Z7801,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3505,(R (R Z5141 u84 84) u102 102)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5835 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2509 57),Z3837,Z5273⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5441 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1698 65),(R (R Z6891 u6 6) u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R Z4722 u56 56) u120 120)⟩,⟨⟨Z637,(R Z5611 u114 114),Z637,Z637⟩,⟨(R u71 Z2010 71),Z7499,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3202 126),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z974,(R (R Z5739 u102 102) u114 114),Z974,Z974⟩,Z2323,Z3570,(R (R Z5166 u84 84) u114 114)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z5986 u4 4) u24 24),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2586,Z3879,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5466 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6924 u6 6),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R u57 Z2946 57),(R Z4926 u102 102)⟩,⟨⟨(R Z701 u80 80),(R Z5661 u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u57 Z2086 57),(R Z7591 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R Z3258 u125 125) 127),(R (R (R Z5077 u84 84) u90 90) u102 102)⟩,⟨⟨Z1070,Z5770,Z1070,Z1070⟩,(R u62 Z2362 62),Z3642,(R Z5198 u90 90)⟩,⟨⟨Z1474,(R Z6546 u28 28),Z1474,Z1474⟩,Z2657,(R (R Z4254 u90 90) u91 91),(R Z5342 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5374 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1581,(R (R Z6795 u4 4) u24 24),Z1581,Z1581⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4524 u102 102)⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1847,Z7112,Z1847,Z1847⟩,Z3018,(R Z4968 u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z5694 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2185 u108 108),(R Z7706 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3417,(R Z5105 u84 84)⟩,⟨⟨Z1123,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1123,Z1123⟩,(R Z2449 u107 107),Z3780,Z5254⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1656 u80 80),(R (R Z6858 u4 4) u40 40),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2770 u125 125),(R (R Z4638 u56 56) u120 120)⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R (R Z5553 u107 107) u114 114),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1879,(R Z7347 u24 24),Z1879,Z1879⟩,Z3119,(R Z5022 u107 107)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5721 u102 102) u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u44 Z2256 44),Z7817,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3515,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨Z1210,Z5845,Z1210,Z1210⟩,(R u57 Z2522 57),Z3859,(R (R Z5279 u107 107) u114 114)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z5447 u91 91),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u65 Z1704 65),(R Z6895 u6 6),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z2866 127),(R (R Z4906 u84 84) u91 91)⟩,⟨⟨Z647,Z5633,Z647,Z647⟩,⟨(R u71 Z2018 71),(R (R Z7517 u24 24) u40 40),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3206 126),(R Z5059 u84 84)⟩,⟨⟨Z1023,(R (R (R Z5747 u56 56) u102 102) u120 120),Z1023,Z1023⟩,Z2339,Z3589,(R Z5174 u84 84)⟩,⟨⟨Z1358,Z6162,Z1358,Z1358⟩,Z2620,(R Z4064 u91 91),(R (R Z5313 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5471 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6947 u6 6),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u121 Z2951 121),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z5666 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u121 Z2115 121),(R Z7596 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R Z3263 u125 125) 127),(R (R (R Z5082 u84 84) u90 90) u114 114)⟩,⟨⟨Z1075,(R Z5775 u114 114),Z1075,Z1075⟩,(R u62 Z2368 62),Z3651,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨Z1485,(R Z6610 u40 40),Z1485,Z1485⟩,Z2663,(R Z4288 u90 90),(R Z5353 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5380 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u127 Z1589 127),(R (R Z6807 u4 4) u24 24),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2719,(R Z4556 u107 107)⟩,⟨⟨(R u76 Z479 76),Z5522,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1854,Z7139,Z1854,Z1854⟩,(R u57 Z3032 57),(R (R Z4999 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R Z5702 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z2194 44),(R (R Z7754 u28 28) u40 40),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3427,(R Z5117 u84 84)⟩,⟨⟨Z1127,(R Z5817 u114 114),Z1127,Z1127⟩,Z2488,Z3805,(R Z5260 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z1666 1),(R Z6871 u4 4),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2780 62),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨Z609,(R Z5566 u114 114),Z609,Z609⟩,⟨Z1914,Z7375,Z1914,Z1914⟩,(R u62 (R u57 Z3130 57) 62),Z5032⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5726 u102 102) u114 114),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,(R u44 (R Z2267 u12 12) 44),Z3528,(R (R Z5151 u84 84) u114 114)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5857 u56 56) u114 114) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,(R u121 Z2550 121),Z3866,Z5288⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5454 u91 91) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1726,(R Z6900 u6 6),Z1726,Z1726⟩,(R u57 Z2935 57),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z652,(R (R Z5647 u56 56) u120 120),Z652,Z652⟩,⟨(R u71 Z2023 71),(R Z7568 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R Z3210 u125 125) 126),(R Z5065 u84 84)⟩,⟨⟨Z1051,(R Z5757 u107 107),Z1051,Z1051⟩,(R Z2346 u125 125),Z3613,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6359 u24 24),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2635,Z4108,(R (R (R Z5321 u90 90) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z5476 u91 91) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1794,(R Z6965 u6 6),Z1794,Z1794⟩,(R u121 Z2956 121),(R Z4945 u90 90)⟩,⟨⟨(R u71 Z749 71),Z5670,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 Z2128 121),(R Z7613 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3302 126),(R (R Z5088 u84 84) u91 91)⟩,⟨⟨(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R Z5783 u56 56) u120 120),(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,(R u126 Z2386 126),Z3713,(R (R (R Z5219 u56 56) u91 91) u120 120)⟩,⟨⟨(R Z1496 u125 125),Z6666,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2668,(R Z4330 u91 91),(R Z5359 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19467 ok19467)
