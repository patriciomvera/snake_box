import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s16408 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 114358605537292) (lf 90117) (lf 90117)) (lf 1035927981531652230) (lf 6241869853) (lf 100064618266635)) (node (node (lf 614411) (lf 936833394283855884) (lf 614411) (lf 614411)) (lf 16040452263) (lf 129757540335786) (lf 85767007567900)) (node (node (lf 29139004465157) (lf 1044943975268007958) (lf 29139004465157) (lf 29139004465157)) (lf 12685107373) (lf 3318163) (lf 6443073576)) (node (node (lf 6375858207) (lf 999903583229689918) (lf 6375858207) (lf 6375858207)) (lf 98531217785703672605851654) (lf 3359035) (lf 12214435894))) (node (node (node (lf 1204359) (lf 936831194992132104) (lf 1204359) (lf 1204359)) (lf 12550758563) (lf 6913040483) (lf 9060319272)) (node (node (lf 253963) (lf 936856484028383244) (lf 253963) (lf 253963)) (lf 1466419) (lf 24696963180) (lf 8043618171436002656284)) (node (node (lf 12416376969) (lf 936839992695898144) (lf 12416376969) (lf 12416376969)) (lf 105015911309471) (lf 3260687) (lf 94563100688428)) (node (node (lf 10805829789) (lf 127557309087814) (lf 10805829789) (lf 10805829789)) (lf 12249124504285601153036) (lf 3424585) (lf 12482953274))) (node (node (node (lf 2483200005) (lf 936857583271591944) (lf 2483200005) (lf 2483200005)) (lf 103915460059277) (lf 128108474179749) (lf 1026915282369413164)) (node (node (lf 1695903) (lf 936833394820726804) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 1728691) (lf 125354795368476)) (node (node (lf 102814874558611) (lf 1071971071261786144) (lf 102814874558611) (lf 102814874558611)) (lf 141300197744825) (lf 3293467) (lf 11543429164)) (node (lf 15235063971) (lf 14966972615) (lf 3391845) (lf 622664))) (node (node (node (lf 581639) (lf 7453151215494289850380) (lf 581639) (lf 581639)) (lf 4228259887) (lf 128108608413863) (lf 9328918604)) (node (node (lf 11879587985) (lf 1071971070456479764) (lf 11879587985) (lf 11879587985)) (lf 12953526455) (lf 1007707) (lf 8053489704)) (node (node (lf 10478164980977407000588) (lf 936856485773213734) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 13624713411) (lf 3195179) (lf 8053768244)) (node (lf 1026915284114751620) (lf 1613973) (lf 3449251) (lf 15301640278)))) (node (node (node (node (lf 155659) (lf 114360618803242) (lf 155659) (lf 155659)) (lf 26940786663433) (lf 1826911) (lf 9060679691)) (node (node (lf 1663115) (lf 936836692818788364) (lf 1663115) (lf 1663115)) (lf 3288703017) (lf 892973) (lf 774704902915325980)) (node (node (lf 10537312403) (lf 828750302701420570) (lf 10537312403) (lf 10537312403)) (lf 12684992669) (lf 3178761) (lf 125351037157416)) (node (node (lf 12819095707) (lf 127556637884486) (lf 12819095707) (lf 12819095707)) (lf 126457193447558) (lf 3277119) (lf 1035927976699232310))) (node (node (node (lf 1335435) (lf 1044925282630533128) (lf 1335435) (lf 1335435)) (lf 26941055131661) (lf 15369789603) (lf 9060483112)) (node (node (lf 1187979) (lf 999913475881549836) (lf 1187979) (lf 1187979)) (lf 3959873587) (lf 1007735) (lf 8043645193033766928412)) (node (node (lf 1515669) (lf 7305703374689027883040) (lf 1515669) (lf 1515669)) (lf 864796144030826654) (lf 3195157) (lf 819749696624312364)) (node (lf 12953329821) (lf 6375989323) (lf 3391821) (lf 126456320278586))) (node (node (node (lf 11074084997) (lf 127557308579848) (lf 11074084997) (lf 11074084997)) (lf 130304007577741) (lf 1062975421309026468) (lf 425991)) (node (node (lf 1140957193) (lf 936836693355659284) (lf 1140957193) (lf 1140957193)) (lf 105015777091751) (lf 958517) (lf 981879282806915112)) (node (node (lf 120409073868947) (lf 828759099465662500) (lf 120409073868947) (lf 120409073868947)) (lf 106115557105825) (lf 3211553) (lf 125355869110316)) (node (lf 8338730055520019054755) (lf 14027440272) (lf 3539301) (lf 15301640264))) (node (node (node (lf 1630343) (lf 8781316788803793485836) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 9076870068535266394278) (lf 119856096346202)) (node (node (lf 1204243) (lf 1044923084546768918) (lf 1204243) (lf 1204243)) (lf 11585104751532957909034) (lf 893021) (lf 12214255656)) (node (node (lf 846763051944411276) (lf 7305703380186586021930) (lf 846763051944411276) (lf 846763051944411276)) (lf 14161600707) (lf 3391789) (lf 786484)) (node (lf 30239724216359) (lf 1794139) (lf 3187075) (lf 14630518874)))) (node (node (node (node (lf 548883) (lf 122059750334558) (lf 548883) (lf 548883)) (lf 1400875) (lf 14967062686) (lf 85771235721244)) (node (node (lf 81000833945388945089052676) (lf 936839991353720844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 106114751783085) (lf 1941733) (lf 85767007666204)) (node (node (lf 10256632915856606773254) (lf 6272631660065350516762) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 96111964126363120197550110) (lf 3293449) (lf 125351037239336)) (node (node (lf 1318945) (lf 130855843856494) (lf 1318945) (lf 1318945)) (lf 180324806459400) (lf 3440961) (lf 12214796342))) (node (node (node (lf 1597603) (lf 936842190108573704) (lf 1597603) (lf 1597603)) (lf 11068532859376786292748) (lf 1859747) (lf 819749693805658123)) (node (node (lf 1695889) (lf 5682272796012252938260) (lf 1695889) (lf 1695889)) (lf 12550824099) (lf 1007667) (lf 85767678951452)) (node (node (lf 1515657) (lf 7305766425083811184672) (lf 1515657) (lf 1515657)) (lf 175926223028272) (lf 3211543) (lf 8412580083304722071596)) (node (lf 1335331) (lf 7449862223) (lf 3359067) (lf 12885606464))) (node (node (node (lf 13221601413) (lf 6051198665889813790732) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488486564) (lf 13208400242012121219142) (lf 100060658843659)) (node (node (lf 3288473609) (lf 7010555462912068419604) (lf 3288473609) (lf 3288473609)) (lf 105015642742935) (lf 8121147447) (lf 11543085096)) (node (node (lf 8043618171440365453450) (lf 127555698196516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 141300197630113) (lf 3309861) (lf 12482723892)) (node (lf 55528894308389) (lf 1728595) (lf 3408241) (lf 125351037239372))) (node (node (node (lf 9740205138888510980100) (lf 936831195260567564) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702699) (lf 9076870067985174806694) (lf 125351037239307)) (node (node (lf 12013707411) (lf 936845489583030294) (lf 12013707411) (lf 12013707411)) (lf 103916399583387) (lf 1941693) (lf 12482723880)) (node (node (lf 2214846487) (lf 1071957878195994672) (lf 2214846487) (lf 2214846487)) (lf 55530505183301) (lf 3178801) (lf 837769591349788726)) (node (lf 88858040197222780681601030) (lf 104576584816600607743361050) (lf 3416479) (lf 15301640288)))) (node (node (node (node (lf 1138821) (lf 936825697433911304) (lf 1138821) (lf 1138821)) (lf 11611234467) (lf 193520556818524) (lf 9328558120)) (node (node (lf 6346382602072256233604) (lf 7010555458514021908492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 97318457409680) (lf 1648378493358686254) (lf 8043600157037493141532)) (node (node (lf 10671546515) (lf 936857584479551514) (lf 10671546515) (lf 10671546515)) (lf 106115691405487) (lf 3293453) (lf 15301640232)) (node (node (lf 53330676293649) (lf 127557309022270) (lf 53330676293649) (lf 53330676293649)) (lf 14698504387) (lf 3211591) (lf 981886979388571706))) (node (node (node (lf 1409359877) (lf 855785093397463048) (lf 1409359877) (lf 1409359877)) (lf 103915728511147) (lf 13134604253569890156580) (lf 94567328743468)) (node (node (lf 1302663) (lf 6125012668180596998164) (lf 1302663) (lf 1302663)) (lf 1387172460461703188) (lf 2023635) (lf 119857237147676)) (node (node (lf 85232590831888008332066826) (lf 936857584882204704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115691421873) (lf 3162395) (lf 981879282807177260)) (node (lf 3422871587) (lf 16040730831) (lf 3408225) (lf 125357211287616))) (node (node (node (lf 1105927) (lf 828743704692031500) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 135805726957799) (lf 9328754760)) (node (node (lf 11879456909) (lf 936856484565254164) (lf 11879456909) (lf 11879456909)) (lf 9076653869361651925142) (lf 206716307161204) (lf 5100699688)) (node (node (lf 18143888236557) (lf 936845490656772134) (lf 18143888236557) (lf 18143888236557)) (lf 9445602264933327044768) (lf 3260711) (lf 119852807847988)) (node (lf 125905692565637) (lf 1728659) (lf 3252619) (lf 983116))) (node (node (node (lf 1138699) (lf 6493947545257412608012) (lf 1138699) (lf 1138699)) (lf 11745452199) (lf 16040681643) (lf 1138808)) (node (node (lf 12013756563) (lf 114361558548502) (lf 12013756563) (lf 12013756563)) (lf 855787295844155546) (lf 3187075) (lf 105561169854504)) (node (node (lf 4228112411) (lf 1044943977012838448) (lf 4228112411) (lf 4228112411)) (lf 47833655337027) (lf 3473717) (lf 100060658991158)) (node (lf 127005875298467) (lf 122060489179290) (lf 3539325) (lf 114358337101832))))) (node (node (node (node (node (lf 155653) (lf 114359276625942) (lf 155653) (lf 155653)) (lf 8486322024707295297670) (lf 6510321741) (lf 102263641554955)) (node (node (lf 1155211) (lf 828750301761896460) (lf 1155211) (lf 1155211)) (lf 16040583343) (lf 130857051963562) (lf 85768349745180)) (node (node (lf 1243008891726479364) (lf 127557308694550) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12685107357) (lf 3449251) (lf 125351037075496)) (node (node (lf 10805829787) (lf 1071961177267748926) (lf 10805829787) (lf 10805829787)) (lf 98531217821735768159698950) (lf 3391803) (lf 100062001283126))) (node (node (node (lf 1335431) (lf 936833394015420424) (lf 1335431) (lf 1335431)) (lf 6862972516324592599178) (lf 15504023779) (lf 5100601355)) (node (node (lf 385055) (lf 936857583540027404) (lf 385055) (lf 385055)) (lf 3691421747) (lf 202317522370608) (lf 837755299040804892)) (node (node (lf 1237129) (lf 7305676353091263610912) (lf 1237129) (lf 1237129)) (lf 7084410014100092207262) (lf 3293455) (lf 94566053478444)) (node (node (lf 106113677910173) (lf 127558248693854) (lf 106113677910173) (lf 106113677910173)) (lf 12249124504285601103884) (lf 3457353) (lf 119859250413626))) (node (node (node (lf 4630683653) (lf 1044943974328483848) (lf 4630683653) (lf 4630683653)) (lf 130303739125901) (lf 130307497435301) (lf 102263909990452)) (node (node (lf 1695919) (lf 828750302298767380) (lf 1695919) (lf 1695919)) (lf 11437512784544503578662) (lf 135255098540210) (lf 10469965852)) (node (node (lf 120407060603027) (lf 828753601907441700) (lf 120407060603027) (lf 120407060603027)) (lf 141300197744817) (lf 3440925) (lf 119858310889516)) (node (lf 11476983971) (lf 16040714439) (lf 3424613) (lf 704584))) (node (node (node (lf 1122439) (lf 936830095748923404) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 131407143526567) (lf 125351037075467)) (node (node (lf 14027071633) (lf 5903651740395191353366) (lf 14027071633) (lf 14027071633)) (lf 12886417590) (lf 1007675) (lf 426024)) (node (node (lf 86322065875085) (lf 936857585284857894) (lf 86322065875085) (lf 86322065875085)) (lf 14161584323) (lf 3244331) (lf 704564)) (node (lf 125355869642884) (lf 14094467220) (lf 3473785) (lf 15435874390)))) (node (node (node (node (lf 286731) (lf 101166881923120) (lf 286731) (lf 286731)) (lf 26940786647049) (lf 53332690034775) (lf 774704907143184412)) (node (node (lf 1155085) (lf 6493992581253686394892) (lf 1155085) (lf 1155085)) (lf 4362477613) (lf 7315693645) (lf 8043555121041219354652)) (node (node (lf 1286293) (lf 7010483408616565243930) (lf 1286293) (lf 1286293)) (lf 864795044787617948) (lf 3211529) (lf 704552)) (node (node (lf 14966579355) (lf 114362766786634) (lf 14966579355) (lf 14966579355)) (lf 126457663250566) (lf 3309887) (lf 12214599734))) (node (node (node (lf 1597579) (lf 828753600028393480) (lf 1597579) (lf 1597579)) (lf 24741897609229) (lf 1892579) (lf 9328918568)) (node (node (lf 1187975) (lf 127557308612620) (lf 1187975) (lf 1187975)) (lf 12550856883) (lf 974947) (lf 105563585773596)) (node (node (lf 12416458889) (lf 891813892027105312) (lf 12416458889) (lf 12416458889)) (lf 860289795624386718) (lf 3227925) (lf 837764093791649836)) (node (lf 106113677893777) (lf 7449731147) (lf 3457357) (lf 12483231802))) (node (node (node (lf 13221568645) (lf 5534689831825006821388) (lf 13221568645) (lf 13221568645)) (lf 103915460010125) (lf 1062977070777794724) (lf 425995)) (node (node (lf 2214731789) (lf 936838892378947604) (lf 2214731789) (lf 2214731789)) (lf 101717107859607) (lf 2023543) (lf 94564442800168)) (node (node (lf 6862900449933387776138) (lf 936845490522554404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288670369) (lf 3244321) (lf 11543707692)) (node (lf 1351717) (lf 14027440272) (lf 3457383) (lf 983112))) (node (node (node (lf 1122313) (lf 5682272791614206427148) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 8781695141208057757862) (lf 1026940568519524363)) (node (node (lf 1543675923) (lf 936838892513165334) (lf 1543675923) (lf 1543675923)) (lf 11585104751532957909018) (lf 1711434936395595868) (lf 102259682132008)) (node (node (lf 846764701413179532) (lf 936857585553293354) (lf 846764701413179532) (lf 846764701413179532)) (lf 15235342531) (lf 3440941) (lf 125352379449396)) (node (lf 56628003282983) (lf 52232909840411) (lf 3219847) (lf 125358956118106)))) (node (node (node (node (lf 548899) (lf 15570960507) (lf 548899) (lf 548899)) (lf 90067113590792198824411146) (lf 122610177917086) (lf 981870490002604060)) (node (node (lf 81000834017446539126980612) (lf 1044926382410612748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106114751766673) (lf 1941677) (lf 85768349843484)) (node (node (lf 10256777031044682629126) (lf 6493992588950267789338) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11732417495893667069982) (lf 3178765) (lf 8053850152)) (node (node (lf 53328528793629) (lf 127558248497246) (lf 53328528793629) (lf 53328528793629)) (lf 1663051) (lf 3522881) (lf 864793387868880954))) (node (node (node (lf 7158066364012550996100) (lf 828759097586614280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11068532857727317475340) (lf 1876069) (lf 819749699509993516)) (node (node (lf 1302667) (lf 5903633724897170210836) (lf 1302667) (lf 1302667)) (lf 12550824083) (lf 811059) (lf 1026906483658948636)) (node (node (lf 828750302433935496) (lf 936853186835628064) (lf 828750302433935496) (lf 828750302433935496)) (lf 175926223028256) (lf 3227927) (lf 864785694508711980)) (node (lf 2617548835) (lf 14027448523) (lf 3391835) (lf 119859653066816))) (node (node (node (lf 11074183301) (lf 6124985642184786214924) (lf 11074183301) (lf 11074183301)) (lf 8707655931444491223180) (lf 131407277777123) (lf 981884783653765174)) (node (node (lf 3288604689) (lf 7231916391796985692180) (lf 3288604689) (lf 3288604689)) (lf 135801968320663) (lf 7986798679) (lf 100059182432296)) (node (node (lf 8043618172539877081226) (lf 936857585150640164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 7121298999747529801888) (lf 3162407) (lf 12885426228)) (node (lf 55528894341157) (lf 6107619411) (lf 3441009) (lf 8053850188))) (node (node (node (lf 79791760605864921497911300) (lf 6051225687487578062860) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702695) (lf 15638249700) (lf 15301640203)) (node (node (lf 10403111059) (lf 8781442895090918227990) (lf 10403111059) (lf 10403111059)) (lf 105015911211163) (lf 17181802684) (lf 981890277923356712)) (node (node (lf 4228128799) (lf 7305766433879904206896) (lf 4228128799) (lf 4228128799)) (lf 15369543875) (lf 3309873) (lf 837769592691966006)) (node (lf 88859811084653856798556166) (lf 122610245001371) (lf 3441021) (lf 983136)))) (node (node (node (node (lf 1204357) (lf 936830095480487944) (lf 1204357) (lf 1204357)) (lf 12550774955) (lf 1585320401457348640) (lf 100059182333959)) (node (node (lf 702640716170477700) (lf 855785093665898508) (lf 702640716170477700) (lf 702640716170477700)) (lf 864788446912544912) (lf 16040911055) (lf 819740900531290140)) (node (node (lf 819742003734659206) (lf 7305649331493499338784) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115691405471) (lf 3162383) (lf 126451891093544)) (node (node (lf 10625612834976808796176) (lf 999913479639646276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 981897982089117834) (lf 3227975) (lf 102261024456762))) (node (node (node (lf 2483101701) (lf 114361558433800) (lf 2483101701) (lf 2483101701)) (lf 97318390292621) (lf 13134604257418382180388) (lf 981879282806915083)) (node (node (lf 1433735) (lf 828747003763834900) (lf 1433735) (lf 1433735)) (lf 11363716796102272647188) (lf 2023603) (lf 1026906483659112476)) (node (node (lf 85232590957989897410068490) (lf 1044943975939096608) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 106115691421857) (lf 3195163) (lf 94564443062316)) (node (lf 11208532131) (lf 13893198023) (lf 3440993) (lf 126456722931776))) (node (node (node (lf 73735) (lf 7010429357724455305228) (lf 73735) (lf 73735)) (lf 1433647) (lf 131407277777095) (lf 1105992)) (node (node (lf 10805715081) (lf 1044942875622146068) (lf 10805715081) (lf 10805715081)) (lf 9076626847213796245654) (lf 206716307161204) (lf 5771788328)) (node (node (lf 15944730714125) (lf 1044931881713664038) (lf 15944730714125) (lf 15944730714125)) (lf 4765294659) (lf 3309863) (lf 6443073588)) (node (lf 94569074278532) (lf 14698569923) (lf 3375481) (lf 14630469718))) (node (node (node (lf 106507) (lf 828747003226963980) (lf 106507) (lf 106507)) (lf 12819226795) (lf 130857723248842) (lf 85765396955164)) (node (node (lf 7748434236364146507923) (lf 127555698081814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846779546229620890) (lf 3195139) (lf 12885426216)) (node (node (lf 6375596059) (lf 127557308907568) (lf 6375596059) (lf 6375596059)) (lf 56629748359235) (lf 3522869) (lf 12214403126)) (node (lf 819750800901554310) (lf 120410617757850) (lf 3383707) (lf 666609718516678668))))) (node (node (node (node (node (lf 286725) (lf 114360216150052) (lf 286725) (lf 286725)) (lf 26940786663461) (lf 6510321693) (lf 105562176487435)) (node (node (lf 1269899) (lf 7010483400919983849484) (lf 1269899) (lf 1269899)) (lf 1450033) (lf 893029) (lf 1026906483658653724)) (node (node (lf 10537312403) (lf 1071971070590697494) (lf 10537312403) (lf 10537312403)) (lf 12953559213) (lf 3482023) (lf 8053686312)) (node (node (lf 14966595743) (lf 114362364133444) (lf 14966595743) (lf 14966595743)) (lf 127007486173379) (lf 3162431) (lf 12214517814))) (node (node (node (lf 1597575) (lf 936836692550352904) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 1876195) (lf 9060401192)) (node (node (lf 647199) (lf 1044943974596919308) (lf 647199) (lf 647199)) (lf 3959857203) (lf 24696963120) (lf 102265050841116)) (node (node (lf 1515671) (lf 828759099197227040) (lf 1515671) (lf 1515671)) (lf 864796144299327662) (lf 3326223) (lf 11543150636)) (node (lf 12953329823) (lf 1695823) (lf 3195211) (lf 12483035194))) (node (node (node (lf 9463472261) (lf 936859782294880264) (lf 9463472261) (lf 9463472261)) (lf 97318390243469) (lf 1062977070778040516) (lf 5100699659)) (node (node (lf 7600842271574581133446) (lf 7010483405318030360596) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 11437512784544503578646) (lf 991349) (lf 94561490010152)) (node (node (lf 120409073885339) (lf 936839992964333604) (lf 120409073885339) (lf 120409073885339)) (lf 141300197744801) (lf 3522845) (lf 11543511084)) (node (lf 12013854883) (lf 16040845519) (lf 3457381) (lf 14630469704))) (node (node (node (lf 1237127) (lf 8191020978444014092300) (lf 1237127) (lf 1237127)) (lf 3154468903) (lf 135805726941383) (lf 622603)) (node (node (lf 14027202705) (lf 7305631311597431685142) (lf 14027202705) (lf 14027202705)) (lf 1531963) (lf 1007725) (lf 100060658843688)) (node (node (lf 846764701413228692) (lf 1044943976341749798) (lf 846764701413228692) (lf 846764701413228692)) (lf 15235326147) (lf 3260715) (lf 119853210615860)) (node (lf 1368103) (lf 52232641372183) (lf 3506553) (lf 983126)))) (node (node (node (node (lf 548875) (lf 13960151163) (lf 548875) (lf 548875)) (lf 1333091880732508196) (lf 14967062734) (lf 819740903416971292)) (node (node (lf 42334217805837) (lf 936838891842076684) (lf 42334217805837) (lf 42334217805837)) (lf 4362477609) (lf 7315693613) (lf 774704904257503260)) (node (node (lf 1220741) (lf 7305631313796454940698) (lf 1220741) (lf 1220741)) (lf 1564735) (lf 3227913) (lf 119853210615848)) (node (node (lf 14966579351) (lf 122059750834270) (lf 14966579351) (lf 14966579351)) (lf 1035941177349128326) (lf 3350935) (lf 125356540198966))) (node (node (node (lf 1335443) (lf 936839991085285384) (lf 1335443) (lf 1335443)) (lf 26941055082509) (lf 15504007331) (lf 9060679720)) (node (node (lf 1302673) (lf 1071971069919608844) (lf 1302673) (lf 1302673)) (lf 12282388643) (lf 974899) (lf 85767007830044)) (node (node (lf 1319049) (lf 114361558630432) (lf 1319049) (lf 1319049)) (lf 1581121) (lf 3293461) (lf 864785691555921964)) (node (lf 12953329809) (lf 6375989319) (lf 3490125) (lf 12885491776))) (node (node (node (lf 10000375941) (lf 5682263784414951669772) (lf 10000375941) (lf 10000375941)) (lf 130303739076749) (lf 1892455) (lf 837769590141796363)) (node (node (lf 3288473613) (lf 7231871355800711905300) (lf 3288473613) (lf 3288473613)) (lf 135802102669479) (lf 8121147495) (lf 1026915279751708712)) (node (node (lf 8043492070650799079562) (lf 1044931881579446308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 141300197695665) (lf 3277089) (lf 100060658843700)) (node (lf 29140078370853) (lf 14027440272) (lf 3285391) (lf 1026940568519524428))) (node (node (node (lf 40134926016521) (lf 5903633720499123699724) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 9076843046387410583718) (lf 1026940571136852058)) (node (node (lf 1812127763) (lf 936839992024809494) (lf 1812127763) (lf 1812127763)) (lf 11585104749883086422042) (lf 2105581) (lf 102261024309288)) (node (node (lf 1302559) (lf 114361558761520) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 3457325) (lf 15301640244)) (node (lf 30239724199971) (lf 104576584825608357357961290) (lf 3375485) (lf 126458467762266)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5460866824533992112136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 10994466657705893576714) (lf 14966964382) (lf 3489988615)) (node (node (lf 95118293082253) (lf 1044928581433901068) (lf 95118293082253) (lf 95118293082253)) (lf 864788446912544912) (lf 15906676909) (lf 10469408796)) (node (node (lf 10256777044239291965446) (lf 6494019610548032061466) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 11732412989545260630046) (lf 3195149) (lf 786472)) (node (node (lf 53328528777233) (lf 936857586895470654) (lf 53328528777233) (lf 53328528777233)) (lf 12175256455500754599946) (lf 3547567) (lf 12482838586))) (node (node (node (lf 1089541) (lf 936845488643506184) (lf 1089541) (lf 1089541)) (lf 11068532859376786243596) (lf 13134604257418382426180) (lf 837764098019508268)) (node (node (lf 1433739) (lf 7231799298206673846292) (lf 1433739) (lf 1433739)) (lf 837769598262853778) (lf 679987) (lf 10469605404)) (node (node (lf 1269787) (lf 7305793446681575456800) (lf 1269787) (lf 1269787)) (lf 175926222913568) (lf 3277079) (lf 11543314476)) (node (lf 2885984291) (lf 14027448519) (lf 3440987) (lf 1035933474257371200))) (node (node (node (lf 13221666949) (lf 6272559594774731063308) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488486540) (lf 128108608643271) (lf 12482723851)) (node (node (lf 9731940489) (lf 114361558532116) (lf 9731940489) (lf 9731940489)) (lf 7010591510958326464662) (lf 16577781943) (lf 102258474123304)) (node (node (lf 1286173) (lf 127557308809252) (lf 1286173) (lf 1286173)) (lf 9445602264933595545776) (lf 3211559) (lf 5100863540)) (node (lf 88255274378863047984037892) (lf 1794259) (lf 3457393) (lf 786508))) (node (node (node (lf 9740205152083120300038) (lf 6125012663782550487052) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12819243183) (lf 1908966) (lf 15435874315)) (node (node (lf 12013723795) (lf 855785094336987158) (lf 12013723795) (lf 12013723795)) (lf 855787295844221098) (lf 2105536) (lf 105559559241768)) (node (node (lf 6375612447) (lf 936856486444302384) (lf 6375612447) (lf 6375612447)) (lf 15369543813) (lf 3391797) (lf 837769594302578742)) (node (lf 88859811120685952419553286) (lf 122060489244874) (lf 3473789) (lf 15301804132)))) (node (node (node (node (lf 1335429) (lf 8191020976244990836744) (lf 1335429) (lf 1335429)) (lf 11745452195) (lf 193520556802080) (lf 100059182333963)) (node (node (lf 774698310208405636) (lf 114361558466572) (lf 774698310208405636) (lf 774698310208405636)) (lf 105564995960976) (lf 16040911023) (lf 100066027552796)) (node (node (lf 1237141) (lf 936838893184253984) (lf 1237141) (lf 1237141)) (lf 106115691372703) (lf 3211535) (lf 983080)) (node (node (lf 10625756950164884652048) (lf 127557309071428) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 42336231399437) (lf 3260743) (lf 1026922976333365306))) (node (node (node (lf 4630585349) (lf 936853185225015304) (lf 4630585349) (lf 4630585349)) (lf 130304007577771) (lf 125909316706469) (lf 94567328907308)) (node (node (lf 1695879) (lf 7010456383720266088468) (lf 1695879) (lf 1695879)) (lf 1387172460461588500) (lf 1859795) (lf 85769960816668)) (node (node (lf 102815008792731) (lf 999913477223727136) (lf 102815008792731) (lf 102815008792731)) (lf 106115691389105) (lf 3244315) (lf 1026915279751970860)) (node (lf 11476967587) (lf 14966972619) (lf 3490145) (lf 12885884992))) (node (node (node (lf 188423) (lf 7231790286609372577804) (lf 188423) (lf 188423)) (lf 3288719403) (lf 131407277777063) (lf 119852807847947)) (node (node (lf 11879456905) (lf 936857584076898324) (lf 11879456905) (lf 11879456905)) (lf 9076653869361651826838) (lf 206716307161204) (lf 6442876968)) (node (node (lf 18143888187405) (lf 855785095410728998) (lf 18143888187405) (lf 18143888187405)) (lf 5033746499) (lf 3457321) (lf 125351037075508)) (node (lf 125355869642914) (lf 14698569875) (lf 3408249) (lf 125351037239382))) (node (node (node (lf 221195) (lf 7010456379322219577356) (lf 221195) (lf 221195)) (lf 16040452267) (lf 130857723248810) (lf 819740897712603164)) (node (node (lf 1220629) (lf 936856484699471894) (lf 1220629) (lf 1220629)) (lf 855786745484361882) (lf 3227907) (lf 589864)) (node (node (lf 4228112407) (lf 891817192172601406) (lf 4228112407) (lf 4228112407)) (lf 47834058006599) (lf 3359031) (lf 981884780365316150)) (node (lf 1035923583015338118) (lf 6510321755) (lf 9060024331) (lf 666609718919331852))))) (node (node (node (node (node (lf 548869) (lf 114360350367782) (lf 548869) (lf 548869)) (lf 22542605918217) (lf 6241755165) (lf 9060401163)) (node (node (lf 1400971) (lf 7305631306099873546252) (lf 1400971) (lf 1400971)) (lf 35737416605737) (lf 893005) (lf 10469310492)) (node (node (lf 1220755) (lf 6125039693076896153626) (lf 1220755) (lf 1220755)) (lf 12953559197) (lf 3547567) (lf 622632)) (node (node (lf 10671579287) (lf 114362498351174) (lf 10671579287) (lf 10671579287)) (lf 113263053914246) (lf 3244351) (lf 119858981978166))) (node (node (node (lf 1204363) (lf 828752500516749320) (lf 1204363) (lf 1204363)) (lf 26941055131685) (lf 15369789635) (lf 119856096297000)) (node (node (lf 81605370723245044590002182) (lf 1044946173620207628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3557187603) (lf 24696946736) (lf 864776895462899740)) (node (node (lf 1220745) (lf 7010555469509138186272) (lf 1220745) (lf 1220745)) (lf 864796144299327646) (lf 3178773) (lf 819749695282135084)) (node (lf 10805813393) (lf 5302214727) (lf 3342667) (lf 125356808634426))) (node (node (node (lf 10000343173) (lf 999913475613114376) (lf 10000343173) (lf 10000343173)) (lf 130304007577765) (lf 1062977070778040484) (lf 9328754740)) (node (node (lf 1187857) (lf 7305631310497920057364) (lf 1187857) (lf 1187857)) (lf 101717107957927) (lf 958565) (lf 94563100622888)) (node (node (lf 120409073901723) (lf 1044926384021225508) (lf 120409073901723) (lf 120409073901723)) (lf 106115557171377) (lf 3178785) (lf 1026915281094344748)) (node (lf 15235080355) (lf 1712334) (lf 3506533) (lf 786504))) (node (node (node (lf 1368199) (lf 1044916486805815308) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 9076870068535266394310) (lf 704523)) (node (node (lf 7674638256168252833928) (lf 936836693489877014) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638576050203) (lf 1007709) (lf 100062001020968)) (node (node (lf 846764701413228684) (lf 127557308825638) (lf 846764701413228684) (lf 846764701413228684)) (lf 13624729795) (lf 3309867) (lf 14630469684)) (node (lf 30239321546787) (lf 12618104422856248672326) (lf 3539321) (lf 1026940568519573594)))) (node (node (node (node (lf 286739) (lf 114362497851462) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 122610177917086) (lf 837755301926486044)) (node (node (lf 80999653353768227677749252) (lf 828753600296828940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 91880723694654925561987088) (lf 7315497005) (lf 94568469331996)) (node (node (lf 10537312389) (lf 936836693758312474) (lf 10537312389) (lf 10537312389)) (lf 35738356244535) (lf 3260681) (lf 14630469672)) (node (node (lf 14966841503) (lf 15570960568) (lf 14966841503) (lf 14966841503)) (lf 40136939708425) (lf 3408193) (lf 126456051843126))) (node (node (node (lf 1597587) (lf 1044926382142177288) (lf 1597587) (lf 1597587)) (lf 11068532859376786292772) (lf 1859779) (lf 94561490010123)) (node (node (lf 1433745) (lf 1071984264059142156) (lf 1433745) (lf 1433745)) (lf 12282388627) (lf 1007715) (lf 85768350007324)) (node (node (lf 1515681) (lf 127555698163744) (lf 1515681) (lf 1515681)) (lf 35738356162593) (lf 3162391) (lf 864785692898099244)) (node (lf 864779649745649808) (lf 7449731143) (lf 3359063) (lf 981890277923455040))) (node (node (node (lf 11074117765) (lf 5903624713299868942348) (lf 11074117765) (lf 11074117765)) (lf 6936768500368374268044) (lf 61029808136231) (lf 837769595577647158)) (node (node (lf 2214731785) (lf 936839991890591764) (lf 2214731785) (lf 2214731785)) (lf 105015642841255) (lf 8121147479) (lf 94566053412904)) (node (node (lf 8043618172539944263818) (lf 114361558663204) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 141300197695649) (lf 3195173) (lf 12214255668)) (node (lf 55528357437477) (lf 1712272) (lf 3309935) (lf 14630469708))) (node (node (node (lf 9740061023700435124228) (lf 828744804203675660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449600047) (lf 9076870068535266164902) (lf 14630469639)) (node (node (lf 10403094675) (lf 7010555464011580047382) (lf 10403094675) (lf 10403094675)) (lf 105016045559979) (lf 2105533) (lf 102262634922024)) (node (node (lf 2214846491) (lf 127555698294832) (lf 2214846491) (lf 2214846491)) (lf 42336097181763) (lf 3522861) (lf 983092)) (node (lf 56628540203047) (lf 104576584825608357357961242) (lf 3391869) (lf 14630715482)))) (node (node (node (node (lf 1106053) (lf 828739306377019400) (lf 1106053) (lf 1106053)) (lf 102815948431523) (lf 122610177917086) (lf 3489988619)) (node (node (lf 95118293049477) (lf 828759097855049740) (lf 95118293049477) (lf 95118293049477)) (lf 105564995961004) (lf 1957999) (lf 819740899189112860)) (node (node (lf 84023517546408279781031942) (lf 114361558581274) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115691405495) (lf 3244301) (lf 125352379449384)) (node (node (lf 53330676293661) (lf 1044943977952362558) (lf 53330676293661) (lf 53330676293661)) (lf 14698537163) (lf 3162439) (lf 102260353368122))) (node (node (node (lf 872488965) (lf 1044931879700398088) (lf 872488965) (lf 872488965)) (lf 97318390292645) (lf 13134604257418382426148) (lf 94563100622859)) (node (node (lf 1695883) (lf 936831195797438484) (lf 1695883) (lf 1695883)) (lf 1387172460461703204) (lf 2023651) (lf 1026906483659030556)) (node (node (lf 50031738724379) (lf 936856485370560544) (lf 50031738724379) (lf 50031738724379)) (lf 106115691421881) (lf 3293463) (lf 94563771973676)) (node (lf 2886000675) (lf 14966989007) (lf 3318163) (lf 12885688384))) (node (node (node (lf 13221798021) (lf 6493920523659648335884) (lf 13221798021) (lf 13221798021)) (lf 8707709974640019669132) (lf 128108608643239) (lf 12885426187)) (node (node (lf 10805715085) (lf 127555698065428) (lf 10805715085) (lf 10805715085)) (lf 9076653869361651925158) (lf 16577773750) (lf 105557411659816)) (node (node (lf 18143888236565) (lf 828759099599880230) (lf 18143888236565) (lf 18143888236565)) (lf 9445602264933595545760) (lf 3227943) (lf 589876)) (node (lf 125905692565667) (lf 1728707) (lf 3482023) (lf 15301640268))) (node (node (node (lf 79174032212100) (lf 6272586616372495335436) (lf 79174032212100) (lf 79174032212100)) (lf 16040468655) (lf 1908964) (lf 983051)) (node (node (lf 14161207443) (lf 882806692101259286) (lf 14161207443) (lf 14161207443)) (lf 855787295844221082) (lf 3162371) (lf 1026926274868150312)) (node (node (lf 2080595991) (lf 936857585955946544) (lf 2080595991) (lf 2080595991)) (lf 125357547602052) (lf 3424565) (lf 864791188845625398)) (node (lf 88859811120685952352403462) (lf 122060489244826) (lf 3506557) (lf 15436021862)))) (node (node (node (node (lf 1597573) (lf 7305586267904576503816) (lf 1597573) (lf 1597573)) (lf 12550791339) (lf 1859683) (lf 102263909990440)) (node (node (lf 774704907278172292) (lf 127555697999884) (lf 774704907278172292) (lf 774704907278172292)) (lf 105564995944592) (lf 131407076245678) (lf 837755297698627612)) (node (node (lf 1319063) (lf 7305658338692754096160) (lf 1319063) (lf 1319063)) (lf 105015911309487) (lf 3244303) (lf 864785690750517292)) (node (node (lf 10625756967207516225552) (lf 999913479773864006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12249124504285601153092) (lf 3293511) (lf 12482871354))) (node (node (node (lf 1409392645) (lf 936856483759947784) (lf 1409392645) (lf 1409392645)) (lf 95119232770189) (lf 130307766132933) (lf 1026915279751708683)) (node (node (lf 1433759) (lf 7305604288900155785236) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 1859763) (lf 10469769244)) (node (node (lf 120407194837147) (lf 127557308776480) (lf 120407194837147) (lf 120407194837147)) (lf 106115691389089) (lf 3277083) (lf 11543347244)) (node (lf 12013838499) (lf 16040714443) (lf 3514795) (lf 6443073608))) (node (node (node (lf 319495) (lf 7305577262904345001996) (lf 319495) (lf 319495)) (lf 3288719399) (lf 135805324288199) (lf 119856096297036)) (node (node (lf 14026940553) (lf 127557308678164) (lf 14026940553) (lf 14026940553)) (lf 9076653868811560468630) (lf 25233924212) (lf 125351036878888)) (node (node (lf 10478164982626875817996) (lf 114361558679590) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 13356277955) (lf 3162411) (lf 622644)) (node (lf 125355399856260) (lf 1728709) (lf 3424633) (lf 786518))) (node (node (node (lf 352267) (lf 7305604284502109274124) (lf 352267) (lf 352267)) (lf 12819226791) (lf 130857723052202) (lf 837755296490520604)) (node (node (lf 29139004465171) (lf 936857584211116054) (lf 29139004465171) (lf 29139004465171)) (lf 12953559227) (lf 3285391) (lf 119852807847976)) (node (node (lf 6375596055) (lf 114361961480254) (lf 6375596055) (lf 6375596055)) (lf 56630687899719) (lf 3522871) (lf 100062001201206)) (node (lf 1035927981061849222) (lf 6241869901) (lf 9060122635) (lf 792710508485935116))))))
set_option maxRecDepth 524288 in
private def p16408 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x156e0b8855a812701ec049456184ca1582039c05b00e501be02d806e80e3016c038407580b601d221cc4c7087107c602f81f0842b01fc10a413980fa04e209dc07d02750e060308380811f01ec047438380c20e0a0fbc05f03ed07ce02f81f283eb017c0fa411780ba045a089c05d0225045602e811482230174088409180f6024215dc4c905750ae626482b8857b132415e42b789920ada174c4e305d10fc627083f087df13841f742ed89c60bb2175c4e305d510ee263843a886b131c21a4437898e10da2d0c5e10b4116fe2f085c28b5317c42f745958be216a22b4c5f10ad100562ec80148a571764295451b8bd2146a27bc5e909ed164e2ca85928af716542bd456f8b2a15ba2a2c5950a8916f62df85bc8b5b16fc2d645cb8bae172a2d5c5d70b55168e2eb85a28b8b175c2e245b78b6e173a2a8c5b70aa115362e6854c89f717ac27d454f8bd6153a275c5f909d517d62fb84ea8bdf17bc27545f38bea13aa27ec5f309d5005627e801489f713ec00a44f789ee005250ac0cf00b628520bcc2e702f2099c18849fd81da01744fe4a2380ce288a2fdc4c90bf528c62708a3093bb021c4ee4a6181c6270a1cdc0890735027e041809e813b020c04e41fb80ce07ea101c067040507fe03381fe83fb019c0fe420180ce0802111c087044526ce04389b28237019408d409b8106026a04cc08301310536042814c829702140a54151810a05421c4c06907110e2e034838a93930d9c4e44077809201da52fc0df140d157e2af82148a53142c2f585290205285650a806e94bb08940ed4a5b885e00ca2b6c5d70ad928360688a0c94b302bc24f45a788820dda1c6c0690719162e0c284148aaf16dc2c543598aae17642c3435386b213bc1a9458d8b1a169a29cc5e90a71295e075811094ab02140c58a508a4302b40588416814f14840534a5381ca0ed40624a5181ca28ee1db80c48a6709dc14e451f80b6029c02d851f0bb214cc51d8110949f0cbc0cd4a4d8b2e1422525c53b0b310e561ae83948a0314040534a4981ca29222d2c5eb0b4929260438271018927fe05389ff0225291e03382730189291605880c30531290e160800e812700dc0494a4181620a7251fc50d0ac5149629280a6947b016c0894a3b857e07ea28dc51b014d078e0f181f293eb016c103803b00dd156e067820904be003e02d8a090b6e156c0f8800f000a27d2504c05b0a2214dc50445018a0207d22c4c5cd0b1128e6112829493f3005405389f909f5159e2db8566946f013c11f8a35837a076a28ec51d014d28ce5138334942b28540cd421385ce084a518c3fd07a6102c1f74a2f88161fc2516c07f042528ae106855d0bc5160e2f885829453016c067817103360444500854a8e83020c06c82450e81289e2ef8590944b015c1f14a2384e607ea26dc4db144313ac2ee85f10bdd15762eb855c879f0f3c20d45b38be216ca50fc28d0661177e2f085de8a47148c05349d789920a9415c455f8abe275c14745fb854a0ada2c0c4c5054a0bac2c085fb0bb6136a50ec1bb03b5286e2f4855e943306dc22781f6942f17642ab4a158a9614362ec850c941b017c1048a0c9427017405389ff022d284626482b713d6136a506c03900dd14562f585148e83013c04c456180fe017c0db8a0d042a15542a9c5eb0ac114063a0855689f3017c50640078aa6156c27c85010a12167c0034a0f8a3e029a003c00700e5166e2ec859a941b06dc0f94a0b86ba0f941c14a0980de000c0884a07809226fa502c08907660312501c9ff014d13fe27f80a69403176429949ff8a661d062ec851e89ff13fc29045738a0215ca003c007070114be2f4852e8a7f01bc05387410a1114d62e6853e89ff13fc29a811093e327c42a949fd82ee04424fdc5e90aa514ee2f5853a8b2f17a42cb49f98bd614724fbc0d30336029c3a08546829f02140a745598a6a17342ac49f5822201bc4f9c52f13e317a428449ef8bd614a24f6c5010ab5078e2ad80a70a02148a0eec1dd003a078a2b8c28f014e15c43a0c5e90a351756033827f037607ea282c5050ba917b626787408aff01a41af83888a0f007c01881da864f17b42754153810a054a192c327017e0c920e3c5070afd07160e281c7098527864f0858093d717742bac5f10ae9140e2ef85030b220cc24f4c28506610f9e269837f07cd279e4e580328afb17ec2be49e5834e273608581648aef13ac4e685768b6317ec2d849e38b6227862fd85da8b5f17ec2d749df8bc215da4eec27b0445276e26c85bb88320f3e2ef85e10b750f1e1e380b1079d27660df81bd05f510461b3841093af17a42b849d586020bea2c2c5e90b090e1e034838693a7167422fc5cd0a69115622a845f0985274605b80bd0065273e27585c3139b17842f949cb837e070426149c980d20eec1c349c7878a03124e2c0ab017206ba4e1c3b70799270614e80bf035d01de03180dd00ed26fe0318076937b03841a5829c937709dc24f441181120eec1cd440d8822030420649b989d60cc42f785f10b1d26de18484f2936b0c1c27943ed87da13ac2d885fb0bd926ce0e182229363131426d84370bba17062f885c089bf131426f44dd898a134426e49af87ae0f6401949ad89120a2c25349ab89c60aa418782e893530ff4270840b07a60fb24d3c48708060e7a4d2c28b091208ba26cc4c509b1) (q (ReplayFast.packedGroup 6 0x241e0d988e384da07ca461c9d1071922ee1e1838c91730d841cd48b3860613ca1f5c3eb027522c603f807d10620bcc411411782ee03b408b488b84ca07da06ac0d5137d21f61ba8053089121e617f8ace886b17742e0843490ef122c1b8843490eb21d42e28437095612cc26c89eb057521d62bc85e3057621ce25684d890db059c0b2804d0139171e2d685c690d7123c04685ab8be616ac1d1466d80a2027a327c089010e29f2115c4c90455190e2df85d28c8303f415d463d89fa277c15b4639811202141fc4633856a130a305c8c31176056442c45778bba15d44eb42278cf2089c2bb86430c66241c30584e30c7a101432786410c71193e26886268c8302240438640858b0b1415c4641891629e432046438c86124c18280830032021c01481df04ad190e321834d060a2b22321c3050c6b020c0438255049e1254462460f886e18362e285788aef089c31a8643117219e4327860d0c1e0c1426880b50106021c014808503f6187c26c85e30aba19b40e5849304aa0a1419e834b041a21f42bb82c110e6055c0ad886c8cdb0c14041808714f5190e33c864f01fa13742ee85750c86194e15182b88c1b238c0e5860d01fa190c15182bb0af6179c26e460d860a020c0428168844f19e4113860d0c9d18460418085021605a2306c61f09a2190c0e682a3142105860b084ea8aef020c042886b10f908ae2bb85fa844f19e44838225003200a40ed8227044a02d4054829906d608ac26886530c1908ae044808714f208ac308461394fe11fa308c611026e197a115c48f1166184c33642298bba15d42fd4227844a0064014822b1162089c0ed8228845702d411280a90106021c042887710ea244411682991229089e04180850456089c43c4627898a136a309c0831166184c313808d0512073c44548b389c613141ff84da916308945834653826e194a439c8b110960564459436b811202141b542298106021c0428873122208a44894907860e020c04281a902cd238e1838083010e0214127834b02cd21d600c802903b521ae43a82c11162238c0ae886a917302cc013811a88a7114c26148758106021448388b902ba21d2582c5050941242e2f985c50869231600c802903bd221627185a890fb020c042888510f9071e26881c6910b2c14462815b110921f643e890a917b121c2fa42c58af622f20e3c2c509b2071c2f3488182ba055c4404b07816a02a414c48bd8bce136243ec8bd02ba21f2582c15702b2216a581c279038607f24f9c9f302212c061398afc95ff014404e425d80fe09742914afd837607f257dc05f036613da57cc0ed13fd2bde0c482f302952bd61e1838a95e709c414c4af1876a0f2a577c271046e2bb60de8222959b12145664aeb89462ba628285e295cf0e6c24140e381c6035c4314ae58b7a17d2571c08704f60312570c27f03f52b7e07580ed10992b7627d850a93ff01744ff4a3f947e28b256dc22915b306dc5164ad78892125404f4ad5818602c40fe801d137d2b4e0c380f3023515161dd8544940705c4501811495a30624179827b0645277617989dc853f0c3410882f4852f0a7c0578296959f0c5c15582f4959b108421b4acb84f60ca22a2c367071905862a28160959312542794ac7892613ca562c5f30a0a129a561c2a30af60ada20dc3fd08352b061ea83e2957f121c27e4abd8436275255dc42508f516e62dc84189573121c1d04ab787aa0fd255ac145144f0f541fb4333944e0cca118c28b04612ace10d847c8a87150c2a285df156313ac25484d8955f0bfc2794aad84360bd2555c2a505d92aa6040807b0741057e0cb815e8b6b28c42da8aa78bbe13622cfc05f0b3e166c4f68aa5941e002c0f94aa381020eac28d4a4d8036076a2a4c19b0a92023a1c0c051013501ce1c08a4d00e52266131826f113106160c280e31475274e02e83e50bb2274c08b4513807e01740658aa10b9e14bc2894aa182ba023a54fc261065e0c4254ec42b08f52a6e130832f0a46155c1884a99830e03cc0a54a9781ba2a5602589be952705f4160811094f3124453c4a9181ca0a6252dc43114b52a3e1f4840e951b0edc20a436b87aa0fea1a4c24906910da61b5836909850d261a8834909e50d0e1da838c86730ce41a184f2833b102c0ce4a8b857e0ca24f8c1b313ea27c40f84a8981ca0a721a3c34709e52a1e2128444950b09dc14c4a8386360312540c275031e29424e3c18f138d29fe24f8a7d8856120253dc49304ad152628a854894cb0f1453249c78506271a1e0c3c1071529e6212848094ef0a941744a75857e0c8a539c15b020529c6089855903ed29be06b83ca849b0fec20b424b849a092c2794a6d889a11d2535c34109e50d7e1af838694d300c41bb4a6787ca045a4ecc9d903b52996141849e94c70d945074a578046076a529c225013928f6172832294330f0c505c35f071927060aa81028bf328342fbc0390a51094e2498250849f094c278824e8be314a403745ef892609522afc07f044e06d42af452b8a2e0d96295810286c70d941b184c28bd7013c126809c8bd30a0c19442dd8bea16f420c42d585aa12ec16e451f80ce147a2afc25d0abd078e02f81e28a03017c280458189a21602003c061000d084e03f8212872b02041ca45e180c228622ecc3a91415175e07089c08b9f05c452b45cd80d2294a2e1c1711479) (ReplayFast.packedGroup 6 0x8c047896712c207a40378b1d121a2c1a047c0cf00b2028c04780bb03d227d41b241e9807203ac1b740bb871e00e4075899d14fa02ec4aa408f80b2028c055808f0bd625ec12288ce814705c406780eb141a082412f85090a1a14bc4fd85c306fe0df4552408f82e2033c1c780eb00b2243458e8975141a082412f85090a1a17f4507852f06fa170a011c38f0146008c450890d1155008e1c780670046259c48689608047057403d80cf0072016400b8023069201bc0f485310a2a297404741e982e2033c01c80eb0b9e170c0f481e706f20df44fc40a3819e00e4075806700b210fc1bd89670146255221fc0cf017a02e40338891111a27d4284852f0a521054454437b819e00e4075815d06f617c458e8b0686f7033c01c80eb00b2028c1a48a0d06cb2c744a5434982ba17da051c07b01450c461c7803901d6019c02c8937124224fc188888900f60324486891d014706cc05189f506f22b72188c311121a2472188c067124200e410380bb83660d22051c1b3040e01ec06489f50a1214bc4fd8afb02260dec05181f280d3018c0348915107501a603480cf01a2032405d896d112e0c4449240bb817a02ac1e580690192227406780bb12590d260558025002e0ddc04e836508660894296855103a902ee05d80ab053a0d2414c406980d2019c21f8915161a257c4c789f5121a253a21fc0bd015610fc1e6898e887f1424297850b08de019c032851911b6245447c895f01d62a4c4bf846f00ca23e407589ef007202e40128021002e0ddc1b2843f113a040c4668155138a245c1a284f88a5305fc1f281128a3300541c78915130913e6557814a802b01a400a8915130d0dbe28589ef06cb02ac00b89c101350c4605e8a6e845b08b40474015825e0052124c17d0c410056420846f00d218a449584f912520054049c8d904920d3200ac06900ca23940758067123e00e444380c9002a024c28b808f044a234c48d852913e9024e00a806900ca2394075803906c9005603488870192019447280eb00ce247c01c80bb017202ac010815510fe052c1728093126205f413582c11526290c29b82070aae246c188832d052a089411b80151245024e01080b902960b9405d80ab00d20cf457b8923147200560338069123e06dc13280c900f601640128017145a158c2b3850d002a14644fa809312360dbc49d85a7126913e6237806900ca18a447280eb00ce247c42080b90042283412f8509143614bc54989310bf2055427c888710fe2bdc0a5892305ca2b6a27cc46f108218a403485f902aa019447280eb00ce247c50685090a5e2a4c49885110ae627ec12f820901a202ac00b8099044a0a3c196893b00ce01a448f8741123608fc4918a6d09f11d0605d80b9151627c22fcc06900ca239407580670bf2247a314c9150e8218a4420846f00d2019c032896311fe25dc2fb8a0c8c531d0448a884108de01a40338065130e258c47f80eb14fe0cb419e8629145117de07585f68e832454420846f019e02e4055806900ce0194010801702aa05740ab896311fe228c48c81710132052c11282e511ee1d0411d895312d627d40d98265147d23de01080b902960b94032806911fe019c4b1897711ee28341048a430a12265450d8af715b225aa47bc0690042097c135826512e62bdc4b448db88de03f403280630265234e00b8a56919f02ec0558347052921060348063122a210227dc07f036e13ea466c03f14e5024601f80cb012122d625e83e288df02f405583cd08de018c41d846f1169232e0318824916f018c42448b582522c4a40dc06500c62082237c91508de01a44c3812911b91896160855a8b77178c26f446f88de02f40558069161e16ec237838f0c4a019c09488cd11b62c7458a88d28c4b019447b8129116911be05e80ab07c211bc012801707c20ddc58d85bb017a02ac03184410792206c0338065116e233c46583e50c492c76316834d94fe0d1e1a68346963701a448a83e111b92c6626784d88c4b081c3124b1781a2082412f851b13fe1424001806e962b0f9410486249627018c40d4b11836e078a54fc2051221236605d80ab053116ee2dd88d9017a02ac0318a9f025216ea46cc3e1017a02ac0348129161d207625682b88c530b044ca45bb80d216ec48a88dc8b7702f4055846f103a16ec48a838f11b218a448688ca8c53019c46782070c5120760318acf103916ee05e80ab00c616ec58883cd10352c462dd80bd0156018c0948a9f879a20ea417ca9f105d237e23b847508461122316c0bb015611dc24a82988b7716ec0948b108b4b16942aa462184d6290a2ddc0bd015616ec237c3cd11bd11ae23784b708d516ee05e80ab00d216ec1e688dc8b770e3c48a88d908ee019c46784411196081c316862109be100c2dd4b11817a02ac58883cd11a92c4603483e1122a2c32587c3cd161b261c508c38f130924362208a1081230574048487f90fe24340ad888690ff05740ab887e95f305dc57c4b0b8bba2c262ba82b68a5707442fd40918a560242303c60713fd01ce009800500e50cd61468334960f019c031882d128a082c4ac460d8c1a0ada567c0bd0172105254fc205106d29fe05d80ab053929f603380631092259c10389549293082410389489423005c01181de922b02f405583cc922705cc54f491184be078a003c00703e503c607c80f102c9))) (q (q (ReplayFast.packedGroup 6 0x13ca012c4250926086c23e848101120d6c10d84250926120423e83bf11962334260830901120e6c012836106320be409e80c50522058c12a431986322a0a1adc8cb061205141ad82f9159e271a467c13d05f12336044830913aa0bd409e814506320314012839a91970c2404a829304a9158e18189cc87df15ec2b1432787de0c9a2e7c4c50b9d0a7e14f83308c1b183421b45bb886e17142dd470d8e020ffc386460983a6182245dc13502c9182630487248c87190c25348b785121292458c44500ae076a2dac4cf0b691bce14582890de5128e14484a28b630db446f43ef8b620fba455c05102d1221e44383fa91530bec56582f691430a2c25146bb85461aec15b46f585160a2437a4897850207ea422c16502d2035c04e44db908a15ec15b84b1095a136a117c289045d223643582f48b730ff42dc488b93ca2bfc0b445b99462102c2dc4887877a10523b1c76708161d8a285c4c50a151d6620183fd0eb121d617b82f9010e21aa438c085010e0be2435c2b1056600ca423c403083121162f38ab08f07133c26887829083100c16e463d821618f22d3c3d1096a169a41fc2a1056d11b60e682b688d311b423483c387860e1a2d3c5a707c520f64e581da906b073430145f189a217c21d0c08d074120c613185708a87150c25484b1058920b64d885dd09662c22306c4ad0c1920964cd899f071e211a3e6c40307fa1f32411c10b07c5208626a842d09851f9e0e981d10d9d1d963ad83ff0ec9058e0b183e28a8713142a147d18fa20ffc3f347e3899a133c3f1481d8182053240dc4bf05e9057e046815e8d771d140e687148d671aec20184050d651a0e20386828d771f4420386ba8d6b1ad43ea84070d7d1ad620184050d6920663f884030fad1a4e40c875b080e1a4a40cc403080a1a423a7c3d50e83015c02983e28c03132430045038a06136217ec2ab05f918f60d4816a8c5b217c1f288648c53132431e460983a21b42303c30d13d117662ec84dc8c0b013c04f460385460ada300cac309d517fe17f82ab062e0bda2fec04f013517e614282508bef122c01c45f18992136a2f5c9d505ea06240a645e1939e10da2ecc2a31615149e18785268897237c22545cf899e136a2dcc5b30b71170e01681528b4f03f415c4581946613622b1c4b5056d15460d080c48a9f0b640c3c18701e605322a4cb0b09bd150e2d484fd0bba277c40e84d88a73007c0ef453185260962228c37f08a114b626787628a4f0ccc26e451983b2112228ac05d1405142e51084de89f713443a74093832e024a27cc40710d513de2628542831b063408d409981a60262237c48510e90fae0bf89d2848b12141224069892601a20bdc17b07d5119e0728af0887f00fc55043c9890e2aa2109c26704250e561d3839486fb09a42f0437b80c21762055c18b01550de60c785e881ab124455d4045808a03521b2c27913650d6e1fb84c105f50d3603e807f15550d2607e83e28683132427185f28623074c119424b837607ea122c1d1086d08b62128491088d07b62538ae909bd01ce0248a1c800f01cc00341e9836e222a081c4d50846119a05dc32b06520bfc17d40b988b622ea055c3bd01470fcc209406984360942032c27303f901662a7855480731334210843509b1008e24589b0802f113c4714015804601a400a80bd01560f34032812f11cd00560118069002a11bc05180cf0072019405e80ab00ce009400b83c900b223b448183770866110458e88eb11e2081c0d989f50a1614542a7809903aa294c43840a380c6008c0328915104102660ae822c811f1424037405980ca206c1c788fc808706cc54f402388de00540348023008604bc075806700c60164047807b007e2454422882d104a0e9c1ae817102ba032c08183110a4e14bc27b81ed0b9d024e572841c811f24540978063104a206404780931069023e0318845074e0204033882d01d6097c04783e5159e211a021c02300d204bc23780eb002a03f405e80ab00ce018c0128017122a0e6c416882502e2010c41a80a304be034c40c809d01360c240b283f3108e0eb41f286068087005c021802506ee124404c40a3807e0fa4075882502e2057408185270a5e14e42948139108e0fcc4114099869a01a2047c17101a627fa021c915002a008c03180a3106a01a4237824510320d24047825f025e232c069817101d602e4031802100862a4c16085371402155c2a5891303360b940aa81570296208a021c063107e010c1ad88b7025e232c0b8808f01d6016441e81e905c20d0423b8475084602640cd80bb00c620f43fc807d0c1222c430085ff0b02180a04cc0ab002e055404c824b15ad07a60b880eb00c6016430280bb03360d940f4883109f614721a4c023002a07a403180230146005441a8069069211ba1b7c2bf15a10d2609788cb065e023c12f80d302e203ac0318059107e20f41ad80430692147427d883106220d96031802102aa055c57b882286930a342fe431181d6298a122c0150046023c03180a3106a097c034812f1196034c0b8846f01d6016403d803f02ba298c0f4c063017a02e41d68415108d02ee2a585471402146c1be81128147008c034812f08de018c48a88cb116e05c431688d914fe237c112832d048a206401f815d01961522047c06700c620b2011c915002a0e3c237803900d204bc0338311019e) (ReplayFast.packedGroup 6 0x217c43483af08b2212c0bb807d00ba09b4074802f005a0afc2a08857025607ec009851d0186215429d82e702760fa45734329867a0ca252bc27504f6215c42a812b041207d2521c45910960084013899d1502039442d8a470582214a43dc87b076a218a43dc02f070d15662ac81e88a8309cc0168a428a7b0afc0ff42878a82155c2b3853d142e06dc160821303e20a1c0bc40438256113c021887b10a1294e071884e949b0edc4314a1d8042009c4ce80c7018a28561dc886284db2854434826d143a09b412d802d03f92856136825b005a07ec137885b059209b20bdc17b10c1282e20b8864849b09341ee841684db0084429886304da21a44ce83b91415045e13683e5089e045a1d5c3af0756218c42f886101121732134c17101d2000c56f8a0d142908de1388236836321540d88269042926764ce886281730eb442f83b1075221a4430836701710c4e1968312846f08dc5484a4b88f22182095c0d301a2213c09588149493004c03f885494870afc0fd45b79462215a24cc9af09850976226827910aa09cc42b828110d2017412d825d0b6e126251fc009001629c208bc1f70ab2045a51dc32f0a36151c2918557057e0b2c489817910960b9442684ff124a03a45064a3982e205cc519c84b05a2216a518c0e510c52886532886893c30f944f04a1d88ba219a126c18f08f2093206ec06301ba031250dc2e5141b05540a54a0b84be099442b8a4910a90d8e033899f00de214401a81bb007a00cc1b1885c940721644fcc2cb109527d605780b1093d27be0e181bb060229ea4f0c11b10950d161d6834510c904ae095885885930b2442c41f580fe2c420b6c16d02ea2a34432408f83ea14044fd8001011d0816102820910a2205443dca5f10c51eee0988858868b0e9c430886301120d1222cc12510b1114e22c84528f530c2404a816a8c1721ec305478f8f761ea4187878e93ab1e343dc830f0f4d2496067819a91630c04458419d80fe27ba089c17708be14d42a68113033a04e2458c9d503120bd23d8c8b103b91e860e580688827104c1b580c48cd31e843c2830f0f6119862478232844f0c1404282e1124a089a26ec4dd13c226aa32fc6690cc20ff432f466987fe100c33449f18106021c27684ef04ad27be13384fe922b0bfc48a464f8926193a4f4c08d0745279615589149107021c04282ab13a921fe43f88828127101404949d3816e02cc20a49cf85fe0be24cdc37b149605ea3f4c3fb13360fd235cc6b9080a1fa2351c403080e1a8a0a4c425005e086c159809914f227541df814907352736043808914f1146624a83750a31271e10d830100d20a9e12b809b81b2026a07fc2a701fe0ae24e2c28308f910e62e08b09096610e24e0c48b0c1906e60d981b9056d26ee36081d10d0d171e24583a30b8e10ea4adc4b3056d251e242860c83a712340e94909843621e2471c42b08f90cc618789ab066208442fc41d383a618320e2c4c308e20714471401d803a29a2471c27f059e07ea417c1d10c1920a61e283bd15390bde0c582f6903f207c4178828903f207c10482071299207e4a3820b12b5018602d805d00c2207a43dc8e3121221ea471c15d10f5231e25c88e2917f06ec1688ae09107217c4638159117d21ee441815710f524260ad89088dc31c5c37081d30d9d1dae0e681cf0ed524de49b84a6933f00ec4cf421d893a087423e49b38a4203124cfc20b00dd267605680c10795265600d899485d70aa4175499b8316052a0f0c43d03c12656017837692ef01240ef81db12eb12542224013838609e40fd400d801a004c0f1497384ee29044dd482d8762106232dc4910cb5080614082008c1b20b4255860c905b20b426c441b8816106a18ec5e71631078602b81e0834b069418e835292d70e641fa496985c206a41a9496380ae23da415c4ef021620aa0c1c183029525862308a0a868b037c031818f14750cee1a2833b09e5255e0bf8a6692a7037c4e1465b884a11f200ac0150cb5252e215809892930a941754943871e267249bcae909b10b0e154830f058524d61808aac916b125445a84489263026410d881a8133124c559403f807e0262034c30100d110fe065843e8793100c1e444ff80ba13fa496c173153524ae1498291018924a61ff84fc86670ccc26c4925846e0cf417c4531812a14c21b2c47d06ca11c23b2c90d053112ee25c84bb01f51d663ac87649247109c1b984449243100c2e748758066050443a491f86fe1f9248ec4e30ea1246e27084e30f4524661b983d707c5245e1fe84030f312456042808705f5170e277816a8447170c11148f7811223da17bc18f05ed234e0a188d2921b09c413b847c91d7109422388eb11ff015c22248b1897e06fc45841538312054a47ec02d149923de1b0803285bf0b5c09282de91e309fc0fe48ed87ca2be2413c14101f6047c0b2471b889e1c6a16dc4d51066130a0d0c1a1104e25244a140f785b603dc26148eb884a120451a844690670ab447541a1834220ca475c2af0065017e02f8b1691cf100c20e482b881a04fc20a41a184160814415413f827e06840b248e582d605a40d0815291c7130416b483392ae25244194551825e05aa0d3c1a70aa11dce15282a30ee5237e1b088db877e0e6a46cc09502cd234e1ee83f6919b14b426c47e38fc61362012c02506b7124c0b1c30909ea)) (q (ReplayFast.packedGroup 6 0xb2442d832f00ba008442c82cb059a0b1c425836304d227ca02ec85b10aa021442682fd05ce187a010ca39057e04ac00b82e50556244c2c385570a1a28241b182d31095001e03280df102a017442b88670772028c429820904be04ac05d844d08b6217c23b8021000e0e3c42e844110a206cc0f989fb0a12267a010c0b90042219205dc06507722962051c0af08ba127a032c3b9079901761dc80e50795010e15f82d115120c4c42d402f804221941d6885f075221841b383a5070d009e00b8029003200ac044886110ce0e9c42f845b118500861d2899d0829005e017887b10be005c4268021074a0eb41d38865022e2182010c0bb10a6010c432887b10be2674010812b00ca218c42b80c3148609dc138840f10d2215422781e90b4a04ea010c4591096010c4328021004e01740b8884f0146061443140a38186162a02ec0bb10a621ec42f80e910b6017413a827b0506215c42a886900fe06dc2278205122101760bb8459109602ec42980a310b20afc074885b10f6217c0218865002e213402e826d133a14742a9817b03c6079c1438857067a2b44191885505ca28b4112829683c702ec4298017109a1164425805d04da00b40fa81e310aa06cc17989dd15a221445778225065a15c442b417b889a113c51040e988b2212c05d88530582028e0518459109609b407484ff02ef010c4328017109a0084013899d010221841de83f31365028e0218865002e21344ce80c302ee0204051886082ef116452f884a8177010c43280bb04f2215403f826d04e6215c09584591096017413f885b02fa14942c6813b0186267420b413b802e213443d885f07d20fcc1ca8860822f0fcc1cd40bb808621940328017109a1164425826d01d20084013802d133a218c0c283b7109e03140b880df102a103c1f988610102147a032c021004e26740638a4d0189010e0218853005a019405d812b10ae09cc101844d03f902ee43d885f01d21164425806502fe0f9413686671425019602188530a82215c09582bf08b2212c0bf802d03fe09740fd404388b2212c02182c1022e216a021c06510ae21ec42f804310d2113c05d8459109605fc1f2826d01d2080c51f8a12822f019442b887b10be010c434844f0176267415f832910b102ee43d885f08b2212c074827104ea215442d82c10ab2255a021c06510ae1164425817f10f6217c1f2826d01d209dc50e804280cb1164425817f10f6217c1f2826d01d204ac03288690087010c4ff406582561164425817f10f6217c1f2826d001b113c102800c808701fc0408a4b10a900362cf800d0705005e43d885f08b2212c136807d049a215c095801710ca0eb44764017822e216c013824d10ae010c010899d02f6031400b886900ca214c22c813510f6217c425802f003602ec1d3834510c2038c40a884f0ab60afc16c40bb822e216c013824d10ae010c010899d025605ec0628459109605dc03e805d04da03a428e853b01760afc19582e5050204ea05dc07d00ca214c22c884b02ee093442b812b0176113413688590a020a1e10481311029045e126885700ca214c22c884b0582045a126c01710d20084013899d04ee05ec51880c482f7005c50a88688177005c4348a1510ae1164425806510a60a1c160885b057e010c09a802f00360084013899d01761164425899d026a005c434885700860a1c15f806510a60b0442d8859049a2194095817704da01f402e834b0a3a14ec074899d065611e4172817a849b009c010802f00360de4195833710d6093417d434b88b2212c0328853050e0b0442d82bf10ae010c00b8869026a21ec42f802f00360084013899d074e218416cc47901770cac43580ba850f215c021806510a621ec42f845910960084013899d022e216c14383a5068a031407188150ab6213a143c857022e216c095801710d21164425817700fa21ec42f826d01d2284c1f28a6510c9045e021812b00ca214c08b8a6285030fa4290411788b2212c0108027133a0e94062886301be038c40a8625109d010e095801710d201944298459109605dc43d885f04da03a44ce80c3050609f442d885505820b9c1438a6302760eb41f48a0a802f01944298459109605dc03e887b10be09b422783af002e045c42b812b0086299c40a82c114ae216a08bc017018621ec42f806510a61164425817701d22674138827510aa216c0db82e70582045c1be88650aaa14ec547813a802f21ec42f806510a6113c22c884b01d20084013899d0502005c063812b04060314431885705820edc1d9885b10b22194430833d147a266a00bc87b10be0ebc032885308b2212c0bb807d00ba09b429189ed05b2215c1028043002e2054002853e85b31164425806510a6299c42c82c110b60a044ce8328850321ec42f83af00ca214c2278459109605dc03e826d01d20afc27f820390f6217c22c884b01d20084013899d018e031443183b7076621941f5886080cb00b416c82030256019442b4203826a0b64101802d0a7a298a101c87b10be11640108027005a26741d283af075a21a443282810406031415780fb07ba148216cc02d05b209fc16481fa85b3116409a84bb005a2974095886310ae288c13987bb15120abc16c88150696033c4274a5d90b6219c22e886908ae2974533c87b10be0ebc531c459109601f40bb8a5f81d209b427f4a5d90f6) (ReplayFast.packedGroup 6 0xbcc05680af02a6088c07787a880e312dc25f80708277131427e86270b7e12ac43b412b826a289a08fc3cf1631046e31384d9095e10d208bc0ad0829045624384a0822307e40e440e995d61362073c0fd1175032624484fc806f12241174011819200dc03785090a5e165c03d805b02fe0eb429483e50a7e004408a81ef0705038e181814510890366240847b04fa127a05ec221039102ee248844a8173074426485f309d617142bd895b086d029622e820081470c3c3d640a182ce01340b2408f80a6013c0b440758602086c0a480250bd501c61b4838880cf237c24040658926086c180825680bf13244dc405989b20a345154043895e26c201ec30902c900ee2038abe805f13b4278835480570bfc1ab40278942008624b865a801b1da400684d50f16132c26c85dd0aea008424a86ba804313543c582a30996003426c85dd0aea0adc0e585e30b4612dc224871506da1f1c3ea848703da005e1058390801b1fc426a878b09721da43ef801707c60db458c85dd0b82003200bc2a30fbe03f415c857b06390036242800d0875003e24b839301a900360e887148017063c20a40098926086c2404007897e12dc16b4005893e0efc240400381b208ec57940018f7600ac000800d004e215c0738263000d0006017800b000a214c00082c9001a1eec40a85d510a2082c2db400180b2002c002885300021164425800d018e1eec40a805b0a7e000c01d84ff10a20afc01e400188b2212c00680c7015e1eec40a8017133a01fc03e80a10002002442a884d00de070c1798af70a122774297849302221ea419d8a74800b008400584591096003406387bb102a016c3fd87fd004e215c007832d000a14242878511008615342b9884f051e05c4492819f0912146c202807d02c10016010800d018e1eec40a806f00b200040024043867e2162007c02100161164425800d001e010c0024059801a1164425804382e2294a002c02710ae008422c884b001a031c05887bb102a016c28d8a0f0a7e017c2848a17000a01d40f9837f089a0e2c42f400f88b2212c00680c70f76205403f807d01422154426836f001d009e518800c804300343dd80211029002e00685b7004e1eec40a800b0416082402188510376214a005c00d018e1eec40a84591096216c0be800b0c42214a005c0270f762054005803b10a200f60dd800d006b02bc0fd400b88b2212c42d817d0f76205402d800d018e14fc013885b08b2212c00680af00fe00040058855006a21440de8043007a14244fd80590496214a02cc2c103e1010e00680af0f76205410481fb10a500f600680c70f7601bc40a4035804e1164425885b0f762054105803510a60b0430e40359492009e42d800d0b6e009c03e884d00120afc22c884b02fa00343dd8815002e2674071884f065e0444514853702aa155c0324027857e1164425817d001a031c3dd881500b6146c507854714021164425817d001a031c3dd881500b6005c4ce886301c60394427885713fa0cbc496884d14362492010c2090b6d0036431800d15e2217a006c021014a1164006402190c600840b6884f023e212c0bf8a6110c90086013885310c600d4010825f0f762054104812b002e2674006811b057e023a01ac44f000d0036431800d000f001c434400d8042009c429884b10c6097c09583af001a0f9401a4027804e218a015c12f10b1009e01380c30795009e033899d10c62814430802b004e217a015c86300ce26741da80c50056219c2308342804f218c013803593862192013c8630042001c434802702ea05fc427811f1095009e131835d074e020409587bb102a016c00b899d141e166c013837b00e20e0a013c26302561eec40a805b154614242268afd133e2142010c86310ae119c43183cd0186009c14c83a501861eec40a805b002e2674112803d09e20a7411e824710aa214403f81b5040e214c42c89bd067a213c0b5885b019e05cc01082670a46288c2b389ef042600d201ec0c30079009e42f802710c500f614e834710b1009e05c83a5018602f405b88670f7620544ce800714a20ecc434829910ca2184013803d00762174428844108ed009e112802710a6010c42882370ac22152021c90700b202ea013c35d01460e0c2cc859d0aa6117c2c480e9057e009c0218115109503a651180130361010e013804305a209bc42d40a3802e267405140bb844a06cc0ea843308ed02e605c8853017614cc434844f10be119c43140bb8172214c226886701762a1414c886904e2113c42f84730a8a29e205dc0b910a60a44431844d133a001c434844f10be0ed42e6802b071902e6226886704e62c04581886315120a641828257092a11ca051c85907ca27e44f0407194062782032c0a3029501762308ad5071500d60a5884c804f05fc0c08a3280432164010885704e6099c03f8a39019e0afc033899d0596212c43180270a2a067456f808514aa1734316402781ca09cc4ce83a50756291c01388688043099c108807f1472033c15f806700b6005c4ce82850042082c42c886710a228ec0dd83a500ba00d4038806510ba015c05c4035874a019c00b8035007a217405cc8f712c221841d3885e80bb0cbc284805d0b0a028e172891280cb0e3c05c885f10ca11841e0405d802e2674284850f0b0a15340bc8925141a2132010ca39057e215c0958017133a)))) (q (q (q (ReplayFast.packedGroup 6 0xf1406c41c785520c3c0e343a5849a0b5a14dc0e505350e862a28a1908f5060e0d7858b0306289c45c429b921a0a6a1cec4a90235079e21581e715da120208cc11915320dfa10ac1c9014619a410a878e872b05141ed839907f50e3e3d287b7061e1e2a153c2a704a10e3626385e0871728bc3f54383818203621bfc88707ed0df627187a686f7122424384850e79097e044808304be19621bcc8b901b10dbe4e48af501a90da600980a50cb50d9e4e483c309050016002847c86cb272422d80d481c303843b2436388fa11fc044824c86c3261c508883a86bf0dd40878ac086bb1e5c205879a86af0d5c20383ff0d150d5e34484010e710d561aa840707fe1a821aac79908021a7a1a2c3450f5e1004353416b82d61a5c1ff869886970d2c45a4175890e04544738847094e20b4131817513ed0d2e0ec8014868b101c1ff86a886870dac32f433f808a2a5c12c4163892a058a19ec1d10c050cee202850a847b101c4f44121860a0482021c4a9008506260c4823c84d30c04134406780ce11f202dc05b0a7d044e0768112866f12144d8404389ca010a197c493138d08ae271822a86571244475417b891e05ea0afc40502bd09e6438827886530aa43a643238f9a1f42190c49703e90c7e35c83fd08021afa18ec10b00790c6627684ef04a10c4e0a288a886231a142038702860f06242f442fd8f4a100c3cf42eb85d61014203877e845308a438084050d010bae34b84030d350b9e184882685a70b9c128416b880e10043be4053887a0baa027c04f00a605aa082c37305a503ee08280fa85e70cdc53542d388460dd416942eb87be130a173c5fd04a906be05880c1035d0b96183863c85b704cc54a83e285b30c1c0b542d787aa130a169c26f04f90b4618f83210189062e20a818b07f50b3e15583170a9e17fa015c31700550b2e243815a81f7050c07d42c9821200ca163c30112610b1614289368583086c17c42bf873211ea14ec2910f9504ae204812a85231f243ab8485105e1bf2147c49b093a0312051c28f0eee0a3c0518792851f1e54187877a850f0a1c20384050f7d0a1e35784030d590a0609e827684bf22744c5839d1309005600a825e82c300540b0410d802a043213fc01512c509f600a82da84f700542094279802a223213bc0151255061600a8184834f00540d34275802a0c62139c01510d509c600a8ae2818b00540624033802a00ca137c015135d0266126809884db10ac1b240bf817e02b414c819e819b0c0406642698436206c004426786ea21f41f1409f813e19b402683e284cb027c336804f017509763e5825d0f8e102427384a913b5097627087c5156e0f1c40887c31392203c1f28803024a203212bc01504ae25ac019424d802a296a010c2110041092e27083ec847b0bcc0a741f589b22ba408a41c58916056a0bfc49308f905f61f4839a82e312544db415b89c224a20acc2a303e904860d588d881b7088417d405580aa22aa066c21b157a0be425f82ab031e17a404c40c79092250c4d040af885206ec22340018002056c0ac88c8800300040ab888880e71d8c3b44063913a03344b6405d913e05744974035809206ec4df80af01622bf401a805d06be093201ac063009206ec01a89bf015202bc57e84d500e6118c22e824d03be110c24c8923106501ce0398121009226fc0dd8035057e037c06d8045114624e409388dd047a144a039c131009226fc02280df113a01244df80af15fa018c05481bb006a092c06d80c701be0afc26a845700e60484093807b02e223244a080eb075e13fc0bf817d038a24f20b8c07b01b606ec0248035057e26fc06f80c7008a05c41d7823d04c905c60b884ff01d623520e2c2cf04ba1482090c049137e04c409180df11f101ce0398049137e06ec01a82bf01be036c022822502420714132c941115a049c28988e0838b048402481bb006a089415f807701b601141328049137e02a40dd8063015e2bf401a824b08ae13540e2426584c609bc44c89270a26049c4684121824209bc1318123009226fc0578afd00c602a40dd80350496115c26a807711de07164d781c4824301dc13288f3024225c2132c26104ca22fc090898284cb01244df80df120905f60b8817d1265070626781c084bf26bc1f1425d8986095e1ee83db0065093602481df084625da125c1bb0206077a123c6cf05161be211ec22500e508ee21281e701b108de00483bf013108be14287a08453100c341422389c61eaa10ac37f10fd06de0db82650429045e0588116843b124c218821908f9084e180821b0bdd03ee1ee80fa83930724352420584521362101c2ff05e908060ba817f11d100d601a89be83ff182437181cf839e074439241fd852e25b20fdc263105a15c20fcc57709bd07d626882c481b7036c503413b891604ea0f9c36d017507c653c88db0cb507be24384850fad07a624284870f3902e624280b883cf127454e41c983921aaa0f1c79b080a1a7a0f0c82f0de1075618782ea83930c3c34e41c3890a1c0a0a8c0f902a107062688784821b041c0868032836b122445041b3860e14c20d8c42d043906960e081e0833f0b840d2419d89222a1a0c2c30310e903de15780f68303132426d417b880a0e820bcc10b0aa105de246831082db100c55c4169855a20820b2c0d70701058602989e682a701441b0837681df) (ReplayFast.packedGroup 6 0x10e021830f0c4d03fe008837b0eda1c643a481cd1032060207ac4ad0ba215d423640d1851208d2063c0c7018304c44c740bd86c2097a056c36b07aa09f204dc4870e7d024624484870e5901ae0868ac080cf13843a1404b90f217fc581804a80b7006c08788e48097061c16a4041855a0442008c3b9002202ec2128373139a0dd41ef827c8023004405d836d09be1e2c0078780807b09cc137803307c20b9a008c0bb06da004426884d90e2a003c383401180821344008822d01760da41b6847509b217742ba883500d60edc048822d017611d421284d90bba160c1ba837306da27342488309004a05c419f804b00ce13d402d826f006608441f080f1007a130c09a800d1556003c48b80ac81231094048800d0e760c84238406b802208b405d847506d22734248809b061205c419f84f50366016c085806a8137010426884d90bba15d441a80bb06da1d14048c00f0e7d01ae18482d9007a04fc0a182bf051e087202dc351069e0682020c4d109b20f1c116836900821da42f185a301760db400780c10ea9010626884d901760db4035875f001f178c28285dd0b2a003a00bc487094d0046020849500220c142258375054e004c1b683c7017a016c26f85dd0bc617942ba85a30b7a005c04d82eb0efe1de434b821b0ee207e404885fa8137005c020849500220c142258375054e004c05e809b00b503061c881ed041608244a2409b8f82137c2ee85750c06178c2d1849508960db41e383910416081c4af834712b1024620e839102ba082c10388910136256200bc4df0bba1654020849500220c1402d801705d6024200bc487017a005c12e82870be1005e02080bd092a112c26f85dd090e178c2d1857506da016c2688603002e24da05ec05b002201041828693017a1d3426f85dd0b2a1254048c48703da0a1404840bd8ebe0104268869300b60044243849509b217742ca8305058a024612c82510116011400983a30b62207a02dc04101820894008832d09be016c2f185e50dca187433e861b0a0a16f424388e7108e04542538193032a0ec4418405b89a213642f18505008202f406084950022016c1428293094e134426c85e50b7a17742ba83c70452194c243868101fe02ec20e809107020d1c44e405b89a213642f285bd0bc614142ee8575017a0f1c02080c104521254008830504b2094404580450422034407a86810c46129c2508653020217c420e80d3105a098c3fc819300b503d626884d90bba165411480bb06da0e8a068c5e50b7a17742c185750546194c243868100d21074375815705d9030611484c50dce1c0426884d90bba02ec02886ed090e221205ec22900820894008832d0dba185430b867b0da61b6426f84d10bca16f44738193032a137c2f285bd090e07b40fd81f48083028c0608041017a0f1c06840c1817a010424480c0817b02f402040c189be27ac06040d18e8a137c2ee85750182178c28284a701a2139c17584d1067503462858181101a082c09887f88183073441a82eb030102f626f806f0d26178c2d183c705d2142c05d836d095224dc00b880480df121c244872080d7121c3ad4041817a04c426f85e30a0a17741d383c70452004419680c108ea113403585430302142c02084a10ff2129c068806f0abe142440489fb0026241c403406b8b2a07cc03540c1874e0f1c11488130a1502f61d383c28147121c244873e80d71b64362823d0cf5018e10d80668097086410e8a7909360e6a008c1c109b217942de85e30b4608b41b482e3017a02ec1b984250096146402889cd08ea0d94060806307aa0f8408c801080c70f1c192836d00d625fc1c880a280230f1c1928133032205942eb81af0342018c2c58249045203d44c0895d12fa004447a40f5883a0e3a060c0510066086407a83d50fd20f840c180c081eb011454b824e818304cc54c818d144d00460088838817b02ec1b981f1038202ec02580511236084426c85dd0b0605ac31385e50b7a0f841b984250a32273410c803304de124411684f5078e2b241208239017a0b8c1b480f501aa0e6c05880c1035e2a540a7860b03421a1a07ac32508a6054407a8215025a182c0e4897e842b068409981910e161c3c20d8714817b05ac0e083a106f203040d7814f042a02f2028c32f00a20192174c25d050e142a05ec487015a0ba453b8328815b1e6c1aa89da809708b41dc80bb06d20b8c14b83cb03422a54056804b07aa0dd424884f506fe13cc18582f1017a196a1e5c3a705c60f0e1e38229101a142a025c3b9045a0a5c1b482e301760db41e181a1152a012c05888b909ea035424880bd061613ca05ec0bb06e608b421289cd04e602f413784528787131414b87070da21a1c1e184f8817b0ac405e43458e0e056c387416b868a05aa1e1c4e110161bcc36443c189522a9a1dcc4750459003e4d3800f02290ede22d841101a90afe04a8097051e0afa05ec22d06d202f20f1c6a303c50ebe24484870e55091e123828d075d03a624480e8876722c40a643a987521c321d7c2890e65070e24381c2875712f423d433b8676189c201868887530ff420186fe81d30a2407443a78912121c36343a5923e1f2a1aec47d08fe10bc1cd435586ba1e62026c32f009a0192124c89b111e21bc1248816868b0d544d58344857f0d8c043824d057e00ca1c6c36b07490c3e255838c8553)) (q (ReplayFast.packedGroup 6 0xe540a2882303120dda089c1c903f21c9c39d84d113b503b6268872d0e56137416181d50a4e071c0db816f033203b42b28535022604e44ed40d381a6054c13f806481a7086c249826903e60c1c23f405b897a0f641ea83d701a604cc02d803283a716d40e989a883f3010c0f6c0c706b5076e21980d883a704d41c981f2839307240e988cc8393178c28281d30ebe005c14580c70ea506d628289ac810f021c04480b5016e184a069c031092610c406941af810e06aa069c2190355033e06780d3106d06b63a081de835711f446d848083430adc3b4417f8dea1b2a05fc42502fe00144fa80be831f108419e81d10c1d04ae4ef85df10e60ada06ec9cd025503360b980cc815f0c2406e40a5814a02ba02dc30900b5018e2498062831b1224118418b83420d2a0b2c74f06ed058615580e100e905462698450829b13642ee85e3029315a428289a5004206d2061c0c3073504ae0708050805304ac45740198052006431a81da823b23fc2234101899e081207ac427089103ce4bc8965120224ec4cb862510850396147894a81c3109400481d703b205241cc803281bb025c12a40d981c2039406c80dd03a603cc24280f50956190c21b40f5890a24da079c28b05121b5a072c0e101ba121406c80e503da1214146860d0e3d039630686c481c307fc06ec1c901b20dec0f640d983ba091c015818c81a3062c20640cd81a6293a064c0eb0a5103164628160815f02bc44b40bf921a0b4a049c487012502ae0a280cd1569026e2448835039a15e42b680d0809f073401b404b87d21032017c4d90bbe131431380c90135001e0d580c48007000c43c82211212001c00a874f03b5001e43c8221005e000c0258425092224242ff801511fa001c0a681fb0705001e17f81a9000d012e0018909029d00ae07a86e0800f013c0ed400390f2087c155891512120c5c17f82e1017e00ac27980d9000625a41a9804b035a0e5c062400385fe0aac18b82e1121221e410f802b005e08840d7800705aa000c07080ab023a170a055c879043e242414c80e50556245452280bf01ba00ac18b82ff044200bc0d782e10bfe0364055854508f20b54079804b02021d3c0fc402b85c20c5c01540d9862e0bfc43c8221055600bc0d782e1000e231c484816501b20fd45228969009500be43c831709aa00bc17082cf12d2000c17240f581ea1dac3f38722805f10ac26a8150805713b40178299035a00aa07ac7170ed61d1a05dc18f04e101460128051017503a624480e901ea128a0e4c1c90dee0a2439842078eae17ec3ca41fb8a0e23f440e839a83f3253c41d895f130e2644103871a83eb0e2c3f041f3957a12fc00440ff94f203fc57641f18bf607860e58010839f030c52041c9851a0a2c3664041842e010208cc40902310006000890f0002220446041af960623c417a41a1892a10a40eb8448832f12f428c826e800b1094002419587aa1d3c41e407180e215fc222418d852e06320c9c3d30495063623b894c827310141fe81388097012c26a82ce8313043c02a83e2830f0aac49a4183874a1fda0bac7f308061f6202dc09700b5039e2ba858301cd05ae0a082fa82cb0aa423d416182c2057e018853882af232c13a40c7802a072c26f85dd0b8210cc0a78043090a16ec21d8493083e0db408582e5158208fc1e3829108ee031c208848081cf275c0738948823f047c0c2414f83ba0052095c893089e229208fc22104f1010e02180670396251a021c75f00ce072c245860d0916019c0e581710085019e008811f00ce1f5a08fc01100ce005424386b30f7204ac267862709c21b0408f87ea825700440338487002a1acc3dc86b7029e1f740cb83350e11047e03380110d66121c1be87f10036065c3a4811f09ee04ac0af414f898a163c2c883c10b51019e033811b890a053c3af4111926a181c03440678222019c0b881d3080e100c00d868c80cf04440b2848b0036046c1b6854301fa2b040e9806702d50446088848b0c1a055c20380111375055e24581568223122c3a8811102e3101c34a416b83a617b431341658916046c1b887568237131408d84ab0952242a0a8c2ab05ad04ee245813b06e20e7209fc485090e1d7207fc49101fd010621680408233121c42041018c72095a07fc0c3047503be0778188802b046409f8485029e04fc08c80ff02a20c1424284c5002a138c4178715080622f41a085ad0a0a040200ac13f023203fc0a8804d060a121437882fd03a211bc07e8015050a07b200ac493136e27c412882590432022c04b85c706da00520a8c13f02321ad4242815102af078441784e30b9e1c2a0a8c01b01fd053e4178706827f03fc008881903de04fc3d384e30b9e1f8209fc04d0035040624989b713e2129c2018115050a125c12c821d0116025c0b683a304de0e4c1b6847b07c604241264083878e263a026c49300d201940d98083012e040413a8237097e09340a08abc8037086c1978051009a006c00f8ac1026612fc1d98abc8267002411b839a82331d7c08c876908060554324864b065a14b426c85e30bca14142de8174823300443b6875f01fe1a54203848b022204643a8411189c6044208cc90900d213ec162402b85c200aa088c52d0c4d040610d8269139e0b1c1df828081ff004407f810106f6074c41786d08203004407f837b0dc61d7c0e787690806) (ReplayFast.packedGroup 6 0xd82006c00d00f61ee403d80d9014a010e021878c814b1e340e0830909b2177405283330322031c3b680e70f4d031e3b685d9045e140a052c07b061a275449a876d09820ac4159815901a60d2203dc0a500f6019c0e580c70bb21e3203dc015018e057c085807b081a07d41e3847713450296063876c802712440528012818703441fa40ad86c200da053c425092206ac57680c301fd015e0398056813b0b8c0fe40438086019c0e5809c8027004c471409d8bb21db204dc3010271025e046809a8123025404b818705560b4455e82370282093201bc29d0f96024426f85e30a0a17742b4801103961bf4010c8b7004200da048c7350eae1f2c26f85dd0aea078415b818d040d00a6014842b046d013e2488425077211d402740818562036a03fc4e1064d01f603381cb0aea13142d4813f0bf607a203dc165158101be03785fb075d01e634f86b102021a42036c487030101ae3b485fb0f4900f61f189190079018e24481cd045500760b98261019a153400e405986e603d202ac36b00d5013e08e8a3480830c0c0a2808f01c5009e02a802700c6108c26a82ab0986013c4418041032d013e02a84d500c6000c211801109ea0aac26183d703960b5c26f85dd0aea12440d588b306ae0adc02784ad01220e9c15584f305de0b7c0f280588083075c020406380c6273400881d70396015426f85dd0aea065c21184d5020a0174261406380aa137c2ee8575084600440e584d50922079c4e4826d08f20af407e8919032a06aa02ec4c1054219041f1405780ae1da202ac01109aa137c2f285bd0ed201540ca876300af1d6420c40558ed2004426f85e50b7a075c02a88470832191c3498197020a208a02ac4230a321da4204876307aa25ac056404f89be177426285a909c2011a013c011044a12240e5804f039606040138a350e9e0ea2013c1cb0256174c013404f81d204ac24b856b009d007600e80a6809f013c32d405383520c72028c4871241013e108804e808f1f1438787ef008e1fac3b381d113821f3a023c7ef09be17742ba804700a2072c301876680a300443f74047808e0ee438787ef09be17742ba8767039617ec3d180470fda1e1c00187b3051a007438787ef09be178c2ae820d03d6083c03685dd0aea17ec26685db0b5e172c33785490b02140c25984b502e60c542c487db014e05441d883e6808f1e1c22687ef00a2011c00840518f661d9c387828d0fde137c2f385930bc615742ee8575066a287c0b981e1041a17ec0dc826b062a0d640fb404783961fbc26f85dd0aea1d9c2fd80030f4500fe01f80df131d00fe00e8045113e26fc503804712a2235c02a899300a226241d680530a2e152c091812d11f60804497805d01d60f94065803f087e066c4ff896f044a0cb412d829480a326fc00f8051070d01564a9898e80a7280409180c911f501461da898e80731da43b981a08047086c21580e50072233a00ec677003a177409d401d803a04ec33b401d8c9600742c1834d0ca900762d985750ad201f4040807b00fe008c00e805103960af415b80fd096a2b04029816d046605fc32e405380fa020431b81570c75014600e80230cee177c2d985750ad2131403d807f0022019c2d38051033205dc31b81c50c7501461818079158205141ca810f021209cc06d8032803b008c07086770bbe15a419684c500f201ec03f836d003a0044033830302de05dc31b848b0bee056c33a863b085605141ca8ab500aa09cc05682f7062500761b685750ad201e40e581a500ae0af415b860301fa0a8421c805109220dcc031801d013a181406b830301c6222c08f80ef03550076220808100f603b4453889f1392040c00e82cd00a5018e328816d0c61014631f816d0cc5008e2ba80e10cee014419680630156019c0e582b7096612b433980230cc9018e07085e70b2615d40db81cb0222130415084bf0572018c1a441b78aea19dc02885b3056e12cc25a84ad066e066603e80810cc6055c335405180a2072c15b818d854201d606e807482ff13a41f8416f8ad2038403d807f031a18fa0b6c07b00fe19820abc3ff07e1038633b80e10277136433b84cf0ccd03b6040807b00fe229c23c889481c3195c07685dd0cee031c2ca808100f60384338816d0cc5044e0e5806681c3192c08985dd027615d403c805101c2072c41f80748277160c1a685750cee19340f086028273086c05f41138cee031c089863f0c6200442ee85750396180c31741138bba15a4244807f00f608cc0e58677018e16540088663079219c2076c65701da17742ca808100f61da40b6864481db17742c1834d0006195201cc2370053124c10d8156803b19d400e807b00fe225423c8028803b020403d88a6801b10cc076829d022610cc063813900860c24308805b104600744ca80d301da122c1b6803909261e0c3d284d90bba179c2e085830b2610ec0e5800d0f6a0cc43c4400d81da10cc063813900860c24308805b104600744ca80d3053a1e0c26c85dd0b8221dc20f800d0c6504e6076848b0392031c09c872f0e52134426c85e30a0a129c146817e827303b421982910227100c09d40ed8392031c021815503f21c9c39d84d109b217742ed85830afa03b40898409156a1ce420587368227010c0e480c702aa07e4393873b09a213642ee85830bb615f407683030866044c1fe873907aa))) (q (q (ReplayFast.packedGroup 6 0x10c00b805502420c0c011402589c2010c01280010076122c02e80170606124c10d8abd05f20a84186802900de006401e81cb0bf2017a021c017004a04f403e821b0856124c03c8237090202540be815f00c9005e01280010076122c249806700aa005c2e885c1159a072c4db804d09e9005e10d80430926128400b8497050a02bc04c409d80fa027205ec01d057102ae00081d10031029e010840b004d013e1fe83ff009d0296002802e806f0e4401b404787ee011a04ec3f9008d026e1fd804681230e5c023408f828e011a041c399008d01f60a2804680f70f6c02340298c9e00a203cc64f01c901b6249808680870c0c03640118086100c008407580ae0272039c3c71025007615282a3003901be314801880db0acc0b5406b8286011a000c0010fe9019e00087f68057000401540618002060a02ec00102e9016e000822280af00041234055800219e2028c0010ec1013e00087d28093000435e404380021c4a020c0010e3900fe000874a807b00043de403b80021f62018c0010f55009e00087e4804300043f9401f80021e4200ec0010ee90066000876e802b0004377401380021b0a008c0010e09003e4698046800b0f540234001800a00540078493136e13d41e3847500020036170898e800b0014007800d003e00fc008835f014d003601f8011146a196c24b8011000a137c2ee8575039601bc58285e2800b003c1818015000a003400189e50026124c055821b0122084c4b981cf06b9004e002800d00060362002c00f060600542488425004a00640278475000a196c08e828304f1003e00a800f0026008403381cb003a00543f185dd0aea17ec0f1806d0f3d004e0188043002600c426f80030bba0df4359807c8027137c2ee85750026007401887a7022617ea009c02709be179c2c98031001e004c0c3830d143e1ee2013c03100850076018876d09be17740078493002a026c3af848702e20072010c4930135003e00980150fc6178c28285dd0ad2019c01f80a3039600843478725001e1cfa00ac015004e003200ac027007e00ec15782ad09821354013803d002a031451281de807b00ec15580270062137c2ee803d06fa0d6c03e403d80760ab4260802700621acc01e835b004e00fa01dc027007600fe0a780d88077009c21584d50986137c2ee803105ae0f5c01f804702660c8c270807c804f009c00040198a0e0042009c0510dd213440098049002200ec00c84c509b217742f185df0b2a141436884890e0e045424b80d5072605ec020868680a3004c36880490022072c01d84df000617742f181490df5004e01d80190092037402380130e1500ee024803b09be17742ba81f10de100ee36c86d509c6006402886da8033015400c84df0bbe131402b867b0daa1b64271803a80af015c00084df0bba15d402a80270772072c00c85fb00c219fa02ac05b00ba015c00c800109be177c262806700c2186436b86d9007612a40b080550e49018600c80670396137c2ee85750bbe131415b84b100761c0202ec0190d0d016e001800080af006401886df00ce0c440e581c303010106020814506890106181808f13b1006600c86cb00621c443b484df0bba15d400887010396123c03582bd030203f402083a8803318ac01887110ed2137c2ee85750022072c0eb81d900d60af407e801880ab00440e5814c809300c438c403f87aa0f5c25e8493035e016a018c03f00ce07b4018403f8236122c26f85dd0b82072c21d8371006d00f60d6801480732b0402340318866053c0ed402f87ea011a016ca27008d0076262891d0b5100660cb803c80272c644f181d2800302940008013001a2734098804904de00fc220812707c5004e05281bd001a10a401884910cb606ac00080a5009226fc06f81bf07aa03042298474801f101c0c04001801a02940308019078e00bc02a8441087a110c1b6801d0396004c3f1898f0bba0f841ef812f0aea135c26189cb00720ad43d8800f01f20c1405f823f000201e2009c00d014a00641e3802f08820dcc2218013131e015c265802d09b211ac2f1812f024a125c28282f3127e266442484a512ce1894481405788820dcc21e846880ab27342208373088609cc03a8a3504060bcc041402f878e0034052801908820b8c4c7402d870e11941dd80d480330f1c016800d014a072c00c8427038213642ee85e50aea16f4017897508ea109c4ba83d7078e00dc1f1812906c2272422a838500ba030c02b402f8032141c0524019878e0034030801d014a072c01b81c109b217742ef857500aa00bc0eb801900e60e1c05b818a80e7103402384c5104a01cc30182cb0f0100661828107021a274400c8387044e02f202ac03707aa2b0402a89cb025206fc26b836108aa263a030c01d014a00340ec874f005f011c18f84e1038200ba016c00d006e0b8c064819c803b02940068037139a1094248810b078e246400e819d03162b0406381ab146e28d4172807a803b00340528375003a11041e389cd021624640198491084a23f44c78309025e04940bc80f101f608fc0d5401d801a02942208375021624641e38491084a273401681bd037e075c0dd832b0cb606ac1b3838d077e263c171834702620bcc09289b500c226640aa84d70362069c49f80f31056033c4d183ad003a25ea064c361018f0d941b740a58022003203dc04905c6) (ReplayFast.packedGroup 5 0xd0c00884951592005c0eb81b3000a06a4085831d15a60b6c1a382190631005e002882306e60dd401981a900d60c72008c6b5000a208c02384930022054c1724011800a00d2007c0290012000c00c801d0992001402d84eb09fa15ec2d08041017a0adc07e83e306da00dc1058ac480130044023842b00120e4c003801909921ad401480270092004400c80030992001c00d806d008e10ac004894b0052007c15180210726009c007803b0106005c3a0827308a601ca014c4870075005e00386b5099213ac2bd802b00510046003800d800600ec01f80190082007c04b80128007000c0068491008e0114027800502d206b400880ab002d011602080190002016c05c4035814a20a4068400d85c20f1c0068477131d00360238423078e0034225805906ea00b41708034805b001413e808513a600b201ac0a700962632006c047078e108c26a800d008a01dc503803505ca0b840cf811701ee26340a580a7005900361e3804d08820032026c0470846111417083c7008e0d940564049814e064a023c04d008e125423a8071009101360238475045a141c1c4847500930f1c03089a0808f019c00084210032010412280ab090a17242bd85fb0062000c02340298576072c0144043807e0104031803080571ad42fa85bd0056239a017c2650ffd00ae35a85f50b5a03f400283e306da16ac1cf815d0726012408c802e802b02e400a4029804600a418d8301011e0b02014c029097e008c034823704ed00a601183010926086c49a833904a5008e18084f5158d005e1e3847712a9003e1e8800508160ff41254007809a1244003400b8a560102003c04d000e072c02c800b010e10942248375001e0c0c00b8845021200aa00bc04d000e072c043842508920dd402c8055001d001e01484890086008c0038135001e029c02f8769002e014202fc4e1099213ac1f7807e8087003c027800f09c200a41818019007a132430084eb003e0aac0214055828200aa021c28b0b2615bc021404d80160092011c00b009e0d0c0114047803e063c0204043853e2692015c03304420d8c24083bf02f900a6005803e804b11dc1e3802b03ba2552011c30300fa00140c4830300fa008c04082c91089003e03e800e800f002c1818007016206a44364007810e00940038562801f003c04480a9016602d405b827b0139003e18184f3004a003c048809d01360f141d540258606087c17d82f9097e2712007c0230606020401280a1030a09cc01982fb001e045c05d402589ea001e0d18006804701ec041809a802f04d42dc807c8017009400b84f5060613cc02180050136011c1de800b0b160be41218166802f)) (q (ReplayFast.packedGroup 3 0xec01f8013099202341458ac50002000c400802f0922109414d400b8002002c11684750002001c002800b078e1094248826700b2000c016807480170004003810b007211040018057052e0f1c4bd40078146002c0038019007e138426481b50be5002e027804300310006001802506b6000c012802300b61ad400081ef0032005400084c700b613f44ef800a8013000c01e4007800e1ad2001c027001a000c053800900b6006401084c907fa16e416e8135026e028c0298012801b00240184003801e000c006400f80ba003c2648018801f000c051800510460db4004805b007616ac04582e48007003c18280030d6a) (ReplayFast.packedGroup 1 0x8400280010006058c01d8003000a008c01e801300b600642648092800b00240518007000a002c04f86b50032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16408 : (runProg 6 (evenMask 217) (s16408,get4 s16408 0) p16408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h108 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s16408 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6083 u40 40),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z968 u84 84),(R u62 Z2358 62),Z3915⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6927 u40 40),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1174 71),(R (R u117 Z2770 117) u125 125),(R (R Z4910 u84 84) u102 102)⟩,⟨⟨Z457,(R Z7276 u52 52),Z457,Z457⟩,(R u126 Z1535 126),Z3326,(R (R (R Z5141 u84 84) u102 102) u112 112)⟩,⟨⟨(R u7 Z725 7),(R Z7738 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1788,Z3589,(R (R (R Z5463 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z6759 u40 40),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1067 117),(R u57 Z2509 57),(R (R Z4146 u84 84) u102 102)⟩,⟨⟨(R u7 Z308 7),(R Z7011 u40 40),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1235,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),Z4971⟩,⟨⟨(R u76 Z580 76),(R Z7418 u40 40),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1591,Z3386,(R (R Z5197 u90 90) u102 102)⟩,⟨⟨(R u76 Z785 76),(R (R Z7825 u40 40) u52 52),(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z1948 u40 40),Z3654,(R (R (R Z5558 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6864 u40 40),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1110,Z2602,Z4232⟩,⟨⟨(R u71 Z331 71),(R Z7063 u40 40),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1358,(R u121 Z2963 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z631,(R Z7482 u40 40),Z631,Z631⟩,Z1639,Z3447,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨(R u65 Z847 65),(R u71 Z2021 71),Z3776,(R (R (R (R Z5662 u63 63) u100 100) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1137 7),Z2649,(R (R Z4528 u102 102) u112 112)⟩,⟨⟨(R u71 Z368 71),(R Z7166 u40 40),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u76 Z1426 76),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R Z677 u30 30),(R Z7607 u40 40),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u65 Z1692 65),Z3519,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨(R Z915 u90 90),(R u108 (R u106 Z2177 106) 108),Z3861,(R (R (R Z5806 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6475 u40 40),(R u1 Z12 1),(R u1 Z12 1)⟩,Z976,Z2401,(R Z3967 u124 124)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6941 u40 40),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u56 Z1195 56),(R u62 (R u56 Z2787 56) 62),(R Z4926 u102 102)⟩,⟨⟨(R u106 Z473 106),(R Z7297 u28 28),(R u106 Z473 106),(R u106 Z473 106)⟩,(R u126 Z1546 126),Z3351,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z7752 u28 28) u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1815 u100 100) u107 107),Z3610,(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6804 u52 52),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1079,(R u121 Z2542 121),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u71 Z318 71),(R Z7028 u40 40),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u57 Z1248 57),(R u57 Z2938 57),Z4983⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z7437,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R Z1604 u127 127),Z3413,(R Z5215 u112 112)⟩,⟨(R u76 Z796 76),(R u7 Z1992 7),Z3672,(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6876 u40 40) u52 52),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1118,(R Z2611 u122 122),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z335 7),(R Z7077 u40 40),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1372,(R u62 (R u57 Z2972 57) 62),(R Z5065 u84 84)⟩,⟨⟨Z644,(R Z7512 u28 28),Z644,Z644⟩,Z1646,Z3470,(R (R Z5302 u63 63) u127 127)⟩,⟨Z859,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3783,(R (R (R Z5697 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6900,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),Z2661,(R Z4624 u112 112)⟩,⟨⟨Z387,(R Z7200 u52 52),Z387,Z387⟩,(R Z1469 u30 30),(R u62 Z3191 62),(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z703 u110 110),Z7636,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u65 Z1700 65),Z3528,(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127)⟩,⟨Z922,Z2295,Z3866,(R (R (R Z5822 u63 63) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6679 u40 40),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1023,(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z4080 u102 102)⟩,⟨⟨Z269,(R Z6966 u40 40),Z269,Z269⟩,Z1210,(R u126 (R u117 Z2803 117) 126),(R (R Z4941 u90 90) u102 102)⟩,⟨⟨(R Z514 u12 12),Z7308,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1574,Z3357,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨Z758,(R (R Z7762 u28 28) u40 40),Z758,Z758⟩,(R (R (R Z1844 u40 40) u44 44) u52 52),Z3616,(R (R (R Z5508 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6824 u40 40),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1100 u30 30),(R u121 (R u117 Z2551 117) 121),Z4195⟩,⟨⟨(R u71 Z322 71),Z7037,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1279 121),(R u57 Z2944 57),(R (R Z5003 u102 102) u107 107)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z7454,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3424,Z5241⟩,⟨Z811,(R u7 Z1997 7),Z3733,(R (R (R Z5624 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6887,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1124,(R Z2634 u52 52),(R Z4327 u102 102)⟩,⟨⟨(R u7 Z340 7),Z7119,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1384,(R u57 Z3022 57),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z650,(R (R Z7529 u28 28) u52 52),Z650,Z650⟩,Z1652,Z3495,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩,⟨Z879,Z2083,Z3827,(R (R Z5732 u102 102) u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6912 u40 40),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1158 71),Z2665,(R Z4651 u112 112)⟩,⟨⟨(R u65 Z421 65),(R Z7243 u40 40),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1481,(R u126 Z3208 126),(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z7696 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1724,Z3545,(R Z5420 u102 102)⟩,⟨Z938,Z2320,Z3875,(R (R (R Z5842 u63 63) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6726 u40 40),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u117 Z1056 117),(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z294,Z6983,Z294,Z294⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2851 u53 53) u63 63),Z4958⟩,⟨⟨(R u76 Z520 76),(R Z7378 u40 40),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1581,Z3378,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨Z778,(R (R Z7789 u40 40) u52 52),Z778,Z778⟩,(R u117 Z1914 117),Z3644,(R Z5534 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6839 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1104,(R Z2584 u52 52),(R Z4212 u102 102)⟩,⟨⟨(R u71 Z327 71),Z7055,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1311 u28 28) u30 30),(R u121 Z2956 121),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z621,(R Z7469 u40 40),Z621,Z621⟩,Z1634,Z3441,(R Z5260 u102 102)⟩,⟨(R u1 Z825 1),(R u71 Z2013 71),Z3759,(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z6891 u28 28),Z88,Z88⟩,Z1128,Z2644,(R (R Z4472 u100 100) u102 102)⟩,⟨⟨(R u71 Z363 71),(R Z7147 u40 40),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1390,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z5077 u84 84) u90 90) u102 102)⟩,⟨⟨Z654,(R Z7583 u40 40),Z654,Z654⟩,Z1657,Z3503,(R (R Z5365 u90 90) u102 102)⟩,⟨Z909,(R u121 (R u106 Z2119 106) 121),Z3854,(R (R (R (R Z5752 u63 63) u102 102) u124 124) u127 127)⟩⟩,⟨⟨⟨Z194,Z6921,Z194,Z194⟩,(R u71 Z1167 71),(R u117 Z2761 117),(R (R (R Z4732 u63 63) u124 124) u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z7252 u28 28) u40 40),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1497 u125 125),Z3318,(R (R Z5125 u84 84) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z7716 u52 52),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1767,Z3568,(R (R Z5443 u100 100) u102 102)⟩,⟨Z958,(R (R Z2345 u110 110) u125 125),Z3879,(R Z6011 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6215 u40 40),(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u62 Z2362 62),Z3919⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6936 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z1175 71),(R (R u117 Z2771 117) u125 125),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z7285 u40 40) u52 52),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u126 Z1536 126),Z3333,(R (R Z5142 u84 84) u102 102)⟩,⟨⟨(R u71 Z733 71),(R Z7740 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1791,Z3591,(R (R Z5474 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6774 u40 40),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1070,(R u121 Z2535 121),(R (R Z4147 u84 84) u102 102)⟩,⟨⟨(R u7 Z314 7),(R Z7017 u40 40),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1239 57),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z4972 u112 112)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z7427,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,Z1600,Z3388,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨Z787,(R (R Z7846 u40 40) u52 52),Z787,Z787⟩,(R Z1950 u40 40),Z3656,(R (R Z5565 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6867 u52 52),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1112,Z2605,(R Z4260 u90 90)⟩,⟨⟨(R u71 Z332 71),(R Z7072 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1363 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5056 u63 63) u124 124) u127 127)⟩,⟨⟨Z632,(R Z7491 u28 28),Z632,Z632⟩,Z1641,Z3454,(R (R Z5291 u63 63) u127 127)⟩,⟨(R u65 Z849 65),(R u71 Z2022 71),Z3778,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6896 u40 40),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),Z2652,(R Z4531 u102 102)⟩,⟨⟨(R u71 Z369 71),Z7173,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨Z683,(R Z7613 u40 40),Z683,Z683⟩,(R u65 Z1694 65),Z3521,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R u106 Z2187 106) u110 110) u122 122),Z3862,(R (R (R Z5810 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6495 u28 28),(R u1 Z13 1),(R u1 Z13 1)⟩,Z982,Z2402,Z4056⟩,⟨⟨Z247,Z6948,Z247,Z247⟩,(R u56 Z1197 56),(R u62 Z2789 62),Z4929⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z7298,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,(R Z1547 u90 90),Z3352,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z7754 u28 28) u40 40),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1816 u100 100) u107 107),Z3611,(R (R (R Z5493 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6808 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1082,(R u121 (R u117 Z2544 117) 121),(R (R Z4164 u84 84) u112 112)⟩,⟨⟨(R u71 Z319 71),(R (R Z7029 u40 40) u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1274 121),(R u57 Z2939 57),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u76 Z589 76),(R Z7446 u28 28),(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z1605 u127 127),Z3415,(R Z5224 u102 102)⟩,⟨Z798,(R u7 Z1993 7),Z3675,(R (R (R Z5586 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1119,(R Z2612 u122 122),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z336 7),(R Z7090 u40 40),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1375,Z3018,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨Z646,(R Z7517 u40 40),Z646,Z646⟩,Z1649,Z3471,(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨Z864,(R (R (R Z2079 u100 100) u102 102) u120 120),Z3789,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127)⟩⟩,⟨⟨⟨Z141,Z6901,Z141,Z141⟩,(R u7 Z1146 7),Z2662,Z4627⟩,⟨⟨(R u1 Z389 1),(R Z7210 u40 40),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1470 u30 30),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5104 u84 84) u102 102)⟩,⟨⟨(R Z704 u110 110),(R Z7668 u40 40),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u65 Z1701 65),Z3530,(R (R Z5406 u90 90) u124 124)⟩,⟨Z924,Z2310,Z3868,(R (R Z5827 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6683 u40 40) u52 52),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1044,(R (R Z2451 u112 112) u127 127),Z4092⟩,⟨⟨Z270,(R Z6969 u52 52),Z270,Z270⟩,Z1222,(R u126 (R u117 Z2807 117) 126),(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R Z515 u12 12),Z7309,(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1578 u63 63),Z3372,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨⟨Z762,(R (R Z7766 u28 28) u52 52),Z762,Z762⟩,Z1871,Z3619,(R Z5509 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6829 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1101 u30 30),Z2560,Z4196⟩,⟨⟨(R u71 Z324 71),Z7038,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1280 121),(R u57 Z2946 57),(R Z5006 u102 102)⟩,⟨⟨(R u76 Z593 76),(R Z7456 u40 40),(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3425,(R Z5245 u124 124)⟩,⟨(R u1 Z814 1),(R u71 Z2007 71),Z3735,(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6888,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1125,Z2640,Z4340⟩,⟨⟨(R u7 Z342 7),Z7120,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1387,(R u57 Z3032 57),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z651,(R Z7547 u40 40),Z651,Z651⟩,Z1653,Z3498,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩,⟨Z882,(R u57 Z2095 57),Z3828,(R (R (R Z5736 u102 102) u112 112) u124 124)⟩⟩,⟨⟨⟨Z164,Z6918,Z164,Z164⟩,(R u71 Z1161 71),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u65 Z424 65),Z7247,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1487,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z5119 u84 84)⟩,⟨⟨(R u7 Z713 7),Z7698,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u106 Z1746 106),Z3550,(R Z5424 u112 112)⟩,⟨Z940,Z2336,Z3876,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6743 u40 40),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u117 Z1058 117),(R (R Z2477 u44 44) u64 64),(R Z4129 u84 84)⟩,⟨⟨(R Z295 u102 102),(R Z6992 u28 28),(R Z295 u102 102),(R Z295 u102 102)⟩,(R Z1232 u120 120),(R u117 Z2863 117),(R Z4959 u112 112)⟩,⟨⟨(R Z545 u107 107),Z7404,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1582,Z3382,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨(R Z779 u12 12),(R Z7809 u40 40),(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z1919 u102 102),Z3645,(R (R Z5535 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6843 u28 28) u40 40),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1105,(R Z2586 u52 52),Z4223⟩,⟨⟨(R u71 Z328 71),(R Z7058 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1312 u28 28),(R u121 Z2957 121),(R Z5036 u112 112)⟩,⟨⟨Z625,(R Z7472 u52 52),Z625,Z625⟩,Z1635,Z3443,(R (R Z5261 u102 102) u112 112)⟩,⟨(R u65 Z840 65),(R u71 Z2016 71),Z3760,(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6892,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,Z2645,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨(R u71 Z365 71),(R Z7150 u52 52),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1391,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨Z657,(R Z7586 u52 52),Z657,Z657⟩,(R u1 Z1663 1),Z3505,(R (R (R Z5366 u90 90) u102 102) u112 112)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2126 121),Z3858,(R (R (R Z5795 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6922 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1169 71),(R (R u117 Z2766 117) u125 125),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z436,(R (R Z7255 u28 28) u52 52),Z436,Z436⟩,(R Z1498 u125 125),Z3319,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z7725 u40 40) u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1768,Z3570,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩,⟨(R Z964 u84 84),(R (R Z2346 u110 110) u125 125),Z3881,Z6029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6383 u40 40),(R u1 Z6 1),(R u1 Z6 1)⟩,Z971,(R u62 Z2364 62),Z3923⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6937,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1182,(R u62 (R u56 Z2783 56) 62),(R Z4915 u84 84)⟩,⟨⟨(R u76 Z467 76),(R Z7286 u40 40),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u126 Z1541 126),Z3335,(R (R (R Z5146 u84 84) u102 102) u124 124)⟩,⟨⟨(R u71 Z740 71),(R (R Z7743 u28 28) u40 40),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1803,Z3606,(R (R (R Z5480 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6788 u40 40),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u121 (R u117 Z2538 117) 121),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u7 Z315 7),(R Z7020 u52 52),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1242 57),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z7434 u28 28),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R Z1601 u127 127),Z3390,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨(R u76 Z790 76),Z1977,Z3663,(R (R (R Z5571 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6869 u40 40),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1114,(R Z2607 u122 122),(R (R Z4271 u90 90) u102 102)⟩,⟨⟨(R u71 Z333 71),Z7073,(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1364 u28 28),(R u62 (R u57 Z2966 57) 62),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z635,(R Z7496 u40 40),Z635,Z635⟩,Z1642,Z3458,(R (R (R Z5297 u63 63) u112 112) u127 127)⟩,⟨(R u65 Z851 65),(R u71 Z2023 71),Z3780,(R (R (R Z5686 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1141 7),Z2656,(R (R (R Z4551 u63 63) u102 102) u127 127)⟩,⟨⟨(R u71 Z370 71),Z7195,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1447,(R u62 Z3181 62),(R (R Z5091 u84 84) u102 102)⟩,⟨⟨(R Z701 u110 110),(R Z7616 u52 52),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u65 Z1695 65),Z3522,(R (R Z5390 u90 90) u112 112)⟩,⟨Z917,Z2207,Z3863,(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6551 u28 28) u40 40),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z992 u28 28) u52 52),(R (R (R Z2448 u107 107) u112 112) u127 127),Z4064⟩,⟨⟨Z267,(R Z6954 u40 40),Z267,Z267⟩,(R u56 Z1200 56),(R u62 Z2790 62),(R Z4930 u112 112)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z7300,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,Z1553,Z3353,(R (R Z5165 u84 84) u112 112)⟩,⟨⟨(R u71 Z749 71),(R (R Z7760 u28 28) u40 40),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1817 u107 107),Z3613,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6813 u40 40),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1088,(R u121 Z2548 121),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u71 Z320 71),(R Z7030 u40 40),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1276 121),(R u57 Z2941 57),(R (R Z4991 u100 100) u102 102)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z7448 u28 28) u40 40),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1606,Z3418,(R Z5236 u102 102)⟩,⟨(R u76 Z801 76),(R u7 Z1995 7),Z3677,(R (R (R Z5597 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6885,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1121,Z2613,Z4315⟩,⟨⟨(R u7 Z337 7),Z7099,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1376,(R u57 Z3020 57),(R Z5067 u84 84)⟩,⟨⟨Z647,(R Z7520 u52 52),Z647,Z647⟩,Z1650,Z3472,(R (R Z5316 u90 90) u102 102)⟩,⟨Z875,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3823,(R Z5726 u102 102)⟩⟩,⟨⟨⟨Z160,Z6902,Z160,Z160⟩,(R u7 Z1148 7),Z2663,Z4628⟩,⟨⟨(R u1 Z398 1),(R Z7222 u40 40),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1472 u30 30),(R u126 Z3201 126),(R (R Z5108 u84 84) u112 112)⟩,⟨⟨Z705,(R (R Z7692 u28 28) u40 40),Z705,Z705⟩,Z1712,Z3531,(R (R (R Z5407 u63 63) u90 90) u127 127)⟩,⟨Z928,Z2316,Z3873,(R (R Z5831 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6713,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1046 u53 53),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z4125 u84 84) u90 90)⟩,⟨⟨Z287,(R Z6980 u52 52),Z287,Z287⟩,(R Z1229 u84 84),(R u126 Z2816 126),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z518 u12 12),Z7332,(R Z518 u12 12),(R Z518 u12 12)⟩,(R Z1579 u63 63),Z3373,(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127)⟩,⟨⟨Z773,(R Z7777 u40 40),Z773,Z773⟩,(R Z1897 u53 53),Z3620,(R (R (R Z5531 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z6834 u40 40),Z35,Z35⟩,(R Z1102 u30 30),(R Z2581 u52 52),Z4200⟩,⟨⟨(R u71 Z325 71),Z7045,(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1282 u90 90),(R u57 Z2947 57),(R (R (R Z5011 u63 63) u102 102) u127 127)⟩,⟨⟨Z599,Z7461,Z599,Z599⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3427,(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨(R u1 Z817 1),(R u71 Z2010 71),Z3737,(R Z5633 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6889,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1126,Z2642,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z7132 u28 28) u40 40),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1388,(R u121 Z3059 121),(R (R Z5074 u84 84) u90 90)⟩,⟨⟨Z652,(R (R Z7559 u40 40) u52 52),Z652,Z652⟩,Z1654,Z3500,(R (R (R Z5352 u90 90) u100 100) u102 102)⟩,⟨Z887,(R u121 (R u106 Z2115 106) 121),Z3829,(R (R (R (R Z5737 u63 63) u102 102) u112 112) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6919,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u71 Z1163 71),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z7248 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1495 u125 125),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z5120 u84 84) u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z7707 u40 40),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u106 Z1758 106),Z3564,(R Z5429 u124 124)⟩,⟨Z942,(R (R Z2342 u110 110) u125 125),Z3877,(R (R (R Z5862 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6745,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u117 Z1062 117),(R (R (R Z2480 u40 40) u44 44) u64 64),(R Z4131 u84 84)⟩,⟨⟨(R Z296 u102 102),(R (R Z6996 u28 28) u40 40),(R Z296 u102 102),(R Z296 u102 102)⟩,(R (R Z1233 u84 84) u120 120),(R u117 Z2864 117),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z7406 u40 40),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1585,Z3384,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R Z7810 u40 40) u52 52),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1931,Z3647,(R Z5536 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6851 u40 40),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1106,Z2596,(R Z4228 u112 112)⟩,⟨⟨(R u71 Z329 71),Z7059,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1314 u28 28) u30 30),(R u121 Z2961 121),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨Z628,(R Z7480 u40 40),Z628,Z628⟩,Z1637,Z3445,(R Z5262 u102 102)⟩,⟨(R u65 Z843 65),(R u71 Z2018 71),Z3762,(R (R (R Z5652 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6893,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),Z2646,(R Z4523 u102 102)⟩,⟨⟨(R u71 Z366 71),(R Z7153 u40 40),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1392,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨Z663,(R Z7588 u28 28),Z663,Z663⟩,(R u1 Z1672 1),Z3512,(R (R Z5367 u90 90) u102 102)⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2128 121),Z3859,(R (R Z5796 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6923,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1171 71),(R (R u117 Z2767 117) u125 125),(R Z4906 u84 84)⟩,⟨⟨Z440,(R Z7267 u40 40),Z440,Z440⟩,(R Z1499 u125 125),Z3321,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z7734 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1770,Z3572,(R Z5456 u102 102)⟩,⟨(R Z966 u84 84),(R u62 Z2351 62),(R Z3903 u84 84),Z6031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6431 u40 40),(R u1 Z7 1),(R u1 Z7 1)⟩,Z973,(R u62 Z2368 62),(R Z3939 u107 107)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6939,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1193,(R u62 (R u56 Z2786 56) 62),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z7294,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,(R u126 Z1542 126),Z3339,(R (R (R (R Z5147 u63 63) u84 84) u102 102) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z7749 u28 28) u40 40),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1813 u100 100) u107 107),Z3609,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6796 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1077,(R u121 Z2541 121),(R Z4160 u84 84)⟩,⟨⟨(R u7 Z317 7),(R Z7025 u52 52),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u57 Z1245 57),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R Z4980 u102 102)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z7435,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R Z1602 u127 127),Z3412,(R Z5211 u102 102)⟩,⟨(R u76 Z795 76),(R u7 Z1990 7),Z3670,(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6875 u40 40),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1115,(R Z2608 u122 122),(R (R Z4272 u90 90) u102 102)⟩,⟨⟨Z334,Z7075,Z334,Z334⟩,Z1369,(R u62 (R u57 Z2970 57) 62),(R (R Z5062 u84 84) u102 102)⟩,⟨⟨Z641,(R Z7499 u52 52),Z641,Z641⟩,Z1643,Z3469,(R Z5301 u124 124)⟩,⟨(R u65 Z853 65),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z3782,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6899 u52 52),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1143 7),Z2660,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨Z386,(R Z7197 u40 40),Z386,Z386⟩,Z1461,(R u62 Z3182 62),(R (R Z5095 u84 84) u112 112)⟩,⟨⟨(R Z702 u110 110),(R (R Z7625 u40 40) u52 52),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u65 Z1698 65),Z3524,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩,⟨Z919,(R Z2210 u44 44),Z3864,(R Z5817 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6635 u40 40),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z996 u28 28) u52 52),(R (R Z2449 u107 107) u112 112),Z4068⟩,⟨⟨Z268,(R Z6961 u28 28),Z268,Z268⟩,Z1203,(R u62 Z2792 62),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u106 Z484 106),(R Z7302 u40 40),(R u106 Z484 106),(R u106 Z484 106)⟩,Z1554,Z3355,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1822,Z3615,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6816 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1098 u30 30),(R u121 (R u117 Z2550 117) 121),(R Z4191 u90 90)⟩,⟨⟨(R u71 Z321 71),(R Z7036 u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1277 121),(R u57 Z2942 57),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z7451 u28 28) u52 52),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,Z1614,Z3422,(R Z5240 u112 112)⟩,⟨(R Z808 u112 112),(R u7 Z1996 7),Z3716,(R Z5600 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6886,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1123,Z2632,Z4316⟩,⟨⟨(R u7 Z339 7),(R Z7102 u40 40),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1378,(R u57 Z3021 57),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z649,(R (R Z7526 u28 28) u40 40),Z649,Z649⟩,Z1651,Z3489,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨Z877,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z3824,(R (R (R Z5731 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6907 u28 28),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u7 Z1149 7),Z2664,(R (R Z4645 u63 63) u127 127)⟩,⟨⟨(R u65 Z418 65),Z7239,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1475,(R u126 Z3203 126),(R (R Z5113 u84 84) u124 124)⟩,⟨⟨(R u7 Z707 7),(R (R Z7695 u28 28) u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1713,Z3534,(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127)⟩,⟨Z935,Z2318,Z3874,(R (R (R Z5837 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6721 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1054,(R (R Z2453 u107 107) u127 127),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z290,(R Z6982 u28 28),Z290,Z290⟩,(R (R Z1230 u84 84) u120 120),Z2825,(R Z4955 u102 102)⟩,⟨⟨Z519,(R (R Z7357 u28 28) u40 40),Z519,Z519⟩,Z1580,Z3375,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨Z774,(R Z7780 u52 52),Z774,Z774⟩,(R u117 Z1911 117),Z3642,(R (R Z5533 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6837 u52 52),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1103,(R Z2582 u52 52),(R Z4211 u102 102)⟩,⟨⟨(R u71 Z326 71),(R Z7048 u40 40),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1310 u28 28) u30 30),(R u121 Z2955 121),(R Z5023 u107 107)⟩,⟨⟨Z609,(R Z7463 u40 40),Z609,Z609⟩,Z1633,Z3428,(R (R Z5259 u102 102) u107 107)⟩,⟨(R u1 Z823 1),(R u71 Z2012 71),Z3756,(R (R (R Z5637 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6890,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1127,Z2643,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z7135 u28 28) u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1389,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z653,(R Z7578 u28 28),Z653,Z653⟩,Z1655,Z3501,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127)⟩,⟨Z897,(R u121 (R u106 Z2117 106) 121),Z3830,(R (R (R Z5742 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6920,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u71 Z1165 71),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R Z4731 u63 63) u124 124) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z7249 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1496 u125 125),Z3317,(R Z5121 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z7713 u40 40),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1761 u100 100) u102 102),Z3566,(R Z5431 u100 100)⟩,⟨Z943,(R (R Z2344 u110 110) u125 125),Z3878,(R (R (R Z5868 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6757,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u117 Z1064 117),Z2507,(R Z4136 u84 84)⟩,⟨⟨(R Z298 u102 102),(R (R Z6999 u28 28) u52 52),(R Z298 u102 102),(R Z298 u102 102)⟩,(R (R Z1234 u84 84) u120 120),(R (R Z2876 u120 120) u127 127),(R Z4968 u102 102)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z7416,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,Z1590,Z3385,(R Z5195 u90 90)⟩,⟨⟨(R Z783 u12 12),(R Z7824 u40 40),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1945 u40 40),Z3649,(R (R (R Z5541 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6858 u40 40),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1108,Z2598,Z4231⟩,⟨⟨(R u71 Z330 71),Z7061,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1341,(R u121 Z2962 121),(R (R (R Z5041 u63 63) u112 112) u127 127)⟩,⟨⟨Z629,(R (R Z7481 u40 40) u52 52),Z629,Z629⟩,Z1638,Z3446,(R (R (R Z5267 u63 63) u102 102) u127 127)⟩,⟨(R u65 Z845 65),(R u71 Z2019 71),Z3763,(R (R (R Z5656 u100 100) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6894,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),Z2647,(R Z4524 u102 102)⟩,⟨⟨(R u71 Z367 71),(R (R Z7165 u40 40) u52 52),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1393,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R Z676 u30 30),(R (R Z7592 u28 28) u40 40),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u65 Z1689 65),Z3517,(R (R (R (R Z5372 u63 63) u90 90) u102 102) u127 127)⟩,⟨(R (R Z914 u84 84) u90 90),(R u108 (R u106 Z2164 106) 108),Z3860,(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6925,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1172 71),(R (R u117 Z2769 117) u125 125),(R Z4907 u84 84)⟩,⟨⟨Z446,(R Z7273 u40 40),Z446,Z446⟩,(R u126 Z1530 126),Z3324,(R (R Z5140 u84 84) u102 102)⟩,⟨⟨(R u7 Z723 7),(R (R Z7736 u28 28) u40 40),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1773,Z3579,(R (R Z5457 u102 102) u112 112)⟩,⟨(R Z967 u84 84),(R u62 Z2356 62),(R Z3911 u90 90),Z6059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16408 ok16408)
