import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328481320) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 14227767372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 6493929530858903093260) (lf 119310502125765) (lf 119310502125765)) (lf 1007735)) (node (node (lf 79791760605869320014209030) (lf 17046683672) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 1117002666804346952) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7453367393773962166294) (lf 14295916739) (lf 14295916739)) (lf 140204310257855)) (node (node (lf 1187977) (lf 1026906484061798428) (lf 1187977) (lf 1187977)) (node (lf 16644571321) (lf 1144050653250650208) (lf 16644571321) (lf 16644571321)) (node (lf 14966939803) (lf 882806693175001126) (lf 14966939803) (lf 14966939803)) (lf 3244331)) (node (node (lf 10537361549) (lf 126450951569448) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 134704670769240) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 1071965575314260038) (lf 131407143526567) (lf 131407143526567)) (lf 3408225))) (node (node (node (lf 1597573) (lf 1138784) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 15301640278) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 972878683977744396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1728691)) (node (node (lf 1155085) (lf 6443155480) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1026930673317609544) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 972859989864153110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761)) (node (node (lf 12013723795) (lf 704552) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 1103490769752735756) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 8191327237512327004198) (lf 14832803997) (lf 14832803997)) (lf 3277119)) (node (node (lf 4228112407) (lf 7379535393577343860780) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 738665112659066888) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 7453376426261984362564) (lf 66527500754985) (lf 66527500754985)) (lf 3359083))) (node (node (node (lf 4630585349) (lf 116553870311435) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 139653412798566) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 8191102047635353419796) (lf 1695823) (lf 1695823)) (lf 2040055)) (node (node (lf 647185) (lf 7379472334386467536924) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 139646433230924) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 828755800930730020) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 116558702747780) (lf 109956263641128) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114341567) (lf 1103500667102363686) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 8781541985277836836906) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260743)) (node (node (lf 10604478608) (lf 8486529189186280128556) (lf 10604478608) (lf 10604478608)) (node (lf 98531217821735768159698950) (lf 855758702970912776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176132714901618730) (lf 936857581124190278) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3424633))) (node (node (node (lf 73735) (lf 5771690008) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 8412616123096857378880) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 828753600967917590) (lf 14966972619) (lf 14966972619)) (lf 1007675)) (node (node (lf 1695879) (lf 8486403079600620503068) (lf 1695879) (lf 1695879)) (node (lf 12416508055) (lf 1026937270387376212) (lf 12416508055) (lf 12416508055)) (node (lf 66526426767385) (lf 7969885242734605287460) (lf 66526426767385) (lf 66526426767385)) (lf 3375389)) (node (node (lf 10404098780955983101962) (lf 1026937269984591912) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421873) (lf 1103500668712976446) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076771388835266596) (lf 8781560002974881234992) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375445)) (node (node (lf 12013854883) (lf 12885606464) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 6051198665889813790732) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 8781623070961850581072) (lf 17114718439) (lf 17114718439)) (lf 3408255)))) (node (node (node (node (lf 548869) (lf 12483354682) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 15435874380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 6272586616372495335436) (lf 119310502125705) (lf 119310502125705)) (lf 1007699)) (node (node (lf 900799099506311300) (lf 954873077803057176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 8412670170690432434248) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 7969885235038023893014) (lf 1744981) (lf 1744981)) (lf 140204243140798)) (node (node (lf 1712273) (lf 864785690750451752) (lf 1712273) (lf 1712273)) (node (lf 105016045559979) (lf 1117018059967381604) (lf 105016045559979) (lf 105016045559979)) (node (lf 122060556288154) (lf 972878685722574886) (lf 122060556288154) (lf 122060556288154)) (lf 3391789)) (node (node (lf 10537312397) (lf 102266124582956) (lf 10537312397) (lf 10537312397)) (node (lf 15235375299) (lf 6272523563778688778248) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 1071967774337515594) (lf 131407143297191) (lf 131407143297191)) (lf 3539297))) (node (node (node (lf 1597575) (lf 1106026) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 17046683734) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 891789699013197836) (lf 44535388921869) (lf 44535388921869)) (lf 958549)) (node (node (lf 81000833945388945089052676) (lf 125351037239320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 9371981927318366765128) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 7453250302382673575962) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 868392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 972858891627593748) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 8781650069469870669862) (lf 69825498701903) (lf 69825498701903)) (lf 3440961)) (node (node (lf 1302679) (lf 900814489246040108) (lf 1302679) (lf 1302679)) (node (lf 125908377182341) (lf 7969741112153366380552) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 7674755369545411149892) (lf 57731139051561) (lf 57731139051561)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 139646433067019) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 900822185156345914) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 101165002719252) (lf 7449747535) (lf 7449747535)) (lf 2039929)) (node (node (lf 647199) (lf 10469605404) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 1144039658134208588) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 7010555471708161441828) (lf 53332287348761) (lf 53332287348761)) (lf 3162391)) (node (node (lf 84023517438318590189256710) (lf 1026930672914726952) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325087) (lf 1103490771766001706) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 972870984980430890) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 12886179984) (lf 1116987273641803820) (lf 12886179984) (lf 12886179984)) (node (lf 927851487757353094) (lf 882780300735184904) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742765) (lf 999907975907491910) (lf 7315742765) (lf 7315742765)) (lf 3539321))) (node (node (node (lf 1122439) (lf 11543085080) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 9150539929242110165056) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 8781397859094644441110) (lf 16040845519) (lf 16040845519)) (lf 2007277)) (node (node (lf 7600842271574581133446) (lf 85768350040092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819259543) (lf 125351037239382) (lf 12819259543) (lf 12819259543)) (node (lf 136354006204616) (lf 8191264186018032074788) (lf 136354006204616) (lf 136354006204616)) (lf 3522845)) (node (node (lf 102814874558611) (lf 125351037157416) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559225) (lf 1103496271069052996) (lf 12953559225) (lf 12953559225)) (node (lf 1099008066820260004) (lf 8781623053369664536624) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490133)) (node (node (lf 1351717) (lf 12885770304) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 828743704692031500) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718383) (lf 1071978764487688286) (lf 17114718383) (lf 17114718383)) (lf 196615)))) (node (node (node (node (lf 286739) (lf 12885426187) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 14227783764) (lf 15503515811) (lf 15503515811)) (node (lf 119311039013001) (lf 828753600296828940) (lf 119311039013001) (lf 119311039013001)) (lf 2007267)) (node (node (lf 106507) (lf 116553870311448) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1035937872303800392) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 7969903249436533407766) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195139)) (node (node (lf 1812111379) (lf 1026915279751708712) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221098) (lf 1144050653250650218) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321749) (lf 7674737338654227218470) (lf 6510321749) (lf 6510321749)) (lf 3211569)) (node (node (lf 14832345229) (lf 116559775957036) (lf 14832345229) (lf 14832345229)) (node (lf 55531042054213) (lf 8191029983444245594120) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 999917876880851032) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457381))) (node (node (node (lf 1335443) (lf 16643981323) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 16643981408) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162629) (lf 972854492306014220) (lf 59928820162629) (lf 59928820162629)) (lf 8523817079)) (node (node (lf 95118293082253) (lf 10469310492) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 1117009263874179148) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 7674737332057157451802) (lf 47834326425623) (lf 47834326425623)) (lf 3244301)) (node (node (lf 10182981044251920580612) (lf 1026922976333217832) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11732696719620923834398) (lf 134702523777060) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17114587343) (lf 891813892698193962) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 12819095707) (lf 1026915279751970860) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 6494019600652427411464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 972885278631592004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 136348502523990) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 954865382698156090) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 972858890352525332) (lf 6375989319) (lf 6375989319)) (lf 1693419988130267224)) (node (node (lf 1187975) (lf 126454307012636) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 116554675699796) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 8781442902787499622436) (lf 53332287332425) (lf 53332287332425)) (lf 3293463)) (node (node (lf 10671546515) (lf 1144024264971190312) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 1103490772168654896) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 855780693203468336) (lf 15369789603) (lf 15369789603)) (lf 3293515)) (node (node (lf 2886000675) (lf 12483035194) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 891787499989942280) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941733) (lf 8191291228506517274698) (lf 1941733) (lf 1941733)) (lf 3391869))) (node (node (node (lf 1122313) (lf 622616) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 9371972915721065496640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 7674611229068567592982) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1941693)) (node (node (lf 5435957261) (lf 1144000075715411996) (lf 5435957261) (lf 5435957261)) (node (lf 16577454231) (lf 1117018059967332438) (lf 16577454231) (lf 16577454231)) (node (lf 16644776136) (lf 999889284209819684) (lf 16644776136) (lf 16644776136)) (lf 3227943)) (node (node (lf 12550660251) (lf 125351037239336) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 1103492972668338246) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 909834889216999492) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 88255274378863047984037892) (lf 116561655005256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 7453151215494289850380) (lf 48933166948361) (lf 48933166948361)) (lf 16040730801) (lf 136348502523928)))) (node (node (node (node (lf 1106053) (lf 1106006) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 14227947604) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819656) (lf 828759097855049740) (lf 972891882211819656) (lf 972891882211819656)) (lf 2023635)) (node (node (lf 1155211) (lf 116554675683352) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 1035937872303882312) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 7969930271034297679894) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 10403094675) (lf 12885426216) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 1103463281961631756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820701) (lf 7674755353052736733222) (lf 6241820701) (lf 6241820701)) (lf 3359035)) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 828752500516749320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 7969876249829001691198) (lf 66527500755045) (lf 66527500755045)) (lf 3424615))) (node (node (node (lf 1089541) (lf 102259682131979) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 136354743648356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947140) (lf 6272631656766815633428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523800663)) (node (node (lf 774698310208405636) (lf 1026906483658653724) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908654132547092496) (lf 125351037239372) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511405016791359471638) (lf 7969741127546529169444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211535)) (node (node (lf 954848892909928580) (lf 900825483422728232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405471) (lf 134702523793446) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 7453376411968333201450) (lf 53332690018385) (lf 53332690018385)) (lf 3342661)) (node (node (lf 14966841503) (lf 8412670155297269645356) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 792708308187611144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609034) (lf 8191264204709729747014) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473779))) (node (node (node (lf 13221601413) (lf 1144039658134208523) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 1026922976736215098) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 7453223278585886048278) (lf 14027448519) (lf 14027448519)) (lf 1121531563521802424)) (node (node (lf 1302667) (lf 837755299711893532) (lf 1302667) (lf 1302667)) (node (lf 12416606359) (lf 1144030862041071700) (lf 12416606359) (lf 12416606359)) (node (lf 66526426865689) (lf 101166076461092) (lf 66526426865689) (lf 66526426865689)) (lf 3244315)) (node (node (lf 48929945346057) (lf 126450682921000) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028272) (lf 134704671424600) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 8191246178216592326704) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 972852293282758664) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 972888577166475338) (lf 69826438324327) (lf 69826438324327)) (lf 3506557))) (node (node (node (lf 79790579942186610048679940) (lf 15301640216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709974640019669132) (lf 109956934762568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912791167120) (lf 7674638250666331865110) (lf 114912791167120) (lf 114912791167120)) (lf 69826438225983)) (node (node (lf 9731940489) (lf 1026906483659112476) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675349635222) (lf 1035953265466703968) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832787659) (lf 7674638259462424887334) (lf 14832787659) (lf 14832787659)) (lf 3375401)) (node (node (lf 15944730714125) (lf 1035953265466703912) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1103512764146368586) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 909835988728627270) (lf 61029808136231) (lf 61029808136231)) (lf 3293535)) (node (node (lf 94569074278532) (lf 126457259802696) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 666609717644263436) (lf 57729796874249) (lf 57729796874249)) (lf 130857723101360) (lf 954848888546885643))))) (node (node (node (node (node (lf 90117) (lf 1105960) (lf 90117) (lf 90117)) (node (lf 125355869642884) (lf 704588) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 7305586270103599759372) (lf 110514274869385) (lf 110514274869385)) (lf 974947)) (node (node (lf 110510650499205) (lf 1035930175722176536) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228259887) (lf 1144024264971223112) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7674728322658879438870) (lf 14295916691) (lf 14295916691)) (lf 140203773386943)) (node (node (lf 11879456905) (lf 9150620974244193681436) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 1035953265735155812) (lf 1531963) (lf 1531963)) (node (lf 14161633435) (lf 891813892429758502) (lf 14161633435) (lf 14161633435)) (lf 3260715)) (node (node (lf 14832345243) (lf 1117019159478976552) (lf 14832345243) (lf 14832345243)) (node (lf 14161600707) (lf 134705073422430) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 936859785516154954) (lf 127008828350631) (lf 127008828350631)) (lf 3440993))) (node (node (node (lf 1138823) (lf 15301640203) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 15435874390) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328513094792527882) (lf 101164465848332) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1108019663920054450)) (node (node (lf 42333143932933) (lf 125351037157400) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452263) (lf 9150611991234194735176) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 8781623039076013375510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529)) (node (node (lf 14161207443) (lf 786472) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 936825696159399948) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 972868785957175334) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 6375596055) (lf 837764093791649836) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 8781388844198808289288) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273269289) (lf 7674737355146901635140) (lf 57731273269289) (lf 57731273269289)) (lf 3391851))) (node (node (node (lf 1409392645) (lf 5771984907) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654346) (lf 16643981418) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 6494019607249497178132) (lf 5436465227) (lf 5436465227)) (lf 17114783975)) (node (node (lf 253963) (lf 102265050841116) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 1035953265466703948) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603545) (lf 7010528450110397169700) (lf 48934106603545) (lf 48934106603545)) (lf 3178773)) (node (node (lf 1237015) (lf 954873077803057192) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 134701315325990) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401323098192) (lf 7969903260431649685546) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293511)) (node (node (lf 12886196380) (lf 1026915280154820652) (lf 12886196380) (lf 12886196380)) (node (lf 113812943986883) (lf 7305793433487435923464) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941613) (lf 8781587036667273412678) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 188423) (lf 125351036780568) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 9150485886046581620800) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 7674593214670058078230) (lf 16040714443) (lf 16040714443)) (lf 1007725)) (node (node (lf 1433759) (lf 9150485866255372320796) (lf 1433759) (lf 1433759)) (node (lf 16577405095) (lf 9150611997831264501844) (lf 16577405095) (lf 16577405095)) (node (lf 103971162662587912732344344) (lf 8191246171619522560036) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3391773)) (node (node (lf 10404224882845061103626) (lf 116555346772008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389105) (lf 1103503967247908926) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304034852) (lf 936845486496284720) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391829)) (node (node (lf 15235080355) (lf 12885688384) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 6124985642184786214924) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 1071971067906293840) (lf 16040911055) (lf 16040911055)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 12482723851) (lf 155659) (lf 155659)) (node (lf 10847144904496058220550) (lf 868428) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119311039013061) (lf 828752500785184780) (lf 119311039013061) (lf 119311039013061)) (lf 811091)) (node (node (lf 109960827576454) (lf 109956934729752) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468971) (lf 9150539933640156676168) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 8191246163922941165590) (lf 48933972254741) (lf 48933972254741)) (lf 140203706269886)) (node (node (lf 14027202705) (lf 94563100622888) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276715) (lf 1144039658134257764) (lf 105015911276715) (lf 105015911276715)) (node (lf 120960373571738) (lf 999900283486847014) (lf 120960373571738) (lf 120960373571738)) (lf 3457325)) (node (node (lf 12684861589) (lf 105564659515436) (lf 12684861589) (lf 12684861589)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 972891881070067792) (lf 135805189808295) (lf 135805189808295)) (lf 3375461))) (node (node (node (lf 1204363) (lf 868363) (lf 1204363) (lf 1204363)) (node (lf 10920940892388331929636) (lf 15301640288) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 51132458688581) (lf 8781541968785162420236) (lf 51132458688581) (lf 51132458688581)) (lf 2040053)) (node (node (lf 81000834017446539126980612) (lf 136347495694360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 9372062992111659581512) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775721031) (lf 972878684917268506) (lf 52232775721031) (lf 52232775721031)) (lf 3326217)) (node (node (lf 1220629) (lf 16643981352) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 1103478675795738646) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 1071947978162110502) (lf 69825498701855) (lf 69825498701855)) (lf 3473729)) (node (node (lf 1564831) (lf 900814489917128748) (lf 1564831) (lf 1564831)) (node (lf 1026937276696404162) (lf 8191102041038283653128) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500509225) (lf 7969930296323065118788) (lf 66527500509225) (lf 66527500509225)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 1026937269984591883) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 8486403096093294919738) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 7969876226739257507860) (lf 5302214727) (lf 5302214727)) (lf 13872496543863466164312)) (node (node (lf 647215) (lf 116558702215196) (lf 647215) (lf 647215)) (node (lf 1532083) (lf 1144040757645852748) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 7969786163542802956324) (lf 66526426882121) (lf 66526426882121)) (lf 3211543)) (node (node (lf 10256777027746147745798) (lf 1035937872303685672) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325179) (lf 134701583761450) (lf 17114325179) (lf 17114325179)) (node (lf 7181492323) (lf 891813893100847152) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 1335331) (lf 1144008871808679980) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 7674737322161552801800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 8781650087062056714310) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 1237127) (lf 12482723864) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 1026926274868330560) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 6494019608349008805910) (lf 1712209) (lf 1712209)) (lf 2007261)) (node (node (lf 1187857) (lf 1026906483658948636) (lf 1187857) (lf 1187857)) (node (lf 12013854871) (lf 126450683084886) (lf 12013854871) (lf 12013854871)) (node (lf 14564360392) (lf 7969930278730879074340) (lf 14564360392) (lf 14564360392)) (lf 3227941)) (node (node (lf 10537361555) (lf 126450683002920) (lf 10537361555) (lf 10537361555)) (node (lf 12953559217) (lf 1103500669115629636) (lf 12953559217) (lf 12953559217)) (node (lf 1099004218327990436) (lf 1071953475720249392) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539285)) (node (node (lf 55528088969251) (lf 136352327729216) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729796874309) (lf 7010429357724455305228) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712428351662) (lf 1105944)))) (node (node (node (node (lf 548883) (lf 1105996) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 14227865684) (lf 15503581351) (lf 15503581351)) (node (lf 972891882211819716) (lf 828755799320117260) (lf 972891882211819716) (lf 972891882211819716)) (lf 2007251)) (node (node (lf 221195) (lf 6443073560) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 109958277021768) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400518164) (lf 8191264178321450680342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3227907)) (node (node (lf 1812127763) (lf 1035922479140667432) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221082) (lf 1103478674856214536) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321741) (lf 7969885243834116915238) (lf 6510321741) (lf 6510321741)) (lf 3244337)) (node (node (lf 103914386137229) (lf 11543429164) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042086981) (lf 6125057697579801018376) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 118759604682840) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506533))) (node (node (node (lf 1597587) (lf 16644137080) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 17046683744) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 7674521155976508391444) (lf 44535388872717) (lf 44535388872717)) (lf 8121147495)) (node (node (lf 95118293049477) (lf 900805692213231644) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215841098488869093392) (lf 1144030862041055308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 7969930273233320935450) (lf 52232641372183) (lf 52232641372183)) (lf 3260685)) (node (node (lf 117108525670547) (lf 1035930175722176552) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732696719070832476190) (lf 1103500666968145956) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17114587295) (lf 936849888971980842) (lf 17114587295) (lf 17114587295)) (lf 3178821)) (node (node (lf 14966579355) (lf 94565114150956) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696404100) (lf 828759097586614280) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282196222757367775272) (lf 8781623064364780814404) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 7114326027) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292772) (lf 102261024538682) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 6272631657866327261206) (lf 7449731143) (lf 7449731143)) (lf 136905708437720)) (node (node (lf 1302673) (lf 10469851164) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 1026937269984608340) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 891813892295540772) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 86871553228934) (lf 116553870311464) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114325151) (lf 1103500667773452336) (lf 17114325151) (lf 17114325151)) (node (lf 15504007363) (lf 7453376415266868084784) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 7969930263337716285448) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 936859780147445834) (lf 1941677) (lf 1941677)) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 14227767320) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486564) (lf 9150620994035402981440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 7969759134248457289750) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1810621)) (node (node (lf 3288473609) (lf 954848889352650780) (lf 3288473609) (lf 3288473609)) (node (lf 855785096216887446) (lf 1144039658134208598) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136354006204616) (lf 1071946878650482724) (lf 136354006204616) (lf 136354006204616)) (lf 3260711)) (node (node (lf 12550627475) (lf 126450683084840) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 1103496271203270726) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 936856486981271620) (lf 61029942616135) (lf 61029942616135)) (lf 3277145)) (node (node (lf 10773348923200854310916) (lf 13422477384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 7674512144379207122956) (lf 57729259970569) (lf 57729259970569)) (lf 15906513073) (lf 10470088732)))) (node (node (node (node (lf 1138821) (lf 704523) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 136353669906516) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211803272) (lf 7969786150348663422988) (lf 972891882211803272) (lf 972891882211803272)) (lf 2023603)) (node (node (lf 1269899) (lf 1026937269984591896) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 109958277103688) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 936831192845123606) (lf 121510599237829) (lf 121510599237829)) (lf 3350935)) (node (node (lf 12013707411) (lf 13422362664) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 666609718919331852) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 7969930279830390702118) (lf 6241755165) (lf 6241755165)) (lf 3391803)) (node (node (lf 2080595991) (lf 11543593004) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 7010501413119470108680) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498697) (lf 7453376422963449479230) (lf 57731273498697) (lf 57731273498697)) (lf 3228009))) (node (node (node (lf 872488965) (lf 102263910137914) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 139653278580836) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947084) (lf 6493992585651732906004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986798679)) (node (node (lf 774704907479523466) (lf 1035913683047612444) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751783085) (lf 126450683084876) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 747687705076613156) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 116558702747794) (lf 105558888153128) (lf 116558702747794) (lf 116558702747794)) (node (lf 140200686117051) (lf 101166210834470) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 7674737340853250474026) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162439)) (node (node (lf 12953313437) (lf 9371900847131911159852) (lf 12953313437) (lf 12953313437)) (node (lf 98531217785703672605851654) (lf 8781442887394336833544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 909835983359918150) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 139646433312779) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 9371981919621785370682) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 7674584207470803320854) (lf 14966989007) (lf 14966989007)) (lf 136905573990584)) (node (node (lf 1433739) (lf 9150422815860589019164) (lf 1433739) (lf 1433739)) (node (lf 12819308711) (lf 1026937269984690260) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769417) (lf 1071957877390688292) (lf 66526963769417) (lf 66526963769417)) (lf 3277083)) (node (node (lf 48929945329673) (lf 136347495530536) (lf 48929945329673) (lf 48929945329673)) (node (lf 21475369022) (lf 118759604838488) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 891809490222497840) (lf 57731139018789) (lf 57731139018789)) (lf 3211601)) (node (node (lf 12013838499) (lf 109964048269376) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1071931485487693832) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 8781623067663315697738) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539325))) (node (node (node (lf 79791760533807327459983364) (lf 15435874328) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 109957605851208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 7969786155846221561878) (lf 1728595) (lf 1728595)) (lf 14093884496544902529118)) (node (node (lf 1187981) (lf 1116978477548699676) (lf 1187981) (lf 1187981)) (node (lf 1107989974287171734) (lf 1117018059967332448) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832722075) (lf 7969786164642314584102) (lf 14832722075) (lf 14832722075)) (lf 3457321)) (node (node (lf 1279072873654468628) (lf 125351439925288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13624713411) (lf 1103500669920936016) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 936857586492899398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 125355869642914) (lf 13422641224) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745161) (lf 8781316788803793485836) (lf 57730333745161) (lf 57730333745161)) (lf 15973613744) (lf 85767678558219))))) (node (node (node (node (node (lf 155653) (lf 327691) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 786508) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 7453160222693544607756) (lf 119311039013063) (lf 119311039013063)) (lf 974931)) (node (node (lf 79174032212100) (lf 102261695397912) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 954873077937373256) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 7453376400973216923670) (lf 1728707) (lf 1728707)) (lf 140204243271902)) (node (node (lf 14026940553) (lf 11543085096) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 9150621013826612281444) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556353738) (lf 909828290939273254) (lf 122060556353738) (lf 122060556353738)) (lf 3309867)) (node (node (lf 103914386186381) (lf 1144040757645852712) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 5460866824533992112136) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 972888582535184458) (lf 135805726941383) (lf 135805726941383)) (lf 3490145))) (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 868438) (lf 57727649128485) (lf 57727649128485)) (node (lf 113263322349706) (lf 7453376395475658784780) (lf 113263322349706) (lf 113263322349706)) (lf 991349)) (node (node (lf 42334217805837) (lf 126450683002904) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 1035937872572366920) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 1071939182069088278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 12013756563) (lf 15301640232) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 1103464382010146836) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 8781623047872106397734) (lf 69825498701911) (lf 69825498701911)) (lf 3350935)) (node (node (lf 6375858207) (lf 837764095804915756) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 6494001586253917896712) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500738633) (lf 7969885260326791331908) (lf 66527500738633) (lf 66527500738633)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 125351037075467) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 17046683754) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 7969759133148945661972) (lf 5436465223) (lf 5436465223)) (lf 2089207)) (node (node (lf 385035) (lf 105563585773596) (lf 385035) (lf 385035)) (node (lf 12953460881) (lf 125351439925324) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348809) (lf 7969759141945038684196) (lf 53332287348809) (lf 53332287348809)) (lf 3195157)) (node (node (lf 47830836387863) (lf 109956934729768) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200686117023) (lf 1103478677137915946) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 909820590197129258) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 105563720745104) (lf 9150611975841031946284) (lf 105563720745104) (lf 105563720745104)) (node (lf 127007083520195) (lf 7674728314962298044424) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315742821) (lf 8191327255104513048646) (lf 7315742821) (lf 7315742821)) (lf 3473785))) (node (node (node (lf 319495) (lf 126450682626072) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 1026926274868248640) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 7969741119849947774998) (lf 14966972615) (lf 14966972615)) (lf 893021)) (node (node (lf 1695903) (lf 9371846795140289593372) (lf 1695903) (lf 1695903)) (node (lf 16577405079) (lf 9371972926716181774420) (lf 16577405079) (lf 16577405079)) (node (lf 103972048106303450790821912) (lf 8781541981979301953572) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3473693)) (node (node (lf 102815008792731) (lf 1117009263874179112) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575601) (lf 134702925938750) (lf 12953575601) (lf 12953575601)) (node (lf 125909316706469) (lf 8781587024572645507120) (lf 125909316706469) (lf 125909316706469)) (lf 3424597)) (node (node (lf 12013887651) (lf 125357211287616) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 6272559594774731063308) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 999917871512141912) (lf 16040911023) (lf 16040911023)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 12483387450) (lf 286731) (lf 286731)) (node (lf 10847144907794660253702) (lf 16643981388) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114912455598217) (lf 7969732107153134878732) (lf 114912455598217) (lf 114912455598217)) (lf 111830139851395718072385586)) (node (node (lf 109960827576452) (lf 109957605818392) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 109957605933128) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 8781541974282720559126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148553160883421374)) (node (node (lf 1204243) (lf 94563771711528) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 9372063007504822370404) (lf 105015911211163) (lf 105015911211163)) (node (lf 122059885199514) (lf 101166210678822) (lf 122059885199514) (lf 122059885199514)) (lf 3522861)) (node (node (lf 14832345237) (lf 109962706092076) (lf 14832345237) (lf 14832345237)) (node (lf 46734412161093) (lf 7969660047360073564168) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 114361558171728) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391845))) (node (node (node (lf 1335435) (lf 1138794) (lf 1335435) (lf 1335435)) (node (lf 10920940892388331913224) (lf 15435874400) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 59928551710789) (lf 7969903243938975268876) (lf 59928551710789) (lf 59928551710789)) (lf 2007269)) (node (node (lf 86321394720901) (lf 1035953265466703896) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605737) (lf 116554675683404) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 101165405372442) (lf 52232775720983) (lf 52232775720983)) (lf 3178765)) (node (node (lf 46731190542357) (lf 17046683688) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705567) (lf 1103496267982045206) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913153249393488019486) (lf 828759099868315690) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506497)) (node (node (lf 1826975) (lf 900814490588217388) (lf 1826975) (lf 1826975)) (node (lf 954873085387358340) (lf 747672311913824264) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757368004680) (lf 936856481612562500) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260783))) (node (node (node (lf 9463472261) (lf 116555346771979) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1026922976333365306) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 8191246162823429537812) (lf 6375989323) (lf 6375989323)) (lf 1693419988264583272)) (node (node (lf 81605370723245044590002182) (lf 10469769244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 136347495776332) (lf 1466531) (lf 1466531)) (node (lf 48934106505241) (lf 8191147092427720228900) (lf 48934106505241) (lf 48934106505241)) (lf 3227927)) (node (node (lf 10256777031044749778950) (lf 109958276907048) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 140200551866543) (lf 1103486374122078256) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504023779) (lf 972878686393663536) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 2617548835) (lf 109963645616186) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 7969885227341442498568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 1071965570348154950) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 1368199) (lf 12885426200) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 1116998268757917760) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 7305676347593705472022) (lf 53331750395977) (lf 53331750395977)) (lf 2007229)) (node (node (lf 1140957193) (lf 85769021128732) (lf 1140957193) (lf 1140957193)) (node (lf 12819161239) (lf 136347495694422) (lf 12819161239) (lf 12819161239)) (node (lf 16644776148) (lf 8191327236412815376420) (lf 16644776148) (lf 16644776148)) (lf 3162407)) (node (node (lf 12550643867) (lf 136347495612456) (lf 12550643867) (lf 12550643867)) (node (lf 12953526449) (lf 1103503967650562116) (lf 12953526449) (lf 12953526449)) (node (lf 9003074083391570215076) (lf 972881985465417790) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063)) (node (node (lf 55528357437477) (lf 139650862661696) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 7231790286609372577804) (lf 44535120437257) (lf 44535120437257)) (lf 16040960209) (lf 1138712)))) (node (node (node (node (lf 548899) (lf 622603) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 125358553464916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 7453250294686092181516) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007219)) (node (node (lf 352267) (lf 136347495530520) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 1117002666804428872) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 909809595080851478) (lf 119311307530437) (lf 119311307530437)) (lf 3252619)) (node (node (lf 3422773267) (lf 1116987273641295912) (lf 3422773267) (lf 3422773267)) (node (lf 855787295844155546) (lf 1103500665089097736) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321693) (lf 8191246172719034187814) (lf 6510321693) (lf 6510321693)) (lf 3309873)) (node (node (lf 121506572181645) (lf 11543511084) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 6272631650169745866760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720617126) (lf 1071975470918910040) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539301))) (node (node (node (lf 1597603) (lf 17046757502) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 126459138850916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 7969669061156398088212) (lf 59928820162573) (lf 59928820162573)) (lf 8121147479)) (node (node (lf 6346382602072256233604) (lf 85767007567900) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 7114244172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426780905495) (lf 6494001601647080685604) (lf 65426780905495) (lf 65426780905495)) (lf 3326221)) (node (node (lf 117108525670533) (lf 102261695397928) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575611) (lf 1103478676869480486) (lf 12953575611) (lf 12953575611)) (node (lf 139652943691934) (lf 972878685991010346) (lf 139652943691934) (lf 139652943691934)) (lf 3195205)) (node (node (lf 12819095703) (lf 1116987273641558060) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 7010555456314998652936) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 7674755370644922777670) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 136347495694347) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 1026922976333529146) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 6493992586751244533782) (lf 7449862223) (lf 7449862223)) (lf 136905708437688)) (node (node (lf 1433745) (lf 136349911810076) (lf 1433745) (lf 1433745)) (node (lf 12819308723) (lf 1035944469373567060) (lf 12819308723) (lf 12819308723)) (node (lf 53332287332377) (lf 909828290805055524) (lf 53332287332377) (lf 53332287332377)) (lf 3162395)) (node (node (lf 13745439023113) (lf 6443073576) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371810785588751483038) (lf 1103503966308384816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 7674737344151785357360) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 6644097059) (lf 12483117114) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 936823496263729160) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 8781587038866296668234) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 704536) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707655931444491223180) (lf 9372062987713613070400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448521) (lf 7305703369191469744150) (lf 14027448521) (lf 14027448521)) (lf 134156258083004)) (node (node (lf 5435957257) (lf 9150539909450900865052) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287270054) (lf 1117019159478976598) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14967087307) (lf 828755801064947750) (lf 14967087307) (lf 14967087307)) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 136347495694376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 1103500669249847366) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 972885284000301124) (lf 61029942616103) (lf 61029942616103)) (lf 3211615)) (node (node (lf 125905692565667) (lf 13422559304) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 7969660049559096819724) (lf 57730333810761) (lf 57730333810761)) (lf 15973843152) (lf 10469212171)))) (node (node (node (node (lf 1204357) (lf 1106016) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 139652204838996) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 891813890684928012) (lf 1663051) (lf 1663051)) (lf 1859795)) (node (node (lf 1400971) (lf 1035944469373550616) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1117002666804510792) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 8781587010278994346006) (lf 121510599237781) (lf 121510599237781)) (lf 3514795)) (node (node (lf 14161191059) (lf 622632) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 1103478675124649996) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 936839988938145830) (lf 1810645) (lf 1810645)) (lf 3506491)) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 7969732104954111623176) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498665) (lf 7674737351848366751806) (lf 57731273498665) (lf 57731273498665)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 1026922976333217803) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 15435907174) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 7969732111551181389844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114800375)) (node (node (lf 774704907278172292) (lf 1116978477548240924) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702701) (lf 7114326092) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 8781397866791225835556) (lf 53332287348821) (lf 53332287348821)) (lf 3260687)) (node (node (lf 116558232961156) (lf 1026926274868150312) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575599) (lf 1103489671985922086) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 7969885246033140170794) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211591)) (node (node (lf 12953297041) (lf 1026915279752052780) (lf 12953297041) (lf 12953297041)) (node (lf 98531217821732469624815622) (lf 972878683709308936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261412394) (lf 8781560015069509140550) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 327704) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511147) (lf 1116994970223198266) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 7969732112650693017622) (lf 16040730831) (lf 16040730831)) (lf 1040507)) (node (node (lf 1695883) (lf 900805692481929244) (lf 1695883) (lf 1695883)) (node (lf 12819308695) (lf 1035944469373648980) (lf 12819308695) (lf 12819308695)) (node (lf 53332287234073) (lf 855774096133701668) (lf 53332287234073) (lf 53332287234073)) (lf 3293467)) (node (node (lf 1269787) (lf 116554004594728) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 16443179112) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280644) (lf 8781541988576371720240) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244369)) (node (node (lf 15235063971) (lf 12885524544) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 5534689831825006821388) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503584176538449985582) (lf 8191327260602071187536) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 868376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1026930672914759752) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 792716004769005590) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529086)) (node (node (lf 11879456909) (lf 1144000075715575836) (lf 11879456909) (lf 11879456909)) (node (lf 1107989973884518550) (lf 1144039658134208608) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14967005387) (lf 792724800862027814) (lf 14967005387) (lf 14967005387)) (lf 3162411)) (node (node (lf 1279072873654468620) (lf 1117018059967332392) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14161584323) (lf 134704133898320) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 972886383511928902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342687)) (node (node (lf 1026915284114751620) (lf 136352864600136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 6051207673089068548108) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15839396016) (lf 1026906483658555403))))) (node (node (node (node (node (lf 286725) (lf 11543085067) (lf 286725) (lf 286725)) (node (lf 10846892702916925472774) (lf 15301640268) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912455614601) (lf 7969669056758351577100) (lf 114912455614601) (lf 114912455614601)) (lf 1007715)) (node (node (lf 900799099506311300) (lf 109956263641112) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 954873078608461896) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 7674737329858134196246) (lf 1728659) (lf 1728659)) (lf 140204243271870)) (node (node (lf 1450129) (lf 837764092583575592) (lf 1450129) (lf 1450129)) (node (lf 11585104751532957843482) (lf 9371981942711529554020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060556353690) (lf 936849888703545382) (lf 122060556353690) (lf 122060556353690)) (lf 3326251)) (node (node (lf 121506572230797) (lf 1144050653250650152) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 6051162634893771505672) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 111063023288394) (lf 135805726941351) (lf 135805726941351)) (lf 3514795))) (node (node (node (lf 1335431) (lf 15435874315) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 16643981398) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 7969885229540465754124) (lf 44535388921925) (lf 44535388921925)) (lf 958565)) (node (node (lf 80999653353768227677749252) (lf 136347495612440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 9150620998433449492552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 828753601236353050) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 14161240211) (lf 15435874344) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1103478675661520916) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 999890383721447462) (lf 53332690001951) (lf 53332690001951)) (lf 3408193)) (node (node (lf 1302683) (lf 900814488574951468) (lf 1302683) (lf 1302683)) (node (lf 125907571875973) (lf 828753600028393480) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738601) (lf 891820485338775620) (lf 66527500738601) (lf 66527500738601)) (lf 3457387))) (node (node (node (lf 4630618117) (lf 7114162187) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 139654620758136) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 7969786154746709934100) (lf 6376005711) (lf 6376005711)) (lf 2023655)) (node (node (lf 385031) (lf 109961632350236) (lf 385031) (lf 385031)) (node (lf 864788446912544912) (lf 1117018059967332428) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 828759099465662500) (lf 66526963769431) (lf 66526963769431)) (lf 3227925)) (node (node (lf 10256524826167014998022) (lf 109957605818408) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325103) (lf 1103489672254357546) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 7969930282029413957674) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 12886196368) (lf 9371972904725949218860) (lf 12886196368) (lf 12886196368)) (node (lf 127007486189767) (lf 7969876220142187741192) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742797) (lf 972886378143219782) (lf 7315742797) (lf 7315742797)) (lf 3506553))) (node (node (node (lf 581639) (lf 136347495235608) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 105560230428736) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 8191102048734865047574) (lf 16040714439) (lf 16040714439)) (lf 1711434936395595868)) (node (node (lf 1695919) (lf 954848888547278876) (lf 1695919) (lf 1695919)) (node (lf 12819259559) (lf 9372062998708729348180) (lf 12819259559) (lf 12819259559)) (node (lf 136903762026697) (lf 7969903257133114802212) (lf 136903762026697) (lf 136903762026697)) (lf 3490077)) (node (node (lf 10671595675) (lf 6443155496) (lf 10671595675) (lf 10671595675)) (node (lf 106115557171377) (lf 1103490773510832196) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820260036) (lf 972874283515314224) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3473749)) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 6493920523659648335884) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718415) (lf 1071975465952804952) (lf 17114718415) (lf 17114718415)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 12886007872) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 17046683724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502109321) (lf 738667311682322444) (lf 119310502109321) (lf 119310502109321)) (lf 2023669)) (node (node (lf 1138699) (lf 1117002666804314136) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 1026930672914841672) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 7674755344256643710998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3187075)) (node (node (lf 1543675923) (lf 94564442800168) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 9372063008604333998182) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1071957877524906022) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 12684861581) (lf 11543347244) (lf 12684861581) (lf 12684861581)) (node (lf 55530505183301) (lf 7305586267904576503816) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 1071971072872398928) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424613))) (node (node (node (lf 1597579) (lf 16644104312) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 868448) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8191327223218675843084) (lf 42336231399437) (lf 42336231399437)) (lf 2007253)) (node (node (lf 95117487743109) (lf 1144050653250650136) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055115281) (lf 1035944469373550668) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106488855) (lf 7453376403172240179226) (lf 48934106488855) (lf 48934106488855)) (lf 3195149)) (node (node (lf 83418980732527781374738436) (lf 900822184887795752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732417495893935505438) (lf 134700241584150) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105785658228184424395685918) (lf 7969786166841337839658) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522881)) (node (node (lf 10671579287) (lf 9150485875051465343020) (lf 10671579287) (lf 10671579287)) (node (lf 1026930679425286276) (lf 8781397851398063046664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282128667113555558440) (lf 8191327254005001420868) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 7114244107) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 954865381355978810) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 8191327227616722354196) (lf 7449731147) (lf 7449731147)) (lf 1693419988264583256)) (node (node (lf 1187979) (lf 125354795368476) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 139646433312844) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 792723701350400036) (lf 66526426882073) (lf 66526426882073)) (lf 3277079)) (node (node (lf 10256777031044682629126) (lf 1117002666804314152) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200551866527) (lf 1103489672657010736) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 101166881767472) (lf 15369789635) (lf 15369789635)) (lf 3260747)) (node (node (lf 2885984291) (lf 12482871354) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 8191246156226359771144) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315497005) (lf 7969930299621600002122) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 1630343) (lf 13422362648) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 1116998268757999680) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 7453250300183650320406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1941725)) (node (node (lf 3288473613) (lf 1116978477548535836) (lf 3288473613) (lf 3288473613)) (node (lf 16577454247) (lf 1035953265466703958) (lf 16577454247) (lf 16577454247)) (node (lf 136354006204616) (lf 972867686445547556) (lf 136354006204616) (lf 136354006204616)) (lf 3211559)) (node (node (lf 102815008776339) (lf 139646433148968) (lf 102815008776339) (lf 102815008776339)) (node (lf 869299194305118384) (lf 134703328591940) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099008066820014244) (lf 104465953521726) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490135)) (node (node (lf 10773096719422698307588) (lf 13422395464) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745221) (lf 7305577262904345001996) (lf 57730333745221) (lf 57730333745221)) (lf 16040960177) (lf 9060401176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (node (lf 972888033719779464) (lf 7969759128750899150860) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023651)) (node (node (lf 614411) (lf 116554004594712) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1026930672914923592) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 8781559988681230073878) (lf 119311307530389) (lf 119311307530389)) (lf 3260675)) (node (node (lf 10134659219) (lf 12482723880) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 666609718516678668) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241820749) (lf 8781541983078813581350) (lf 6241820749) (lf 6241820749)) (lf 3326257)) (node (node (lf 8117414155484147122316) (lf 125355869110316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 6493992579054663139336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 130854232637544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 17046683659) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 15301689444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 8191029990041315360788) (lf 59928551661581) (lf 59928551661581)) (lf 8523800679)) (node (node (lf 702640716170477700) (lf 85768349745180) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11215908654132681310224) (lf 136347495612492) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151174) (lf 828753601907441700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 85771907383428) (lf 1116994970222805032) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405487) (lf 101166210785318) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690051161) (lf 101166479114282) (lf 53332690051161) (lf 53332690051161)) (lf 3227973)) (node (node (lf 14966579351) (lf 1144008871808434220) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 7969786148149640167432) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 7969903275824812474438) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 125351439925259) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 8486529196882861523002) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 7305649325995941199894) (lf 14027448523) (lf 14027448523)) (lf 1121531563521802424)) (node (node (lf 1695889) (lf 139648446742556) (lf 1695889) (lf 1695889)) (node (lf 12416606375) (lf 1117009263874195540) (lf 12416606375) (lf 12416606375)) (node (lf 66526426865737) (lf 936849888569327652) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 48929945346069) (lf 125351037075496) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 134701986414640) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 7969885249331675054128) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490125)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 8191327221019652587528) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 8191327257303536304202) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 786456) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486540) (lf 954873077803089992) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399313) (lf 7453277321781414592534) (lf 14027399313) (lf 14027399313)) (lf 2089087)) (node (node (lf 5436219409) (lf 1116978477548617756) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270038) (lf 1144040757645852758) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14967087259) (lf 828759099599880230) (lf 14967087259) (lf 14967087259)) (lf 3326247)) (node (node (lf 1286173) (lf 139646433230888) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1103496271471706186) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 107764488405060) (lf 57731273252903) (lf 57731273252903)) (lf 3277151)) (node (node (lf 125905692565637) (lf 125357748158536) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 8191020978444014092300) (lf 48933703852041) (lf 48933703852041)) (lf 15973843120) (lf 85767007469579)))) (node (node (node (node (lf 1335429) (lf 786443) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 786518) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175202411205714526218) (lf 936849886958714892) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1859763)) (node (node (lf 1663115) (lf 1117009263874179096) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 8486529204579442917448) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 8191327228716233981974) (lf 119311307415701) (lf 119311307415701)) (lf 3383707)) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 891789699885613068) (lf 12685107357) (lf 12685107357)) (node (lf 1810589) (lf 8781587019075087368230) (lf 1810589) (lf 1810589)) (lf 3244351)) (node (node (lf 6375596059) (lf 139649520484396) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 8191093033839028895752) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 7969930293024530235454) (lf 66527500755017) (lf 66527500755017)) (lf 3342697))) (node (node (node (lf 2483101701) (lf 102261695397899) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 136354877866086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114897932) (lf 828753600833699860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16712130791)) (node (node (lf 253969) (lf 94568469331996) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 136347495694412) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 6494019616045590200356) (lf 48934106603593) (lf 48934106603593)) (lf 3293455)) (node (node (lf 954848892909928580) (lf 1144019866924613672) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575583) (lf 1103496269055787046) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 891806191687614506) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227975)) (node (node (lf 105563720745104) (lf 1026915279752134700) (lf 105563720745104) (lf 105563720745104)) (node (lf 98531217821735768226848774) (lf 101164197412872) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 7969930297422576746566) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 102258474024984) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 9372062984415078187066) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 6494001593950499291158) (lf 13893198023) (lf 13893198023)) (lf 1007723)) (node (node (lf 1302663) (lf 900805693824106524) (lf 1302663) (lf 1302663)) (node (lf 16577454265) (lf 1117009263874277460) (lf 16577454265) (lf 16577454265)) (node (lf 66526963769369) (lf 882795693897973796) (lf 66526963769369) (lf 66526963769369)) (lf 3326235)) (node (node (lf 85231410240267290920763402) (lf 116554675683368) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475369008) (lf 1103489673596534846) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304280612) (lf 7969903263730184568880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342673)) (node (node (lf 11476983971) (lf 116561118134336) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 5682263784414951669772) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538181550126) (lf 972891875701358672) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707))) (node (node (node (lf 79791760605869319544422404) (lf 16643981336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719403) (lf 109958276939848) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 972878684648833046) (lf 1745107) (lf 1745107)) (lf 14093884496544902398014)) (node (node (lf 14026940557) (lf 8486529180390187106332) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 1144040757645852768) (lf 16711688377) (lf 16711688377)) (node (lf 14967005339) (lf 855785095410728998) (lf 14967005339) (lf 14967005339)) (lf 3195179)) (node (node (lf 10537361557) (lf 1144039658134208552) (lf 10537361557) (lf 10537361557)) (node (lf 15235326147) (lf 1103503968992739416) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 999907981276201030) (lf 131407143526599) (lf 131407143526599)) (lf 3375457)) (node (node (lf 125355399856260) (lf 139651399532616) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 6272568601973985820684) (lf 114912455614661) (lf 114912455614661)) (lf 958563) (lf 85769020735499))))))
set_option maxRecDepth 524288 in
private def p29032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9e013801f01090236029808c9e9703a401581529d6f018406680611d6d3d2633c89849e8f0d5c0e34e758e761a8235bc0cd1cea1ada34cc061012e1a647954e3b80c238ea7a2c37708453ae675c80cc9e870a1c7484f4182163cf279fc75908e51d2e3e6874a9e7b027414980e89e77041c0744f3980c2033435b87cb0d4201f40038f209e6f0b0c0744f35820e070275dc0cd1d760522799c06d052a03a2798c19d0126044c76b4f2f8ab207f2796c03b01551afe06686bf0ef61ec42ef469581e6112c34a4e3b843a38ea795c44300c20ddc1f083ba9c7738ec7484f2981e611442bb86948d77033435d86a500f91b0636080cc9e4f19e419944238b6e108a792c6a50eb91a5611483e700c21a52791c6b701993c8674982089c7738ec15b4f1f860a0cba78ec6a50e253b16030804107e601ea74fc6790bbd1bd60308ec50ef61bd41038011000e3a7a762c0610d521b447624eb99d720832390c7af0e411c163bd87049d4b02747524f1b822e3c5a78cc2990bd53c5e03581b702a53c4603581171e211cde3dd87369e2b076413b4f1380d63c460d481528e8b1c943a246ed8dda0332787c1d903f11ae635c80cc9d470c140668ea302bd3c361b683009e170a642fa4f099de60d7a783c06101da029c03d8f058d4a1ac2781c113028d08d618282349e030c0417b4eff852e0d5277ec09504693ba63128ee89df70ab41af4ef986520d6238dc7d30e3539f6034804f1cf93bde3af87250d690f26037845906f20f22767c09901fa09a47674ef580a2387a779c7c10e513bc643e8a19025a234a777c64d1ddb199c3df87d30fa11bee3da86fa8d3b1a743b44eeb8f0614f2774c6310c993b9e36687009dcb175c2fb47c18f861f02771c6bf01991d8e3e987628cff18e4292867e9dc316646fe4e8b81f63a2a3eec7df0fba3992362c6c50f9a1a8a76fc45d01d11a6e07c869a9dbb04142fe46fd8f961bf276dc1d10af2083a76cc7bb0de11a963dd86a49daf018c0668ebb029d1c663ef87188e2304240e340b9813202e237fc6ff0e220aca76ac04f010d1abe3e686ae9d1f3a3c1594e038c1a199c70187b69da71a7c33f4ed18c4a1a7c7324ecf80ae02d2764c7cd0dfd3ae675c86f09d6b019476446ed8d6e1f2c356469b8132013405a46998e8a033434d86c08d1f1bb437a868f0d321a843a18eb48e7f1aec0664695819a1adc35d868f0d2a1a8439f8eb59d6a01f2766c0cd07761aec765c7bb0e7d3b260e882089d8f0ddc25983c09d8b01e400281468563029c15886af0e231f343884ec3809e0212760c09f1d7f115c0744ebd9d6e0332366c7bb0d993aee3668eb98f761aea75bc6bd1c5e051a38ac6990e293ad600483ba9d6717644cc4e8b8132062474546c98f961b22758c3c50b193abe03c8e8d819a3a3435046db8f5e1b6a756c3ff075d3aae04c80b69d373a6c3764ea98336051a753c7cb0dd91b5e3e686d69d4b0764123473b8f961cea751c6d70f9a1ae2750c0d3058d1bce07c80848d9f1b3c3d786f29d3f051c03c8e9d8d923a6e3e586a09d331f343624203813a080a74bc6990de93a563f087a38fa61e8a749c6f5019a1a6435f4203853a090a0fdc1fb003e080a748c1d1040d3a3e066870f1d1b1f2c35b4e8b80aa02d2744cdf10c953a1e037837907993a160108e83806a07e2705c0531c153a0631b8e7f8cfa1a7e3ee869f0f9f1f3c3334e7d820202126f9c6311be539ee2f086869cf307840f186228ca718ac27386528d3b1a743e34e778a2a14f2732c6311cc939d6347875908e139ce08481c49ce318ec1db84b69ccf11ac2fc453f8cce14fc73387d08caf190431582ff0cad39be3c2869d0e5a0d6a736ce690a7939ae71480369cd31d8c733c7d30f01399632e867e9cc711ac2fa464f8c4a193a3b2c7c30ec9398631e86869cbf041c1634e5d8c56194a3b0c4b70ec21db63ef876c9cb70c4c18a82d10481396672a86229caf0b1415f80e89cab00c401985569ca7079c14f82409ca30a7411f4e4f85360902726c53b0f071f043e187829c9718b42b3866f0941392600e80330759391e02e83b29c8b0c4c18b809d03b20a74120426383b2098c11f4e4386760c4a720c0690206021271fc11b026d38f671e8bd307be2f3271ece3517aa0f8c5e54e3b8dda1f2c3874e39863a0c5a71bc0d701ca070271ac3f507ba2f42719c06f0791021e0348101010d00060048005000211141ee84af07720524718c7411c5f1ebc3674e2d81ba038401b4e2b8cce1e3c3e187d49c53076c0ee86229c4f01bc22f83c89c4b01a40848411010d313e2fa85fd0532313623480e8986f313c61b84af1899196631f86589c470404710c1a90381387e0808e1d80d2021270dc1011c3301a420780868393045c09c41c38392034c0e1465b8c56196a70bc62b0c7a195a70ac0e30389384e034810301113846237873b0f961d62707c45900de0ffc1bc83ca9c1b01a422c84070795382e0348105081a021a704c459080e0f22703c66706b21f443e987269c0b0c9433a4e038fbe1f3a700c29f048537fe0ef823e9bfb1894326855f1bf71efc3c6c7d30f1937e61298df78cce1c2c3da87d69beb188430c81af03620bda6f9c64d0cfa37c63de8def8fbe1f726f6c6250c6a133c3274deb8902120c01b43fd898a11b41fe464b8c4a192a1fec3b707f9) (q (ReplayFast.packedGroup 6 0x47c0ba4ff38ae6176a7f8c1a1028d3fbe08c81a702fe05d27f6c0f1008e10cc0554feb82ea049c2824fe980b202e27f3c1a906ca071a7f2c41101153f8e2f786749fc312b40a74fdf880a3f547c64dd188b614d26dacdd1088e11446da4dd19ba211146dc4fdd8afe16143114fdb880a0bc27ecc6710be93f5e29086749fab0b641728383870a0e0c3114ea3812a0a247514fd39d360822781cf030d9e081a7e8c1911d553f3e76383ac9f9b0dac33a4fcb88b20f2a135c26b01713f2670f81a9003a054a7e3c5e70d093f1614b810706ca0b1a7e1ce9b040d3f0620480889f7f01ac0da80e89f7b00ec1f6843300f63eee78280a89f730fdc03d86ab0ebe11ca7dbc355063e3e927dac28703a20254032873f1db2081a7d9c299058d3d5e0358f569f6317cc33a4faf85161cfa7d6c2c71f57039c23c4011860a0a2436a86fd1f4e004411c4fa980aa3aaa7cfc0fd00ae3e7a7d3c305033a057a7d2c2cb062d3e8e19285d304f10ce619c80e89f430a5c0dc8f4c9f3f09a405c4c4d837231327cec37307713e6e02f83ac9ec306d40358f6085e3054c0198e3285d30bc417486229f3311941e84f97850215d42ed4c4d854a31327cac465079d3e4e1bc8ddb88ca38ca6ebcddb08aa375a7c8c43301513e3e01a81fe9f1b11647194f8b8d9e083a7c4c1491c5e005a137c45908f1064e0c9867484db09bc1368674832b03fc0ca8eaa9f0f0de47194f8586f20eb27c1c035075d3e063c386c10d421d1403e8f7f80120ee27bec62b0ce916c633885fc877b082437786f70e6a1d143cf8399077a13042d84f7b8966053a7bcc48b025d3dde1bc83d09eeb15c41e84f7380ae3aaa100ce2904013dc603e8e9b1e853dbe352807c9edb119c1bc83ca9ed7014470e4f6986e60eea7a7c04d1d553d16397866684eb0a9423380e884e309d433882709e6338ac2b04f2d81f602e2794c05701fe3aaa791c0ff01713c8602a80bc9e0f04240e04edb8cce3b4e397835a9da3063c0c886749d8f0dfc1be86228e03067c3c346ff84fe092c0e786ff046d07be0f786eb0e013b0e0278e1c9d731f543c2853a85630a0410b80ef008a09441584e9f821211e217dc11702a502de02a8189016d0bce179861b05f538ee22a8e9e856302441584e3580ca3c826f9c0651d711f7e32e8ed28d2b025c34a47db85023ca234cc44b0d311f661408e3a8d1f019c3474235812a08d2211c09708451f5e04b8f448fa70a3479847d180ce3b6a3e6c44d1d8d1f2e32e8ed08f87024478347bb8cba37ca3dac06f1e9d1ece0488f2c8f630fdc71a407d80c201f203cc06100f101fe030807e80f7018403d408180c202022e0c65f0b8116f632f85bc8b7f197c2df45bb8cbe16ea2dcc65f0b711586313856082bf024c0af420780ca081a055c091015508de04a823682c3024c0b041638126058a1dec06707790eee03383ba814f02440534421812e10821dcc06707710f0603383c0877f019c1df420b80ca082a107c065041d08260328208841b0194106414f80c6053a0a4c0630291052e031814a829b018c0a6414780c6051a20fc097083d02a604880a8892718a424944918c521242247c629091d08e604a82388c9b1894326467b8cba19ea183c661060d19463128650891b18a4246467d8cba19f22b1c6270ac51576313855c8abf189c2af47af80d63b0a3ccc7c30f311e3e3e1878e8f531f4c3e847558fa61d52384c7d30e111b8e3e986e28d271eec349479b8f761e6a375c7bb0dd51b1e3dd86c68f0f1f2c79147498f961ea2398c7cb0e911cbe398872e8e1b1cc438646e98e621ba23c2c7870f091dbe3c3876e8ed31e1c3b447578f0e1d5a3a3c7870e8d1b9e3c386e68f4f1ed43d347918f6a1e4234bc7df0d2d1e863ef87a08f2f1f7c3cb47258e4a1eca3cfc7250f3d1df6392877c8ebf1c943af47398e4a1ce23bdc77b0f611e763bd879c8eef1ebc3bb47738f5e1dca348c7cd0d211cd63e687348ccf1f6c33347d58fb2199a3e8c7d10ccd1ee63eb86668f6f1f54333460d8f72183234bc7b70c19005e34b80168d271a4c00b46918d22005a7b3c305033a0a241974f4380ca3d0a754c11300c63aa233fc65d0cfd3d9631f86529ca702747294e4f813a393a728c09d1ca1196631586589c7f016c71f4263813a098a704c06f1c1102f604c80bc8ad318b42b44425813e109210ac06d0429091e04e8246847f027411f4241813a0902121c09d048537fe04e8dfe848b027412244a38c5e128a1e5c06f0795022e034808a816b026405a40bb813202ea0a9c06b02a5159e31685668adf18b42b7456b8c5a15aa2b6c62d0ad912a631784a8894b18bc25244a18c5e1282253c62f094d022603480888cab18ac32a4175813605d21e6c06f07990f3e03783ce9ec718fc72e4e278702389a709c0511c25386e0298e1a9ec30a9476f470b8f6a1c2a7afc32104e53c0e0ce80651e0502de04c80fb016d3c7e0d681c087a301bc1e84e91835a14d2391ce370a691c7e3bd87228de30a34032819d1e3e3a4437887bb0e3d1d4e39287528dab1f2c36a4f5d812203bc1288045014d3d6e01983b09eb3026c0d98f4c9eaf06a40744f5583ae07f2766c3df1d99380604e8e009ea70a7c2f546bd88b617e2066c6bd01991bce02680690de53d460288e409e9f042c22c80e89e9b042c042c45b01d1) (ReplayFast.packedGroup 6 0x46561f883f31b8d2d9e8c98b7507e22d9a8c9c3db07ce0f946d8519183a238d28c7c3e507ce0f846ef4eb5850e3ad28c6c7dd1dd1462e5e883d7179146260b682cb062545663229158a18f431c2bd41d583aa0fdc1fc8dc683ab36fc1fd8dc083a707540e98696a30f0f645e251858cee14d28c1c5490b8a157a5dcc54d0ad12eb65dc8baca30319d41b38300a2ff1d2c3774595851a1bd22c8c5950c2e16428becd31049a352a82dc62d20b545563219154a2f70ca4732517981c200a4212517786ee107a8bac7630f0245ce288853c9ffb00540038ffca2e317442b3516f808201ec1cb916d8e6a1a8a8b5c64105fe19528b4c5d50ce9459e23e848c9fef0dcc7fb4bb7842e08645db51659e3a0aca8b1c73507292e46037806b00d22f5c5c884af179d45863208e5c9bd3083c367814e9b93071c19181c09a53037c068906305fe071a693cdc91a4e34542b98d289b9337a46e485751b9537a62bb85791bd135fe0378d7ea2bf0d643f3c72f0fcd2ee610b8bb8a2bb19d429083aca2b7037c06881c6a2b301b4035834b05960bf28abc21d0432331a8aac06f00da17842ca51538a9a164a738c47d1ce214ec3b6877ea2a3398431e83630ca9453e353874107c20ee4004807a8d1f1a3c104514d848e09048a5c2cb22930c741895147835e054a8a2c37307ae0ee28a1c1cd22830a3c104513f88de3dbe7b7875c8e0f0134383513d8886109c20f83950e6e1d3289dc467079544e607280d7038d44de06b80d50d0617aa3a8c6450d0d108621085db0ef61d42793c1a505223c9a89ac19b0226053a899c06303463b8a898c3890c4544be00f8136a25b0a1c107512b80ba0ebc1d8849f083143ae0d0814e8e0f03e40444237812e16dc0e8823704120abe87586f6846f0abc11b870721d71c942ed42af855e43ac2ed5129a0521942893c623224b118c1c48424a247107428451218f721e9c2dc511f82a60bf2838c31b20e13d2e0358f4aa23b1efc3c6855ca23718f472e5119863619d288bc5e10c861a1288ac6330c95444e2a4855ca22319141a08688a21f06ac843510d8c62192a832c51120c9442e2a68566a2131d5c3c950598ad2159c02f9058a20f0e7c1d380369eb700747ad51058b9a07b41568258a207016405e5101974e34041ed8d02a1ff33d468285b71a1d3f4e7e9807c9cf7190c73d50fd84a2304a87dc5110c5243d287cc63d0ca943de31f8654a1eb422c29e50f38ed21232878c0990056006c04d90ef827a065a876c0990036027401681ff04f1436e1908099013a0b0486d50eb8ef63b8a874c5490abd439e28f8674a1cb027c04d851d21bd438e06c80cf0381438628987b6a1bf11fc28550dd803600b40fc50db8ba609da86cc7b90f22157286bc7a70b75435600d802d03fd409e81385baa1a700ec03d8f050f651a7634e848ea07b40f43db50d1a0ae1232867c29b03be0852866cec51d3a051a865c295218143264b08953071e250a863c6030c1612da740c65d0b92176474050c583ca079c31150c38c46079c18b50c183ae085285fcf23064a3aaa85ec10706da0b1a85dc097089a1e1a85cc2291a1942de14681a50e7d14be29c852ea16b03f412f80b8a16706c41868174a16318dc33e50af820e42b60d580e8a157041c854c1ad01d1429e6ba83ed1b15429623383cea1470a4c12050a185264282797c2491e5d428612d909f83b208fa3eec7dd0f7942766fd864ca13715242b050998852109c5f6509797ea05645ee5095821203ec5f950938b6e1bfa848c03b085202a2847c05b0279423614b82c69e4b3c94238508b8f0a1f527bcc0491ef142262db85dca10f027414e80e88d8b0fc424586c500f54216087811317bd1b16362812ea107174c05c50818d221a8a75dc0631d7541fe02f80369dfb073c1278efca0fb154c83dc6470c4541e622985730775417e22f905e9ca30c3472850778b760c9c1178310a0eb03f405c5073831a19d2838c33505960c42837c5470abd41b623e84bd091d419623e9064a0d7149433f90698a7a419e3c287e4a0cb12f433f848f0eca1f8a831c6410ca9050608c81748277050400e813aa0c311fc250505f87020f2a82ec5d10bf9416e2e88674876718ac19285d30ce90eae1d58021076541661bd83aca0af1da43ea50558b861f52829c51d08fe128a828c5c52031413e3b1878d0aba182c246504d8a2e0e4c21e504b88fe129a824c329060d411e3aa87808b7b1f3c3d085bca08b1ee43d385bea08718742b4856700be0df41d650418a46141a81fc51f02da141a725c3a31c9540f63b2848ea07718c43275039853a0d5281bc7350eb540d609a84a6a06715442a78036a0231454808503188fe1412817c6190a093cde15e8f36a05b0c7433a502b8bd203a2814cef306b5409e3d387b8a04b0c9c1ad50239dda192a810c2c10bf1407e313865f0f9d407614f901b83b2090280cc097012a403280bc6270f714056776864ea0271a041895011812602440be500f8f82193a806c5490b7d402e03287431d963a5c39f800d0411402604b844f0f0d401e04c80fb01d1401600e81f8a0070de42008e32a00301647554333860a0cca7ffc22906ee0f9c7fec3bb1cea01f2042c1ad021202123e6c06309661f34718814e9ff718b40ff4ff9808203cc11483f300f93fde02083db077639d403d4ff5835e))) (q (q (ReplayFast.packedGroup 6 0xd7405082a904ed10d627c841d086a28bc18e865f0c5228ac50285c5242110d621a8a4309a618a49068a37148a4a44505443589f2107421a831d0cbe18a451c9215141a48463ea87b907261d5c3c8843d253e426a21ac4f92486134c21a88cf11ae23242a48393251a4a9221ac4d3086a27b44f289dd0a920e4c90892a4886b134c32f8629063a10747d2815d09f640b430a8311064e48ac95486310cbe10d4503522b8cbe18a45078a3b0b8e0e4c333922b0e5e0aa41ae52a98b8a448484592a78bae398a952d1b91bf64432475c5c70b8a23aa951c76909254a7e0f480a104f149f65038a090bb2448227cd29309f208f494f927d04b615a41c49125084a115c2fa4435a02a193c3df87c70dc61e140be84350a854a7e94f8bb90066096c950d24d08494a7e2a685690ace07dc94ec37b1c5a109294dd25f0849493622b924ca533121c0b98506a52f186c721529588ae109293fc5990c9949f62fe85f708ae3d4a915c5cb0faa1d5c21c912788d617f227cc22f063a107493f84f9222e48b493e862924b248ac5058a3d0726172c88e44f98c5618f49108f7d0d0a0c2c27c9126a5270d2c92e5259940e28dc51a85c724b145d6292917520d9415e82b8492a4cb499457d527f845e10749168629241a49fc5178a37148a289450584bd0a4a172c87a527f8c52486c5158a21097a49fa948c6310b964052947c2cb20f94a362d388b0a51728dc2d38928a4ff49fc90d8a2b144228ec944c52521e94a1e93f85bca50b0e1c21252838702117c2125281a08a49fe2e3922b140d49f651c922b148549ee20980530831490e28f816d248549e62e287a8a4ef197c2a485c524eb38ac2af51218cbe15242e2912092f316ac2cf8978a0cf419c29d51fd813e00dc09b91fc8f0714f43c1864aa4df00841bd926ea01f18c4807527386423df2938c7a50f1e444a937c4a7023204da936c6250c4e28e2935c625105d482e31a920aa35346a41af52698066008409e4f099e12193a933c4c715a540362e2900ca4cb12f4578526386022cc2930c7690f25497e1c4837b0acd4976322868883cf079c0ec8568a477197491d525b8f7e194292cc54b208912de24684b707aa14ea92bc4bf143d1ec631e8fc683ab07543d852559bde19fa929ce1d082949461af8ef30c99429e8538bbca49f00840ff524d88c617e2925c0e3038d15ee1db857aa493152c2ec85c0a48f18d451452458cfe419c8b952438a0e184c8165241948a19fc512523f8c4a18a450d523d834e03a291dc7a90f7e3ba291cc5771d11411632f9044a46f13442698aa2a46b18c46fe52338f7e192a305c7630f46123430585bea4631494512522f853e17ea916ca15143248ae313921aa453134425e89f2a44f0a7c2fb522583be0a6c1235223880a1642910c63d0d11487e2638896a43b069c0e2521b8cbe17142a49044a43319743189014a42f3bb432852159472171452152138cc2197c4ea52118b4e24622dec65f0b79483e26884d313f9483632e865f1489482e2639014a27f03d489f4421889e1082904c4df22513ffe2258ffe9d470674751511d8b3244728a7c0f5229d481e080808aa27b0dd489e51d581ee0ada85bc065216d14be223852e8f9b068c3e6433385120cca7f9c4531fe53c0e1468f028d3303d434c47d981e61f628d1c5c523a9463e235918e9fcf041c7f35195808a468a8c3c3e7230d464e8c99194a40b067c0b14fe183463f82841c0ff21053e460788f90a15f0a5c8574fbd81e23ef211ac2890469108e22784228faf112c3eb47d185161f423e1c03b0f851eee31287baa3eb147c8fa50198a3a40628e4c4432391426e2e2909aa28f047c8a3506d8a2241b285fc0ff217d480e0d68e7284d703fc1354fd181f63f423d9c0ed0f65390e18d8e4284c70a74131419580aa06526ffc29b1bfd48068f691fb017147fe212847f23fb0dec25351fb803e00848fcc24101ce10928fbc5790d1d47d60b68508a3e719c433791f182da47be2838621062d47b606a80d7048247ae01a8424a3d311a414f80e8a3cf1194801501f8cba1ee280cc16d23a120ae16582f4903f20544158513103d20ae2e888230b8620ac80c87a1203d47960f68804a3c70d043a851e18b3a07b42e6906ea3bf191c17c91dd8c3e164a8edc62105f147661b691c0a3af03fc05d468f9ffa1a3a896c1d12259365e6c38d970b6e34da8eac3932135474e31d86350c722c3a8c7c3e1234138f6323854d0b1907560ea8e3c9c8b0c5c12d8e448f6307545ea87b117b107568c781d492830e4c1c889409e9f03e47a751d188fe141a8e7c1b3028147363118ec72397155401b4e898c623a2433d51c986ea109c20f4e4f83be393a8e3c04b07d6156c1cb51c5916222fc0f688cea387174c16351c1820e071a8dfc295042946f626184c9099e2b7a8ddc0211c6546e62e5855ca23b18cc2a3911d0c9946de06f80d102fe07028a0c579228107c635886eb03e146d633d8df10c9d422e845854284c70c2413151b383f215b28d8c62f235f18ac27451ad9a521fc28d5c35f0a8646a63c2872ca34f068c2598148a34346841f683f31b81469682983aca30f0f7c8c351a384a202aa8d0cda307f2369a8cfc5d1221546760c08eaaa33718d4327519981e6087414087871d761a840028078a32f0f8c1f78bc2a32b46546d283fb1b4d) (ReplayFast.packedGroup 6 0x24e2952c6330c6a2bda811c62520454a8e775864ea53307b448e4ac18a3a11fc250905306f601741d7490583da248a47dc0e7120906fe06b81be91df2b04477851311f52b0628d8515157d22de28d88b691fb191c8e648f191e22b0428d88fc91e3144c28a88f0a51b2bf42898ac891932324502851b11992326289851511914a1e503851b119d4a1628e847f2503017c02d84a691e71744479527f8ba217d293ec62b0596190431150218ba6408292cc5f5238617ea889c2cb063142762e2909d22253a567338e95142d49562e687a8a1e743cc3c951fb9c56444a8f9c77b0e8547be25d88e8a36728f42d08928a2f319ec953853a958b172c3c7c39311d11ca63c78728942f176431b867a932f0e4c82748cb83da37f2281c12d1101028e94980a2870f12cc5fb40a38146174c4cb83871402232c50e851b0ba228543138a19083a44842eb85d924b2285a1c3d2930146174c20e8997070e234c2e885d30a3248348d9443d8f3a1d0a21dd2a30f250e1e21e83870cbe028c2e98997083a140c21d86472506174420e88c90a322b1489292588a0719a42e991790cde4a6428185d1140e233c05291ee8a07191c04f89c320e2140c8fd90c5251e00da8f7c5d1140e145c165862922f2174c338866f0b861f54373817d02ba49548f7831308c647b41a49086887b10f41c3c387014528d6292867a932f19bc87791f2887b197c05185d1083a265c20e80a3087a197c2e885c30a9616e43d287a70f1e28d48f0843b123928d63148a071413145c3dc443d8ba2197c21e85d9132f282421d8a34887b197c5078a3b0877145c21e43878ba2174c334841d132e263c1c982cb0876191c92c8463224a10941c38622a4b34a0c2e9859124aa393c83852558c8e4a0c2e9858d0b220e241098425120b035c22b82c70bf510ee2e985d1132e15244c785c3087626642dc87a50f1e46e42ce8904a48b12ec88d4ee18a8e18cc770524389a628b278cc3130c9e0c9c92a87bc9e173c2c2fe476f9e3217f225bc7850ede1da431c84b6a45b14943ef44b788fa149425b51f98596191c17c51f18e5e3bea868c52524893e963208efd89d63972759c4c109ae2a32740c1071c2a0b1a474c62921a113e6315911888773acc4cf44358c7a1a12051d29301450d76319927e814723a47d2843501460d744654435814623a427c835d9f4a10d2051c8e91f4a028c46580a314320d7474080a306ba107421d48d188d61d5a21dc9b10cbe26445008a15014a189c21d4757855217ea21dd1210faa175c3ab8e630875028e4748fa506ba028c3149283083a483446488d7117e234c2e391f111e610942318e3d1dfa23428f8c8d3241a107446488cf087b0e4c2e386290faa1edc90d87570f1e10f412791a29f4b147c18f91f081470d740518fa4a2630e1c8984fa5883a483474091b29dfb1ee43d38e6695d313042698ae8936317144d840a386ba028c740d28d11e700d401088f29ccf152c2ec85b883df17242e3898e814723a405186731f49028e051835d253e197c314841d0faa1d5c0f7831b1efa28e4506899d0726029421e41efa53e197c941841d03de4a7c32f86290faa44843ab85d71cce0e4c73184389ccf283c506927d1efa16447ec85f7052a16f608582c683df18a420e8a39140e265c7be80a50cce1f543748757087611ac0be815d1fb2141c2319284814723a4941835d060610740f7867309f60c5418b83270c36187c94f85bd158a18a4051921a8b7b197c3148a3b132e18c43d48e810fc228d42de867c83df0d740f74ac58c52283c93e91210b7b175c2c641ef883a16f494f865f06062b1473380a38726152432f86290faa1edc89087570f1e0a2c21e91a32372029405181cf1dfa169c0f74e678cbe4a7c562841d250618a404f8a0f24fa44842eb85f50b2217dc22b810b084a3ccc1c381710a0d2b16314841d140e265c05286670faa1ba43ab843b08d605f40ae8507070e490c21245bda53e197c314921b0b7a199c3ea8a07132e175c3868757014a095421d82a91ccd23a6474922d09f22b12877d1f923f64804877522d86ba23a490091fb23f2143c28b851921de2322562c35d23f247ec90088cb0a3e43ba474c41d06ba08bc8fc88e9245a0d748fc88e91c9e08bc941841d254a2b1492c928111a5449e1549126a4b3147c0b691190c26141a562c35d23f223a4727822f2506107492c49c386360b2c19a83129367270c2e685cb1365270e4e185cf158926c62e485c71361496690691b30c524a1c90d85d70b224962952c35d254943be18f816d21dd4a0631492872502486c2eb8545119e496428f816d0b2e186428352a5a3da4a942128035244f09041499226a54b039c163924ca36718a48d9528d884a115c921c4630be947e6018803323f146ce4cd8a371416173c1c980a50faa1d5c21e48e9a3f623a401a88f387120dec8d948e9884a079c716435da4860d74473c43509f2239c28988f289f3145428d8aac886b145c288851911d10d7618e84f906ba3e947be435d886a286492184351196490c21a831d09f24a3432f89df247e0d745004435a52610d294fc5c70b8a281a948c4c1143d10d618e924309f24a3421a831d0c5a40b47d2c4fb1f494a36160922b84e609dc02b8eab01fe17f2908c4bd156d0d762e3866705961ba4397831d1c720c440ae832702fa)) (q (ReplayFast.packedGroup 6 0x455e32393210c452ece5d98b9922ae32da445c88b25954cce23f900ca6630be4997c1230c454cae06a80d306a945764eb8231148541d602c915d20ea4574994905ca6430b34990532980b23c8a90dc0d501ae17aa5d9d21b17654a9623f92a4a6430b3c01b531d88b611e28aed15d04d202c42e892c0a62b17ac2fd52c1a58217f2964c2a304294b0623c845d0bed37c63188df0a54b147c28581670a6a11a422d85fa846f0a3c11b51b58c6246d28ccc0652331499e289924188da150a8aec05922b948a623c85f889231444248521b8446085c5d3515d864a174431685690a9e4572905c40b22c148065df8d4f043a34328fdc5211bd600dc09984a2a397167c48d51238c420bd2444d22911112ece67b9157176543be02e813ca187190480c5065823604743115019859e0bd2807c1ab06a92bee57d8cf704422eca806c51f0a093c6624385069cb70c049714cdb8c662bda66ac64d1dd24a9257dc21f04522e9a19cc0b104ed0cde19b833895d3119420c4ae5883249ec70e4ad382da142a55bc30105e52ace18082f8937b330466d85b719a926e6323858e891f0e4c2474681803604f4964448f87222a021a6c34d0bd21a1a0b2c165258228ac9608165146e4c8455b932115f6123c340851102ca4b0418f8ae915ca2b4c0b686311e31123e34092c102ca2bec5749321063e05b41898327091e17244dc89c721a226f2247c31f02da0c4c19393211cb611ec18b92c102ca2bec57486250cbe1f548fd8769091e04ac9008ab295d32ba49334dfb8c4a482a586c513140d2bee960932902cb0b2c0b24af18aa6472a0b2c16525b22bc20b2c16515f628ba4bbc5a712ed2bee5788165132a287c31a8dfa95e3059498e48cb8a92171446547b98cfe403c3f141658d022bc40b2831f02da0c4c19387b91326264426390d08f730c7c0b68317045e0c4c193851f0b9a4bf433b865d0c4e1ea43dc87cb0fc21e9c291924122464032578c68115e105960b2868182da0c7c189862f08fe406472d86812185232e2d388ca95e34c845228165264228742698511063e05b418b822f0c4a197c2e2921b083a2ace98a91f48923144c5594165859612440b292c126422c445868afb15c618a458489c50b9214443d487e1063e05b418983270cfe2bc2248c165146212449908ab78c42396a248c16d063e0c5c953801f06260c9c0b289c90c4e4c84588932b0a221edc3b2851f148e43bc79685230256419455b83930fbe1814248532d8e121c9a21dc3930876468a4e4c5cd0b8a2722995c16514354ca60b28a38a64f03dc23853258bc2445c2fb8fa10be949c6938922c9d1f03dc1428e8ea64716642d389729bf7171449189050b4e37ea990c31f21d14c7e28b8a04a63b059451850e982da4ada6fdc64b1bf643a298dc5e9263306f40745317a4c2468a984c393072229ea0b2c165063e05b428f8e5b0c4211fc98492a68e8f1d1c3c9522d8a9216ea861d0c3254d43be28f816d21de142272dc51f02da0c7c81f850b1cb64b728fdcae515a618e491650df8cbe47ea86bc7b90a92435a823c52102da437a21cd04708714c5629190f4a5af148c8129220936705b496b49b1936226ca989c5fd1ea21052988c38307a149de3139276a613007c0189308912f159c02f81f89113225c54284c91111495e92b8a8d098622326f8c64f1be219f2987c0e508f14c363129218a2f31e043f09178a3e347c4333530b9d321cf244bc4c509ba225a984c13d1e5945e631c852522f14c1e291832724414c1602c8196a607441c2b34e8380be3a0c1d6530185b60c4297fd2dd0a1505961a58164a5fb144c2888a00a5f7035c29a4b118cba197c58852c18a3e4b0297cc46108494bde1c59170a5eb179c23a85f4a5e715342b552f18a461a22977c5d117714b4e2e8856e9c9b393432741ef83de4b4c4cd4f2d9e5a065a976c01f006a0eb2975c60511d141ee316854d20f54ba653b8513150d4b9e2a881f8a5cb0ab41ac4e5b81b2396a011c09b00464b42907c2d106213ace759920f1116227c8de8ad69d674b9c75992e4a5cf2b4456f84cb150d4b9654e84bf15d94b8e0a982f2a5c311842318434a5bf13c425052dd88c214d296dd2db10de13244f952db89ba131443a52d9a5b221dc2678a1ea5b3137c2638874a5af0c7c96392d583560c4a90bc625242d4b4e2e78a0aa5a30c4c18a809d05a14b3e04d809d0629222e26f84c709b6222a966c0cf01b2071a965d2cb099e138454652cb911a132c45042d185a20b4c01b52c9813602640cb5297a52e4b0a963c19701f6071a962c3111ca6188a961c33b0d1141de1bd84249397272c2e385c9136d272e4e585cf159d19ee833867a959b152c2ec9077216126d656685c70b9226d2566c9c90b9e2b32960c31f20b54afe2e88f7ca57b186424a8e5ca2bf457c33e511f866a0b2c88f52bb8b26163c95cc4671c65396e07181b91cb538a671481f882cb1904165831f02c9480628f9201032d4ade165834b06254ad6165834b062145d625e917482cb0c4c188816502d2393c88f51cd806e0b448e652b38a4a39da958c5d3205949be2e88457253505ee28a817a8147028c23f851d0a0e05c480c926f084a035c0e052af852a17da956c6470aaa188a955c0fd0bf14aa62e98566837f03940df52a7862e0c4c14e8240a02b189480a49398b4a) (ReplayFast.packedGroup 6 0x33125c8d11b09761ea487a872725ad214631390d6906b13049c2903a905f113422384551ba920960d3809b02123afa40ec1a702e9005e1ba804b002d1aee03086ba9033028c14f846323d6091a400c09d013209c44004813884e471a407c1a3095a4d22404c451228904c63658e990261200e04e829b01d11fce225837707711fc61ff8f928d8b00f436247ef833605223f5c1a31ef5165e28e91d08033006440c44b18a3e3df206fc32725e101ae079807c80331fac6948019101e037c0368025105e37b43e4872f18820d6a00cc4b10a4600646948803103a01b4035915906820bf430a87eb099220bc4048ded0f7e1f1c3c28e770fe60c8c28f86750b86198493587a90a26204a258c01901be034488881c68033200c40e806f00da01ac00c84bb272220648cd87bd1bde20d4292867f236a0c9c2eb82fd0c3e165c4128a171051038639b83968033006407080df0a6a2074037806d00d620d432e87f10c4a18c43f7903b0f7a37bc40c85250cfe2e446e28d21193e30dc14684b12472043c0d08155028e074c7c547ef8fde1fc640e87f110a213248d64851900621423f8c8350032038406f853510061fc4428ce5d10a11fc640e806f00d614946948b91193e30dc0aa87f09ab305b431083128033009400c813d01c2037c29a8025003211fc28e850702fe04da3f3c7e72681345630d861902da40fc18f901298cf144c3d44c41864e396a401c80322b526ce28f89b28fdf1fbc40e4bcfa56205923f7c4c709be1fba5d5c5cb1bf5200e322881d1032038406f806f00da01a429a88350a4a2eac5e78d151afe200c1b6821d1ab12eae40e8819106a14949c884c70c9218649c9881d103220d4292806d00d6038406f853518ce01a45d58d210fd613b40aa8c41093a46dc283539380de01b491c88250b22175c8da52398af248e29c8cd29105d4e3e1ed8daca71b0e8c8b852a38a22134c951538b9a0612cc6855081a10201f234ec69d0c954e2691681e9045e09ca136cfd104d94e1e2e982c10bed4e163df876322cd4e0e3238e050c3e0bf29c0c5d126ff0e8c885537d8b124b228a7c445229d475614291d48667067419953458a464d12569c51f15a548b62e2922ca32b03bc8ca4f198a3e3c6283ac5d520e94a9632e92a4a0c314748304e3b852238ea75ec0631d7941ce1919072a6f70fb4020807aa4ab189c92a50578c52415a9bcc5531c654dde31e8685054a48829bac04f01114dce88b85e11cf63e842fb5371a64a39ea9b7c05d07594db60848edea057179c815536b853242aa9b4c345068603a23b7c76f0be91f763ee910c857709ec13c82bb048d4d9e04d809f0a154cfe8c98bc7267e2f629b2cde51b8a0f9c5eb53618bca17ea7dbc6190c3604a2011c31f0136027406c80db1f6e008a9acc0f901714d362a783a10acd4ba6662850aa51f0ca43ef5229865227328e9c61f0c2e0bda2c3c5870c45428697485110a2e29ea702c6470b2523ee2898dfa846708cc290862d0ba2381447d50758aa207d42b44a49a44a29242c7505983ce091a524c5e5048d08ce47d85d124522ee40fa81f70a9a467c9a690750c5a410c82c8325010e0c0427983ad06f200a40178571251e42848e991391d660b0c79b84791a6a36146108d8b1afa2ef40cc81d508521a6453f8233149148a647d83250ba218b49148674a49703549255229a69a23ec83a922926b207d419285d12272474c16182bd26c14d661929364a45317449ac88fb26ce48a419285d10ace187c0c18e44a6cf4b4c914c8fb09e64d3418090750ba248a40fb8087075a4d641bc90cb1d6634245de8d931afa08841f38577129548a6192827904f608ec8e09139261e48a2850d0a1048e0354073829f08f217ea9b2c5d126a64d8e2a89354a6c311e4914c5eb0be9474e13b824701aa039c14f922899b7474c66d535384f209ec15e8246a697149475c4aad89be2ab2973c2e50c4540a611882529e173ba4741c3292051308e66c8c23049e34da47dce831e16174447d847f094e159c2b7813525cd23ee9a68e831e1623ea999c51314654a9633089d891f723ec23f93330a1606cc95292190a6923ee83b846311f543f60d5932b038d36be04d809d062d36666d78d989a5b34b487e8cc09a5f486c2fd4cc5813e4d2a60dc1b90625305e2e89358981b30346978c1b049e332a606cc0d0496094460b4c0d981a0934662524d8ba249349a9535f8a22150a6d9c051010d0b1e06780db058d36be6d786791b654d764ff85ab0b3e261278cc16b1e314d6e29a8508a6a723cc212521981ce4d4a7d6c62524313c2e2908e839e1617449ac919f1d062ee2785d34d0ba23eb47858e5ea61f034c9875359a5824d5e90d85f69d43038c7504fad82163eb29aac5d10ad14d4e06b82c69f23011c7c8535183b2091244bc61f03b6225a802c03120094d3e02f8566a69b0c8c2e8862d21cd4d2e1bd8036a693043c0a45347858209ea9a2c44d1b694cee14e8246a43307bc90c52df8a424b7a965c2a1042941d696590750ba24cec02b81f90aa2159a9a1c2a50bd512462488a32a6830ca41ad485f860a217a965c0b120ea1744965856ea67f0f645e6533d8602364a99dd07525a538b628f8e2ca67335b46c886791b2938b6243816b1c5a4cde97c850a9c5b147c8068507084a05ac716533582ce141a965c2692581)))) (q (q (q (ReplayFast.packedGroup 6 0xa043e58f39088a11242238bef17f61c5c5fb47cb800600347e947178ae206b4232806f0b122f8c5fc8281043e1a042f2808501d22fcc0808b8507f21f2c38b8bf08f97025c2218f388e2f2fe40808b850b122f8c10f85710f962fac38b8bed27463a6c7fc47cb88ca1e6e3418e908e2f0de497c452b97ba425c37a400f8e2e003c29591d4801f003c295c229044a2e14293cef517c1003e38b857307be0a1407b844500ce2c5c58d82b3001e0eec3a18ecb0f3a1dec3ae85af0b663fcc2ef9013264e11cc28992550f9e1f843d090510e7e0cac2958e64801f0a1407b8717056615cc1ef844500ce003c29383bf0e863b2c3ce877b0eba1cfc2d985df20264c9c239832b0a56144c3e54527801e0a1407b8717056615cc1ef844500ce2c5c3cd875d0f561cfc99384730bbe404c28985270c720cac3ef479b86e62fb400a8009050a03dc38b82b3049215cc1ef86a51db21e6c03e82090b5e2e145f1855900a63d545f0824b1c9e2f9238bc57307be0a1407b84450e261c3c38b8ecb0e921d7c83c83bf0bbe11cc1b883770a4a2fc497c8bf6a26b114c8928bfa9dcf2fe410d8f5117c11af6074902b0d7a3f1a62acc55178e0f846d54c5587aa0f6c5e949b78b9a172c4db4adb89b2137c56d4c01846a3b9c89a4bfd97fa093c1258c0097fb2ff41268c54917f21a445f812d1321330e28f9334997f506c65f82831985506e13f828919913dbe07a8f6f282150661b99078a82f119c9be8589006a0f42a0ac62b05820c04a09c62b0c5e4f3c2768b58a1a703b486952638c56498aa08c4271ba9503614782211e71250e4a184d3128d4f6e0d487109f7303d47dc53cfa79e18ac31793db097a131c50d53db8c5650349ed540f88ce0f4257acaf50b4e25aaa06c4c11461502e77b8470a1130a2c84451ab8a2a46aaa04c0130771501e5cc8cd91a1a08645df4b99a80e088410d8b98a80f32dc1138ba6a4032bec90045038a06235aa02c89703f532d607f931c974b086c1108ba286d304241b48ba1835a071a5cbc12502e92e4e5d08ba5196a2e4c5d08ba5196a2e5a9bac10526e92e965d08225044e086c5d24b93843e2e4aa01c9f50a2627baa00c5cb134d46a68d4853ca7ff0f841ea8bc8a57b4af427550e3803600b487153fd8a9a178488b864327fa163218ac09f013a026c18a83190ce618842854fa3813202747d150e383f24bba340d0e30a3e036401590e5019e071c1918680a7fb467c2e887f10be94d6e06e80d9013e026c9ad4c3b849e093461d51218c4e44829fdc61b0c3e16323cfc03b0b6a4e7c3cf86aaa7f3145476d51a187ce468265ac2210452089c65a517d859636ba5c5c09d01360b2c71c4b89a2fa30725c3cb8927f22e1c1258b8aa7f309341278b96a7ef0c9413b53f58ba217da8eec61b23b94fce5f0855b17d94fc68e185f4a7df027404d834b22253b3603380f11d994fb606e80d90a692e5604e809b17292ec604e809b063a0c525cac31b06292e265c48b9504a22ec29f5c5d31ef94fa629093e78646416a9f2c65f0b8e146c3d453e3863a4f8411e920ea7c300dc0b992d0a7bf119c7ab4f1d9e3a0ada0a5c10f0295082e0e6821904154f764918a2b03da26523b8c73b0ee14f6e3178a129ceb39d43f953cf8c5e21d49e793d989b228429ebc6a100f14f5639d87329c2338443f953d387fe2dba9e8c0f526f54f3e3158a26a79b076461b50df8b8a437a91bca97246e2a2244ecadd09be22729e5ccbb0be94f2623b85fca78f17949b653c58bca17da9e1c66b0c264d9a9e0c64705f94efe2e8927f086a17da94dd2e125354ef60d38f34a52f06b40d39296a7770c3c27f92c4816302c413d53b98c5e0c947eb53b783da460a9dac62f26e70bd417c81b52662054a919c33b06dd413e82792329f07007c7c1536b8baa15a267ec1010381333e2f085d126e617d265dc46926d5306e0d98c1a975b18b476885d51fd12e8665d8bad174132ee65d821d0432333a65dccbb044633f25c7c06100c6019c5c7473981e608a439c53b38c5e147433a4435886a3e8473053b18cde19cc13b4c9f8a42327a9acc04d26b14ebe02b8f22a75b01742504761a2ce11f43b053ab8c5221ca9d4c0551e45047608c811d0a0d4e9e29084a6a74b027414f936ca7470a3410651238c32448a9d0c1cb048147de22991f6a73f03b403e539d853e091a9cdc459079d4e669cc8cd91a9e085c6865399a732089410d8cf6a733331c10f8cb6a72f4da43445395871e46e29c9c02101114e460f68a3883e3011412881f1232949ae01f926aa71308a40405385842a0b8c73c52f18076029a96bd065026d4b1e862823ea4d7088c03c52399582142a8f9c2210aee1a3a1e4c3ff079147ae1bb844b0775474601d807aa38f115c83b4c09812a024c604473984fe0ada35ac7390d693f960828fe4a36f21dc43a8525110146b60d481c6a2cb06a4963413d809e04f28adc101038d456622f838107a1450e2ba91430dee1e7c2d75127a0160eec86bc00f002a38d2809c5c90bb53e2e1bd92f89ef747cc2ed4f5f8ba63d7a75fc0f322ca01f26eac44308e135fe10881f89a53145487a47b9898e1ee21c4c61d0a0e142c1c492f88ed71dac3b1872f0f020d7c89385428eeb14b40b086d70ee9327e6f584a098830c6c18a81a726d9157e2a487910f4e4e242af4c3780be) (ReplayFast.packedGroup 6 0x217c10a814d0ae22fec75486d10ef638ea42fc1ab17d6069c5ef8e1f03c2077c42f8be49d1f46ec0444e1fa862038c0138b851d1e01d403b8bfb1c3e069c0d681d7218242145fb937d0ae22fbc3f584b308a21b4c3a283be9d1f2fe45c2819901c6089c1148be117d22f9c17082db17ba2fac0d390bd17be421412d8ea917ca1b2c1828e358dae058a0a6c0e3042a2fe49be8bef0ae206640698e351d1e2e141f381ad17ee1144a108bdd09661c84718814c9d1f2fe470e8e1b00a24bcc9f988629c6b2fd47f9937d17de12ac430485f8632217a70fcbe1044e2fe2199c1a9212d01d65fc8be906662f8c03a942e9c1b114c224844f17de2fcc5f88c01880a389a199c57504420cca4a8c1a917b90cce14781ad03562fdc5f5820d0dee1c9471d407583562fac0d68bf70cf211545f48143212e175c031833301ea01d45f98bf90d16300470687ab1d961c840398951080a2fba390c4b3077d0cce0d58beb052206b45fb867908aa069c5ef80930332033436087210e4a177c2b890cf06662f92706c1ab17d60a440d68bf70cf211542ef8c0181ca038c58c8571283a4e123d6c5f117cd1de6030828f0aea38d43c3800727ad09d6037868101d2421c13e82a1052e2f945f18be703a209d410486f70e4a3e5c2db8777a5062fc2346c0f50d7514be70e8b848a4f1624a0743bd820e2f9a025c1071ead009e1de802717de086c5fc804b17ea50ac5f98e0b17da0dcc5f48ef51c3e4fcc00f82e117ba12bc29392c9283e2fea293d2f312d10ef65f4852717ba009c5f7821b28362fac5fc868100d23bd470f83bd17c24fcc00f8225285a2f9c5f982950be23f94042821505c62fec5fa8bf70d1a38f4257867915e5009e10d8bf90202009c5f48ef501162f84204822517ce0db41718e5d0601009e0138527a842086a21ec2a327bd009e10d80690202009c5fb81ad0d02119407482a31e66022c20385fa804f2f7401385270ae2086ca0d8beb17f619e429181a10202012c5fa84ad087a1ddc3bc852f17e6101c9c98e0c8eef086c8678be5004e2fec22a941b17d619e43bd877708be42245f847778ef61c7c10d90cf17ca02540138bfb08aa506c5f5867905220684031868102023ccc5f38f270bba42241188bf11d1e0e047068bf2804f086c013937c8a4f2fec10d941b17d62f740d0804b17ea12b422a821b28362fac33c82910202177c3d687770a5e2fcc203826e887b086ca0d80e3004e08542c5868d12dd0ef670d8bf500a604040448e0b08062fcca158bee84372f8c5fc8101087a2fec1de8be71ea2022c70e8be107a6014c10d8526877b0ef45f78bf9043e04040458ef507a6100c348cbe10a4f4fcc8a1443d97c62fe4080869117ce0ef45f7852701163bd420193f325a610f21decbf9043e012c5fa942b17e6382c5f6837307c615dc14081011c3a3bd401c8be127e607341de404b97f204047f2808b1dea2fcc2048be100962fba348cbf9020230047f2808b17e610243488bee98032f8c600836d06ca3f22600cbf500d22fe43408cbb17ee0a640808e5f0be209245f9869117de119c29390af28763d5c5f28beb034e2f740e88bdf095a30027e4cfc905e5012e025942b2849149e233810100d20274887829f17d603a47ab828d035a069c5ee8bf7210a3f843688e970a4e0734103821b17f13f867f08bf50812021c01092b884eb1a042bb857517de09d45fd5443860a058a6f4c00b001a37a211bc44f046d0bb65ee82ed17d5510613f824b05654cbe090932e9d373a6c03e543f97e245645f7543d861a4892a1dc069020603a2a1cc09505121cfaa1bc0c101921114221844708922fbc5f88bf717f6027c8ac8cbb0e2e2f9aa1ace9b04193d06140828717ce3d045f254338702382283fcec720fd50c65f4942f85c22f7281bcbdd1033451c5ef481387aa2fb402983d3010d16b61dd81e38aee2fe2013c1d717c2078c013443d97ca2f845f38271049616b20f1c1e303be2f940f480d702062f9c138824b087a100c5fc856b27e616b61128910887b00d4719438783564702025c373284e111434085ad0d22156c5f380f7087a15dc5f182a300960ee41c3846317e2504481b8812870f04040348f5701d22f740d683868097156c02583730e7a1cd4409881917e150b61138225170a1a445f348198e8a1aac3a1879d284e508c5c285ad0d22118c5f388190b5d508e07a807c903315cc5fd857717c60a8c03687450d563b2c340844500ce03dc7fc9423170a0404074819903561cfc1418bea887b10f41dd469197d250ac5fa8e1b17da3d445f0804b0b5a01a43408cbb17ee0dcca13844500ce0db48e081a703522f7c5ee8093022612cc1dc873d0e6a1a4440981cf17e220645f245ada8562fd470d8bed06e6509c5fd800f0ae641e45f387431ea21e749f985ad0c923c345f4542b82020ed423584bb2856104c045542b80a6387aa14c0f708e5509e1f083dd07aa2e14a12cbf51c362fb2a11c09317be025c5f8809517ca2c642bb8be3244a393c27d92b0a8430b845f4541f8ae62fb49f983d920f210f621e85aea83b188430c8b190ae215cc9888beea8370b6c5f4540d9c4e2fba99ac4030119464604a9190a3ab087c5fc501381ee0a3c10e83e123ed3fce0d68bf69fa714045f84f558aea1f2ca064e65834a06745fb87df8a022f7a3e7cbf30ae2)) (q (ReplayFast.packedGroup 6 0x16bc39f83cb17e638cc2028bf90aea44b474b84070da22e1484b8ff08d9f1b3c89646ef804a00ac03a8f3a8dbb01cc5ee80311632068c0cd8bf717be13fc092858704291a4e3da8bfb0b1208522d7ced91eea44b211acb8503a33fe45fc40cd8dba1c7c38286d91db2074411a8207055a3d9a039c0cd00e62fec1518be30b5e0a7c5f2801d01aa0a645f3852f9e86087429745af819a01cc5fd811f17be0a945f5829f17ca0c14747810d063338d43774073819a16bc5f38293052a2f945f187f10dde01cc2b88eb51dce1adc5c240738fe21bbc06685af17ce0a545f18065023e2f7c14b8beb05262f9418281d102420c647478093018a1a4c35c8edf17de15e48a08ee7170a01cc4414edf819a039c01983d08fe3047c5ef80cd0b5e2f9c14b8beb05262f941828e8f021a38d22d7c5af28422f8a2d7d1d51c7616bc5fb84551dbd1a467aa8bf88b5f38ec0628033003a00c4781844908a6113c3498bf317de2fc42b88f8d0fe250cc1e98bed170a2fe47fc86910d521c543ce82b31e5e16ba781ce3b1dbf387c747811f17be024c06280cd01ce00cc76f8bef0af237ca76fc3d11c6615c41e98f389d1f033407380d5023e2f7c0628025005602fc064819f033a2fdc5f58c4d004e42bc1508bfb170a2f9c5f1821d1c8a2fbc8fb901307a64c745f94e4580ea09d45fc495197e215c48ac45ad8b5a2fe2066c0cd17d60b745f445ad80ea087c1108be728762e12066c11f17be067409080cd0db60c9c08680310b16510c5f240cd8b5a1d3c08f8bdf033a50845f180650126048c09080c5163203344a8844508862fbc5f88fdd22b125462d6811f17be067404980c528422f8c032874f019a00ac01280750882217e84a80e88e9f0094015807501d60f2c074845d17e516b608f8bdf033a0c9c090810d004a00ac018807517f616b407583cb01d22fcc22c845717de2fc442f874f0fae162c5f2485f8db605840bb8e36902715d45fc469388a6113ca1f45ad97f6047c5ef819d064e50845f1806501260484062810d0062162c5f281d1060a1a4c11c85b717e2204c2d680cc902700cc381c44108491a4e08687030b5b1b6c0b1458b848e452412045878b06162c3114309a40a0a3e1818246851b00c410a40c5818a0a345fd829103c1053e0a78e310fe50a36062827d00620a341238be505120782146c02b04fa00940628033003a00c458c82d1090e0854143c5810b0d031e8a48e4f0631031613e8025005600c403a8be305020a1c5f38be5018a3cdc12040c597c60a1c5f2827d0062091c1478bfb08c62fc42338bef06ee11a45fb802510be2fcc1438be505022f9c1468beb0196031c062810d00660074015830305a20c341848bdf240a1b647658e4517c20734349803f170a204c2d6485f851e2fec03a845d1e8120660d1819f206d1fbe0a98bdc8f6b1124229844f17e62fbc5f8809f0f691f4e1fc8bf88f5b1124148873e8eef2fac0d08bdd033a2062390c07502a501ae10e806a866750ec20a421b859e048c973414d85323b7a03ac075170a05341e9872117de03940698e8e80eb053403a8bf30e422fbc07283f707da42dc5fa414d80ea2fcc0a6872117de110c3bb414d80ea2fcc1e58333029a2f8c0cc821b034e06ac5c28bdf17d6024c1468f390d6f08845fc43cb81ea387a199ce1f0ae21c845f7807517e605345f18065033203943d683330796417c1bc8bf1012e426435b47ad829a1eb45f143338ae205345f187d317ea0ccc5fc82210fde000c8a147d38e422fbc0a68be3033210045fc8bed0442010435d80971f2d1c8639089508ef30f547ce472180ea2fcc222814d17c6086c0d381ad03562e145ef8bf717d603d425987d280eb387c5fc814d17c608840d481a703562f745ef8beb00ea1c8478186d11c5e001c74b86a710be15c49d140758ef203cc5f380750be22fea3bccfe1029a2f8c11081990ef22fbc2bb83e7224e1eb614681ab17d51de60a68be304423f840cc91bb17e2025c842877900ea2fec0d58beb051a37cc2b890a48ef346ec5f88097029a2f8c11081ad17ee3f840cc80e50ef22fec3f78bf50f5a3b1485bd00317d91eb60a68be300ca066435087ad21751fbe0a68be3044206b45fb83fb0fdd42168dd8bf1012e05345f18221035a2fdc7f083d3080a2fd419987ef81021a8435286c9216e2fac0da81b117ba2f7c25690850fdd46ee0a68be304423f840cc8e2707a610141ff8bed00823d545fd91430f5b0a043d65143866605345f1806503323abc0498bdf035e14aa7aac221051e3d527f9d0c5048d3f8607281ad17ee11442268bef17e23f261c084249f2f45645f84f278cde17f2764c589080a4e6a71dc0f31c3f009c5c24907850a0ada42fc07900fe03d41f983e717e62fb47078bee8e4306a40d38bdd1d522f7a0a6d421004e05320f0d41b17d505360f08bfb17ba2e1403a814c83c32f7407181e126fa2fbc0138b8517d2069c0d681ab17be42145fb8beb0e421faa0f0c0d3003e38745c28ff303ae2f8401f81df17ca02540f08e1f0332069c0d58bdf06322fac182828910be17c45fc8bf307f203d422386ba90bf2f945f08be704e2092c48347218d961b4c76487450e42072c0eb81df17c22f9411a8249049642f45f34721842a4df42b88bef17f211441f38720829b06ac5f581ad17ee069c5ef8e1f01c6) (ReplayFast.packedGroup 6 0xbb20b1c2810d4a3b64392415f88d6087471d87ce829b2f740d0852a8253102c23c40cd804a1c82062c07500da200c5f286a90e2a1a843a480610d0203a479982a305422f9c5fd8beb1c7608a42279009120e0cac844407382160532012c5af17de03345ef802508a2112c7e98bf6804b074c5f1812917ee16bc5f780251c76058c5f3829905262fec5f28579225a45fc0f040258b5e2fbc0398bdd03a62f8c0948bf7019a2f7c012802b018a06845f58027065e2e145fd815f010a2fcc8098be721560d9489c415f81aa039c748834302d64872062c5af17de074c5f1812917ee08b41078bfb02be11a40f180c503a62f8c01585ad1be5083e11681d317c604a45fb80cd17be16bc5f7807317ba018c06280250af20c6439f8df31d963b648ea820f17ce00540e68f5907762f845f983e11ea22e12116c12917ee03345ef828f045a2f9c06a81d317c601cc5ee8063018a007439f8ed9051a2fec14f852f17c90a362d78bef018a15e48ea820c845b074c5f185af17de01cc5ee8063018a0a641498bfb17ca15e404a8e932259074e0e9829b17ca0254062829517ce38ec0398bdd00c60a845f581a10d821d4c1518bfb02522fdc0f0c0cd17be16bc5f785010fae2fc20e9c1d3045a16bc5f7807317ba04340138b8507c20a342b883bf0e8238bc87581e083a708b40948bf7019a2f7c2d78bef00e62f740628031078205140138b850a022fc40e986988783387c0398bdd02522fdc0b180c5021a0c6475b81a103c10cbe234879a863304a45fb80cd17be0a3e04b8fd2845b04a45fb8025005602145f94163804a00ac03a80eb079603a422d8bf2825304a45f18163054201cc5ee81a30b5e2fbc25980cd17be0314086822d1dae0254a1e8be4845b00c4116416382522f8c01881631c762f9c14a822d8d72074e2b8821482c72fac2d78bef021a01cc5ee87eb0d9a04a45f181a30966018c0628ed728722f9414d815e825304a45f385af17de058c5fd857903a601cc5ee81a30966031408686b91bd23b5a0e9c5af17de01cc5ee810d05262f9436787ea82c704a45f3807317ba068c2d78bef0966031408682990e9e3b5c0afc0cd17be00c404a815f17c904a670f8e3b00e62f740d185af17de12cc062821d03c604a20afc173048d04a680590d70781033609480cd065e01cc0ae8fb70b5e2fbc0af844b17e244d42c9415f81260cbc5f1807317ba066c0948be71c7603342b880c523aa37ca094c12917f60094015807505321d3c79d812917f601cc5ee819b012616bc5f78063018a1104231846908ba1b045f88bf717e61d141bb84b3284e0ee2066cbe7019a16bc5f78025005601d442f8be702be2fac71d812917f601cc5ee819b012616bc5f780c5021a00940158ed709662fdc89b8c4c82bf033471d803102c638d40af828f17c9058e2d78bef004a00ac03a885e819b04a45fd832f17c601cc5ee819b018a0434152829f17d62f9418280cd02c504a60948be71c76074a094c1290b5e2fbc1978be300e62f740cd810d05260a5c5f28beb060a0c643e841d38b5e2fbc229807317ba066c062809300c61b043a28ee31d2e0cbc5f18579021a3af46f9820f23aa00540e68be707762f841e980771c262e12094c5af17de114c1978be30af201cc0ae8bdd0336024c03180c5021a00940158075162e2c6c167812908f61ae477186c11d7a3b5c6f98e970e8a12cc25a91d5041e2fdc5f38015039a074c7a683bb0df22fcc03b83df04591ae62d78bef00e62f740868025005601d407583cb01d22fcc22d845717ee1f345f8432f80621fc41978e3b237e2f9a197c32f0d720a6c1508be51c6a2faa35cc7f105190cbe2d78bef004a00ac03a8453088a2fec5f982a326d9057e0398bdd0126066c08680c500c63b8c38f86b90dae0cbc441815e9c6b01cc5ee80930336043406280631dc61c7c35c86d71f4e3d9c441c17706ae070a42fc441088a217a3f8c0730b5e05743f8858100660074012802b1632121c8ab47f19f6e4fec2c6861d0251161e09281270b0d1b7606b8e328da301047b78fd28d4f0c345f245af80e62f7403180c5021a00cc2d7844108ca117c22c8bf717e22fcc0d1809707961b0476b875f095a2fd435383cd07a61004a088bec8d4f16bc2328bf700e62f7422081a308b22fcc1e5810d018a117c5f880971dae018c360875f1dc61dec2338bfb01ae00742b883c701122e145fc83f908e614942ef45af806638cc03983d30dba38bc3538027170a1b445f185af17ce1fc484b840103a307445f647f19c764e245fc4693880a0ffc84b8bf91d8a2fb22d7c03100ea16bc14a86928da3009c5c286dd1c5e1a9c3688e9707a6031439287f117ce03042d747f187a6031435b870500f91c9610e806b0e0b001c10346dd80e62f743f88beb0e0a03240d1819b0b5e2fdc5ef8be7004e04940938b850dba2f8c10e80c5006601d458c83d10ae23f741068bfb0dee1c948c285de8dbb0a8436e47058fe22fac1e9807317ba03140868033004a00ac0a3802707a22e142b89097080a2fcc5fc90af079650dc38247f187a601cc5ee80c5021a00cc01281a1028e0f442b88027170a425c2028bf317f250dc1e585af0e0b1c145f187b58b1217ea382c2210ddf1f2c6f945af80e62f7403180c5021a00cc3778299052a0a5c1498bfb17c62fac5f281a1012a))) (q (q (ReplayFast.packedGroup 6 0x2545f2800501d6009c5c280290d521c545fc8229056609248f64029804e08d2008c0cd17ba068400280eb004e2e1403087870d4200a4146801103a22f9a014d095000900460668bdd0342009c5c2800501d60344067802516320a345f38be905ae0b8c0088be1007e088c3e986ba8023075c83f400f819a2f745f581a1000a03ac0138b85001e1adc2ca400f819a2f745f581a1000a03ac06b8027170a425c84a810717ce08740088bed20062fbc1f0800f000600347e1806a8023010406d83ed0d761a840068ea7040d00160088bef00520014232881917ed0016014801117de01bc0028be30776009c5c28075019a2f740d08beb210e2f947a387d8805303145f9802900222fbc1dd800517c60a040138b85043a38ec0948bed00820fb435d87cb012e2542094c14d17ca0274014801117de01bc1dd800517c60a040138b85043a38ec030807506f204a439f809717e2117c074829f17f605142b887cb029f0f4c7134145800a2f8c4098826825300445f781291c6604a40088bef08be2fc404b83cd0ae205120a6c029077600145f18027170a087471d8fb48253009c5c283bb000a2f8c1e9816281b701041f69422818b00a40088bef00de0eec0028be30502009c5c2821d1c76018403a8459018a2fe434080e9053e2f9404a80db0e7e464435285711ff2383c5f640db818a00445f7806f08b201d434080e9054a1dda062c0db00222fbc0a680c517e22fec0088bef08b201d403780db029e04a48438be50b6e00145f1802907760a040138b85043a0abc75a414f818a2fc404b814500222fbc06d814d8ae24e6a0a2c029077600145f18281004e2e1410e8e3b1be504a65f5845900ea06945fb8f951cf614d206dcbfb00222fbc22c8029077600145f18281004e2e1410e8e3b00ea0f4c0b1869117f21c4c3d5857504ea241c2ef832b17d5031600283bb17f603145f5802917c6009c5c28e3b01b60f4c732869081b70044a0640c580222fbc22c8029004e2e141dd800517c60874722402980222fbc03783bb000a2f8c1408027170a087471d807508820334014814d212e2fac8438be5018a2fcc06d812917f6383c5f6804100f21a845fc8ea70aea3ad2062c0c517ee0eec0028be3050238ec0138b85043a0334014814d17d600445f7806f0892110c5fd8bf1013e3132094c07500222fbc03780db17f6113c5f88441077600145f182811c76009c5c2821d019a00a40a68beb210e2f942b88eb51c4e3a9c350869281b703145fb83bb000a2f8c1408e3b004e2e1410e80cd005205345f5801117de01bc3408c4c818b0eec0028be3050238ec0138b85043a0334014814d17d600445f7806f00ea111c22a844d17e62fec5f882a51d8100a60088bef00de01d47068bfb00522fdc223844d17e62fc42028ec10bca417a014ce0d17f603240088bef077638ec8f38bed00522fcc2028717214900a60138b85019200445f783bb000a2f8c22183ed17e2057c8ac4011804a01d401480c9002101b60128075028a1fba014c00517c6078c0138b85077608741408e3b051e2fe2008c153077600145f18281004e2e1410e8e3b17d200a42b88bf9051e1a542288bf117ee00445f9850109ea0da40cb8f1e80530eec0028be30502009c5c2821d1c7600a45fd857908a6209c6f9402980222fcc1dd800517c60a040138b85043a38ec03a8bf908ba15dc1f388270d2a1f6c5f88bf700522f9475a8ea70d4202047fc909702522fb2014d3a500524be2008c3bb000a2f8c1408027170a087471d83e1088a078c347400f80c21cfc35d8ed90e09001600282a307761d5c00283bb004e2e14007816b04fa0a8c5fd829b17ca0a845f5806d1c7601d400880c50e1e0adc1ab8710818b025471d8027170a018437e87310e921e1c2ee81a5033a0cb45fb8bdf0472140400a842317e1004613e82a317f60a6c5f282a117d601b40138b851c76114c227845517de2fc45fb83ff17f22fb47fc86a10d521c5415b8357240605dc00887de80db009c5c28e3b07a6025403085b717e2471c5f6804100fa1a845f482e117ba06843c3845325062fba007c00505362f941518bfb077638ec0138b8517f208a40078be10dfe51042db871317e21a948e38ff917d9003e1dd800517f2009c5c2822904fa039c0368e3b004a075c0078c3717da3fe43548715056609247428424801f075c1dd8027170a08a4002829b17ca0a8c5fd827d01ce036c036802517e216dc0628ff917da017c01b837917de0f9c4a6400580da01d40028bf31d822fc40a7800f17dd05ae1148bf8829f00145f9806d00ea11640a7400f800a2fcc0368075001e2fdc22d814f8d0203a2007c00517e601b45fc83bb004e2e1403a868101d211745fd8573050a206434a400580da0eec1548027170a01d45fc868104520fe407483c103a62fbc0078bfb08d2118c5fb8bf102d650c4259814f0fe600143a286ab065d0f065fc83bb08d60aa41e087b517dd0f062b88027170a0eec1148e3b00ea003c5fd846317e23cac3a18715038e0d5c39c82b917ca092472743bb851a2f9a18cc04106310cbe1f0942286330fb47b7420b841600fc74d42ed9cf20852147c3e70d1d0a3603a91d917d108b60298e1c841f118c14c943a83c311141ea8f6883a72f9c71d846708be2fec5f8821503ae077c5f08be5044a424a0b5c1a3034a) (ReplayFast.packedGroup 6 0x291494987b1244214742cb903106a605048ff428d8ba64ee2037c72508fe0a344fd84e70ca6446c30d8a4500de14ba146ca2f0e4a27a450585130b5e49043c4872f051a28dc2e893b906be1bfc4cd428d88da144c313838f0b96422c1469213083a411a3a9c72503851d3e3108619258613fc7214749842a432c2a885688e870b1439cc5d1279116be2d78a248e4b28bc3928523144a14948888a448e4b1c9451247298bc2478a392c5af0df228bc39290630e42290a392c5af0df228bc39082ff14851c86775919a8e2f14c47e3470f945e2e4494992128e0b18d4951428f8a462914318828e8cf7106c7bb84188b5f28bc264887c851f2894522887d0cf627ec1478a4322d618ac2d78a190a3a14bc958816503851bfe15689288a5f27a451789d50fce14ba147ca2f099237b414787c68def0c8c9d9467b944a19ec43e86f722c2290a37ec1ad0e451bde51784c90ded19ee517887d099219ec2738a430def28bc522920d0df21bda33dca2f10fa1324522920d143214442d7867b03de43ea2d7ca2f10fa27a42d79175065204ac09689d511a60b2c4d9428f8f0a0a3c50544b78a2212da33dd387040e175c235867a8def40ec8da87c70bae1e1437b46f9945e144c50546f7a02a14ec2e18e628deb47843948efa8dbf145c4cb41cb8c52072a34ec12d0d391b46312923a8d9f18b48b446cd88ba003a363c6270b36151c2e58e2b27291b162e181ef0d730c9425845db8ef6176a35bc4c714491ad60f79014819b03346df46b3a50a0802068c32101a11a9e31082cb059a05d49744259814a146c6fb82588d33189c3148a888d2b4f2c2fe46939112495c5438899099a2b42211c42317fa2ffa348c2f705f20a84176443988721a22347ce792591181e3128eee8bbf0cec21c92c28bbb0c6c91945af897a43422d6c047072a1ad405445959d0640ea2bcc0270b1d1576263919a8a8312f403c452f944a27a44ea852b865219fa27ac68308d24d0a25ac61f059e0b3488391708927060c2ab8e55225d119e31d876d0f2e431a21cc36f19761a1a1ddc175036614121ccc3990776255a211c0a117fa314c1288c6a879f02841268d2c87970e0c71943c193ee0ef64f7839313e10eee8648399071a25221ccc9412191079e2e881e686d3089c2ad807f22da0e62196c1110d890cae0ae85230a190b8e06780d903890ace3db86070ab90abe7a99343062101d6190807485370e0c1e6428f88da1502146c51308da10e49204275837239ea132c4bb0925098e2e28850847308e46958cf304322f6a11ccba5175e089c65e4235938641c419a811f219e0bf2103c5d3058217f20f1c3932371077e3038dfc839714640e541d3a28e393c9e041d18ba617f20e5c12d2079060e0198021026d05ae09688cc829b46f49ec814c82c7490c44e415f813e1184854414da37a2bb48de84d515ad051e0d38cfc828b0514455889f097a229a0a2c145252222620a2c4d3243d04a6448889309a6225206dc6190c420bda068c2c106dd033662a83ed179903168a382f68187069c0e040b58baa15b2040c6c7025d01be18f806e80f311f41c98517091901be81f806f15a501d62e993b280df306c96e406d92ee2bf2035c1b90a6901a607f80b480530c7c3178fd6804f187c30b82f4804b451c8894011888e06943c3400f854a42b2006c069081e47ea005c04f1f81002622380f10852058436f86db0ea61acc20f80090151001e79180212529001602c8cc4800700140838be700060a0c5f5828128362f8a001c00501a2000ca1b90948007000c5f1941b0015000e0018be1039a00447e1800317c2009c5c2803f0022033400280eb01ae01e484b909501b60cbc0078bec8007004400280d1004e2e140128003212a003435080db17da001c37b8ed91d2e1d140148095012e2f949e68bf08053009c5c28005019a2f7484a80db17da425c07580610e7e44cc0368bf723ce2fbc1f08f7f065d001e0088005004e2e1484a800d0d42036c5f6805f040e009c5c280db17da001406880cf004a072c0038037065e0de45f7400d8016009c5c280cd17ba004400280eb00c2009458c8ea7001a1e1c0cd82071e862f7c0e58be521663944131818304ca19d2006c00d040d000e008800501d60a345f3802906ae3c74008800501d6009c5c280790102000c0354029851a2f9c008800b019a2f7400280d5004e2e1403a802900d6066c0d18bdf17ee425404086a11d4e01bc5f7901317f61a0c1aa8f430d4d01be00280cd17ba42540d18bf703362f7c00880d701a2033c0138b85004a01bc06186d117d9030e02f8379006e072c10485711eed01be00280cd17ba42540d18bf7004e2e141f683f700de2fb2040c005019a2f7484a81a317ee03ac0138b8526f602045f6942707ee2fbc037d1e717e901ae1468be7002203345ee800501d6035c0138b8500c21e1c39f8eaf23321a8476c8007010208241e983b70ae20f3c5f74029819a2f7400280eb004e2e1406186f48023001406b80d5019e16b2007d00317dd002e5f58005001e2f8c008802917da4254012809517ca077c04b8bf1000a034461b8be101262f7c0058003019a2f740d080eb01ae009c5c2828d17ce01ac84b806f0d421b248018bef0fd614045fb406f804e2e14111800501d61f4c03e406b828e3a749354029800a0ef4008809717e2)) (q (ReplayFast.packedGroup 6 0x26a453b878f14f22a4c4a28a9107262fb253bc4eb1ec51e3e4d5878e93532a3423e8a9b0b8a26a24d7c9af13e11e3e25e847d17c21e3c4f749af87821a644fb89f50a3e0ecc5f8851117c21edc3b289f30a8227ba4d4d30917c2491447443c187822a2453b85cb21422a1c5458be11bf62a12302d1d7255602ea1e0c699135227dc28c8eb3078226ac5f087b711d21d943029015152926ae2e585c514fd26a685089ab135e428475983c1135126be28f85d3064a19d41d58eb309d20f045b549ab97c22a8c53e8a971542171c6fd8a8e935326a42e68be111d211f44f949a997c226bc4d389ab175626a228cc5190a22237a5fbcfeb0a112fd620e9120952b2a0454e8541152916be28b83930b5e180c30290f323711b3626c86cc97e7091c9ce829d0d0d2fc62e69400901f203c8c14befa3c207b4156880f901e1e525f6c59d21bd2fae8f78f6297d3169c2cc894a97cf006432287511f421a12366c6cd24b52f963198606817b02f48818055094d2b4e18f8d5915a52f8e18f90e6891f2a2c2478aa297c3197c037497783c6498403c488f911e25da2a1ce6f0a850e1e1b28386937308444dc4bdf82163cca5eed32f02a52f3e19086ce975f33b45eb82191a412ea628a8e4c974b38bc8a74b858a3a412a58dc31f23112c662ea93b8962f171c3034721898e1c82584c0bf00f516be2e585ae960b127c8774b0184462ea257ec05d260906be7fa811f035e447a187c623061e4b1a2efc31b06764b3c2ef4983a6d210e24a7c94f13062c142d48aa69307168c2ce8aa2929f253c4be859b1305204e4098bd5271e3702573c29d10a1204e8c7881317a112a629084a895c3185c30c84e71c95075e2a881d70ad12b4621487b2955b026c91e480f8e1a203a530c24b18151b761bc84030db9297e6e28ddd07be37920f0c433008e0f541b981e127aa0e5a1dfc453077d053618e83108157110c214846f1dee02aa0a2c14d028929265248c85089a322a524c4510896324a522c6231487121c24280368b0f0f142c38036947b13042698966946f11242394a3580ae07fa45bc513116d28be32e866114bd28962318424943702748f4470181261c0250cc33b14170c6c18849fb9e2e0bf24f4c0a30fb5240e48188bd0b3222ea481c59d0b4e240a4eac92d133f07b44cf49c980a60ec24e2ca29098228724d9c4690bf1266e61d8002932f2b9c26a8b0092f31a1c65d8688911f222c54e84c9111d22662ea889920ea441a4bbc88b114e2a5426e8aec92c7186c30f858e92a327244e285c9161114ee0c191fe88cf119c3bf853a929b166c2a393949283189c86f493d8d121e142918e76920f241c4fc85ab124d24e631985a10c9924a60508808920f16848e548d386b63bcc77448999132159a281c503143904fe0198021027d227644e85a70b56298244ec9391279226681981f70add224e43f88d5025a286a448cdef216122265cb8e5902e9220e30f82cf260521f626c8aac8d230c04348485f82ba4102428c61b0c2a18847f9482d8c3e186c31090c5149120a630f861b0b1e0b9c34346df8776142a366c5cb0dbd12fe08486cc896f12fc25b4235859e08d240cc6391469204e1ef93fe901f172481447cb88924c9a018c0310f9508de11b8e7a901314540be4803843a42e23bdc44b22ed1846202877a8537184414d4779888a1de2107c09f041d1fc607691d08fdf0b047af47eb80764e7a3efc157101d1f762558808804700bc01147b18c921ec23d5c5d30f551f6e28e90308faf10449ba47d3812230223e8c0ff20011f3e167933085770c8415d47cd8ba64d4a3e5c01d1c5910ee28b843a846f4554992406580ca08da3dac0f31ffd008e00d80228f6318c466d47ab86424d1a3cdc5c524e11e5e16692ac8f0716944bc477b88b23a7a3bbc0fb20011dae1ff826e8eaf03ec8ce475380b639aa3a3c24d25e11c9602c837b075d1c3e1ec94188dff18648ed46bf834a19e435f46f98bc60f1c71e40cd819a31541f283dd07ae2f12066c0cd0df20fc41f48bca8df3368c1fb8bc2819b03346d2429b8c2e187c14d46c5826a04cc57846b786f23ab22d7c5130726134c827428f92c6169c570406f80de290c14785af0ba24a2a2d7c5af051e01bc5218829105a4dc48d945af945e2914918806f148628bc35b8a250df201bc5218721145d0a3e0378a43145e289426385af148a149414745af8df201bc5218a250c6a28bc263872513d21e0c2919129064e4972147c06f148619dc1478a2f0e4a27a488687dd0f8e0ca43c289d522e639dc0518a19208e234a297c1ef0f5110c623d861d25ee12321fec74707f901be2d7862b145e282c289806f1432289423e84310ea61b1451b83930a5e23a2362c431141628bc3628a2508d601bc50c86290a2616bc39289e920ba0aa48d485230a4a1c3c5224431945e1c944f48a0b0d8a28940378a190a2616bc2e184310ed51b160378a19145e282c28985af0d8a234c2a187810ec621f4512812d20d91b1637f86c50ead1dae3b591668eaf01bc50c8629145e282c28985af21151bfe315852fa426147c5e7406f944a1c944f48a2f00de234c50585130b5e190432989fb08da49043bf87891bde1cbc494852f23560d6c77d82a9064e266c2e986ff148a18e47728a348dff16bc73d8e61147a175c1db85a308cd14be51785230a4a) (ReplayFast.packedGroup 6 0xd440744289a2561052032c4d90c8e1924276806508ea178c1e38e2d0f9e1632032d117113a19240a2864f0f921cbc3de876d09da0c046c880651b16111c5ac84d90ae21a0425c828f059620b417582e71a6a31fc6b680950512068449d9417083249ec6be86f3154630841b88ecc927717ec99c82a906be24fa147cb590c8e0a3ca0b841324f63b1c1d8428f8c8e2d643e7862308f61a042c685fb076a2a1c14747cf8b06160420c927b1c8217ea25cc64909da0c040a28b59222e191c25c858f0f9e17949b982cb201e0bcc377c1a91cb512e6323861d0c3e154c17c9147084a1432216c6710bed10861a38d14851f445c44e864705ee4ce40a184b910c1019688b889d0c92051432787c70f0a13b41808d9109b211dc23583d30c8e1a0457980650dde084c91280e91a6a0a3ca0b8d7d08420bac1738c7f1ada12cc430893b0652294c9af8a4e884319240a284ed06022d643118df5090a4a54284851f03850a3e5ad85711b2a1634145928307fe36146ba85b706ea0a3c2108517085a4052377c47707a6191c2b886810b1e381468485e50be2101c94180e91a9a2ef49008d85033203cc140844d0ddd01962b8861f0aa64a546c2844d00ca48942c185811a6a35f46ca828b0b6e3dec8f540658c8e15c417a82f91a12451c0da8f6119563bfc81c8d95033e35340328d3495e7191c5798213018a34561a480e895e70b2c17a82f9068e3efa560c28714e319a42fe4a6b890a121c212881d0a1125be784896e913b18c444e40c58596031249dc93b0b4e29aa49fc93f0b4e29c24b7c9190b4e279244ec63510c32bcc2d3896e89c3132c270886089df29e42fa44d989de34542eb85e10bc638ac72a8621059e0b3426c85230a6a46d428e81b3097638ec250929d0a15136672a82cb1a2a178471585d7113a2b0425d8df10652136272acd150bc238ac2eb8e570a46222c8da4ac1958213ba68ac4ef1a2a18844b193fb05ce389c73d87db08ca3954730c5350366142a68ac4ef0c8e192472b84f10c5e1a040e18e611a2a1632730c5210c3a1b142514e5789de18bc324868109e2070c2908f1908fe418471d88fc9cab1a043378a4b0bea4c3c5ef4e5183520bda726c64706020bdc0db8bdc9c970b2c41580c5818a031a722c5910b1e11949bc4a3584e628d413b44ef8c923acc27783ab0c920c046ba83990b4e16ac4fb4e3ba75a128a4a1c6491c7648dc2d389429c8726c43d44e3b8b56169426b89609c6b1d4c25344d9939a16944e944cf89b221cc2678a1089b3130426c88749c5b178c1e385909c5727fc2d28a3a8d6711fc3594e1f88b20f2a70ac1b901d1384e888846923c51c1629287049c1f198492a4e0d8a42188455183a5206937de099875284b3173c12c4df38c8e0a5c14c85789bdb04d45d54deba28e0bf26f4c62f08fe1e5c9d383a5073a00c401b46b38c5e1aca6eec65d1cfd2c2e32e865f1615296632f8a589b4b149426391b49183230428d89a68d3b136434e4c9f88fe48e2552c5d7149719bc2fb455f8b8a157a4d5c22f0fdd24be4ff83c1935645ac1e0453b8a764be21e0c9ab0c7a0f04497834d06964a4c73d89a105960d2c31e862f08fe49f472a815305fa4e1417b49a1859606dc0d980c705f924be1e089ab0c7a327c317871713ee268449789da934318f42f08e7b105243e416d8da4925f24bc48d89a10b3a27e24d0c98d03da0ab440786f5154924be49789a10dea292a6e2c5cd23e136961e58590993f0f044d5828d193e27da6acc5c521e9327e46389db13ea189c5f089ef25b6172c64f41b18362165a695d0e5046d29ee19d831b0c8a444453d91e2935726ac4fe4a7ba77641c24d5c9f71356189453d8be12222148c55088c713ea14543ea8785111e39da550d1e30bce06ec3408aa08d2b021434a4d21851a059268ac465079529ee53d886e953f168454f4a7ba80629ea5f8c231245929ee0e183c1051a29ec5f889f694f749b45f087a90f7e27f46f689f291bf1e2c3d0922c91bb237428d851514f5237646f851311b933f606a8e1499db4e7413b4cdb86ca25e2667c38b09512b0656087da998b451c8b24cbd9532131c5484cbb86762e540de81bb1a2a2fec34341cb88fa072a64fcd29260e4fe250dc0fd0175006600c8a1a955b006455649838032260a522c0191489161e00c85869487006452145df8032177a3a9c0190ea525e600c89789133006444c48838032220a362c0190d891a9e00c86a6897f006425f4439803210e234ac0190d2912d600c84b482bf00640af4af180322bc2002c019000901ce00c8072801f006400746bd80321af2649c0192631322e00c93e2990b00648ab4c6b80324f8262ac0192065314e00c9396989f00646674435803210d2626c019277d310600c8c9e987700649e34c3780324e92604c019241d2ffe00c936897fb00649b64825803220925fdc01920552fe600c8cba97db0064620433780320cda5d5c01923f52a8e00c93209543006498d42d180320b4254dc01925a12a5e00c91cc91fb006447e4a95803247f2549c019220d2a3e00c910e951b006479e4a89803242aa543c019215d2a1600c8f3694fb006480340858032021253cc0191f4126be00c8f4c9353006472b478f8032313a074c01901d100de00c80368d3300646f545198ba608da1e0c9f10d320f044d789f70a32))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe942d580cd214e0e6423283631b310e9685087b68367178c2f28c9281b70474032806d0c9213c4340813d0d8a04d431787290c8e1a0423f80db20c2321429a8379036504f60a0851d193d04760368649023a13b409e8f5b1cfa106a0d8c2c50bf904f6877813d0835047603680650e52191c340811d0a6a178c1e3846108fe14742c6850b0d8a473a08ec06500da036e323868108fe147408e87db0b2e054c94181410d8a1bdc2c68e050bde12e425240c38d0226a49e280e880db01b406d806503a60c6c838833505961a049c385d305d608f461d84770376030a036c0db0362019439486470c920514036930f05d63744952889d13620e9498786810a3e3a7c61d845908ae163430e8504874b239c80a42eba61e0e92036c06501b606c439482eb13620a9c0dd806c854f1a040dc84750c8e293c4d48c3b04260a9c2c78555048901b6473806c85d71a040dc847705824e1c19085d3187606ec1758615059a20b451a41d385960cd44e181d320e101b6324814500d9036e03282070c8e036c0b3c9c320e205cc727857881b7036c26c816700ca06c43948649028a148c1038583092246d42eb85fb057e128c3408413078e2a222c1c649028a26c403640db80ca081c4d881b10e5219240a280db1c564c34251d0a10b5616942b0896081b701942c1928309b2059c20d83c70de6081c34081011c3a007c00e824501b60c8c28f81970376128c55640db8202207471181c10a12143419f866f01b60db42fe458389b2059c0328207136206c439484131c56250c2c190a12619160e2d585a514be25c429289688ac3144428b895482cf06c4032872909b2059c1d5848515ca0f1c748448581a64bea0b3c4d903623d6c1d580650c8e1a0424283c72506059c2bc8561067e0cf44d480e90bfa19bc0de8a6b0a0915e64e18171223d158603281b109b212141d583c702ce4a0c32481451eb6081c4d88f1300ca1ca432382fd0c421414287806c82cf019494186490362051410389b10e521a04a0b8e4f0bf617d483889a90cde14240b388e700d912167ad83ab0c8e1a0420c927b13923874578848506f6034c1628e051052054c17384a489b319240d884ec89730b9c49d44a58b624e0c1b782d71275128e4d4833d0426179415343a58d0230ec9c341b38bc616320d8c1b120a6192427841b1970a06c420590528363019410390530936125425d8681073a0e9455181b10a4618bc03286471bd2031447e8389036605cc25183410e45128e4d88e7b113a01b4943864f0b4e1f1c45b878512aa39dc45a406da54a4c340368dfb10c106c60d8905285d7030c0e081a904224f020d8c1b108162e120dcc33f067a293a061c2c1270e28d42f280c30b1506c682981b1170a18bc3238681073a0e9424a8aa30c4506c62a2861d00ca081c88b86810a3a27a48298de9094e12ec1c589b1113a4a940d888f1202906c64d8903b0f7e1e3480a81b1238a14549ee41b586a60d4452741b18cca158494340c58c5e11fc31140658362178403285e31d21020e9998a0e80cb136403281b10bca178c32380c505d606e40da82110b020b9c0d5862f0d0203a43118699074a020c20a41b583721a0426c80650c9206c42f185e505d6031419385e1113a175c1808e0523be18740da8fbf02a6045c25c84190946040c79341b98d02191c26c80650c9206c42f185e505d6031419385e1113a175c18083c5282e15fc252932b1f7e0be437f8aa3037212e625d864f1be21f24769893e894b0b2c9da42eb818a06c434084be818b06c42f180650c5e191c17582110b0211fc3ed851d0c460b3c0628cc3152a0d560108424818b192426c80650362191c18082eb018a160423f862f0c46165c3408b971fde37a20e8c681150a0742175c6490602191c17990190ddd06e61d28ac1083506c6324830109b201940d882eb0bf60d540dc91c086ab192403283010362191c73d835527f6163417b861d228e06dc29a851d08c2142a1aac649060215e410884d900ca39ec44e81b105d617ec1548681078a160c5de83a520c212ec4b742eb8c8e1a0423a847705d639ec25c8535042211fc28e81b723a60bdc2c682cf078a101471d8036836313640d880e701ae11d492c41b18c92136403291170602294c25282130362445c03289e906a9129632386810b1e16444b1861d0aaa0be48a381b502a6045c2528fd90bf63bfc54292a6894b488c1ff84a494a7192403283010c8e294c9fd82f7228e165a529c649060215e41098ab70bf6294c5ac4bbd8c5e1a646424b598d02191c26c80650c920c042bc83c50b062d643178bdd05ee0b2c5cb859696b318bc70682f715e706a45ee4ab78c920c042bc821309b2191c3408a4f156e4fec7284ac1809e129255bc64909b21a041808579042201941e2840507fe070c6f684a88af3191c2bc4ab3a3861e3a529c0d327e1293e23a847701d124ee56085fa9053141433586228f9f0aa42fb476d92ba131c4af406589b2191c324806508ea178c1e38e2d0b1a13b43e7406580ca1db441482e71cf63a42414c64909da05143b6806509b220a43e782130d020c045ac8e4d00d6178454485fa905319243b6821300ca1364323868108ee0bac07481b71e011db603286470c921a0425c806b0bc208dc414858f0cde0e248a38ab2897339ec29a81b7156d0bae03581b9051f) (ReplayFast.packedGroup 6 0x136c62786890d4e048c78b46a7a1820bf20e8c69f0ac2017c03280c30ba21adc2f3864525da07e4353868906a63a7c0e846a7818619142b080650c5a1a7c02f8fcf25da07e42e88e490dfe0b2c26d88510d6e179c3408bfb03a22a1407f93b127ee1a9a37fc5330185158606180650ba21adc2f384db0d02313c322862d0c9245c430f85512622162c32786990ac20d4c0da83330bf915862b091708d6f1a042fa8be70bed1a7e06184db0d02019462785d10c924d5430f85510b16193c97a86990ac20d4c0da80e9020e17f234cc4db0c8a1d0c1a0911101d21a460db82fc8c9f1a040618065189e241a2b0c3010dfd136e1a885e90ea110b61d0842c8983144c34f8818897f085414a8272894728f43b6442d8a9a0ea45de43c391d226ea1d2c62d1f990b9e00e83a9097e4d3431686810ace187430b8e34857704cc9d3426d93a20ca44f141b984820a4c91740c385ce01942e8862d0d0206e415d80c307464e349a6861d0c2e37dc9d340c3818606e403282e704da1ec4260864909da0c045ad83a50d020f0c44c8031806600c21e1cfad13964052136c1b905ce0194340826d138605940b4889884db06e419182bb00ca174431683c3270e0b0483a81f7273a09b413b43c381861ec41d284c10d310e961e183a50a22144c2d089528787193c2b085170b422aea15dc1b900ca0b9c2e8856f073e00c425141b981860b9c03285d10c9206e41d1938d269a4b4c30e86170576136c28e84a685ef292c15e8a4e85771a0425a862d05ee1a420dcc0c30c92019417385d10372035c23a84ed15ca0f0c2cf41b980ca0b9c0e187431c42030c0e182bb00ca0b9c3a18f7302761a0425a85d10d6e4e1c10382c10642226483a842d037209dc17e829f155a3eda35bc0c303860aec03282e709823a1417b861722e20e9c787907111ce1ada15dc0650ba215a430b82e70ade128c9b180c30982239c3a1823520020aec35b458b842a4b2495744a38ba21a042b7936315250bde34084b50ba2128c17b81b906c64172260c4c10b16131c32744c189a6130457585a112cd1bfe2a88215004d10b686090cf2592432c06a842d09bd1bbe03785c714011ade3d88699a54a1ad2327cadd0b42257a2c5cad50b422572061c06505ce17448858647074e153434084b50c5a19242c580c306024dcc1088a448187174437c87430376030a2c5c1c300ca153410982e70ba2442c37c8681096a1d0c0619001067e193c2e89387040e0b04190907505d6162c13b464f8ba2442c3a183a725de07e40eb8e212781084e32385e50426163a2d5c5c700dd167ea0785f4894b45c47cd85688923125431142e785ce1924032823326ba1244318864f094a1f1c3c2859f0b422a6454892b311c1167e45989452566251a26dc117026e016c25f44918922136c2d08cbc89b7251426389468923136c24844a58c6216ac2cf8491094a25ac45d85251751169697c80a28b074c3c73944df9ee609da26cc7d10bf512962d5859f092211b44ac44a38d02128c8b8805f1546129417e44a38ba2187c25144bf8d0215bc2b484b98752315220dc61f083512962e881d725924e1c0fc44a38aa20bf496490cb0bed106e44b856885f31a049c38207097e034217bc2f908360bda248c5ab0b3e25ca20dc1d725950b9e32480650466070c8cf92ef00be153432385d10d020b9c9a68aa301890b9e8cf92ef00be191c2e883ad20860de48a9907b05ce0b5c068889688270e4c82b43a58a22144c557435b8bae1d4206fce7701be0d6a153c45b0be906ce45484d3113504f62e58c66823b290c2864065854e019403686250d02106c09e834b0c8a4a4c3a8834d0a4611a44d08a4f03a205940d9811d0826168458189c1074a23fa209c97b122222e41d2c65f0b9234a20d9c6490c4a16642d39323074a240c4c0865f1a5104f615380650366124408e84130b4204f42528aee827b019424884130b4204740d9813d11fd104e0328491023a06cc15384a3082612963dc83271635128e03281b30922047445c813d8a2a047409e87210825124603281b30cba128c24842a780ca129408e84b90b42295c1538b0289730194498897b054f198415385c711f6104a252c0650b32169c49989810cc21714248441b883616642d3932309be219220dc41b09be047209ec13d023a1494209413da646149409e41fd806a00840fe44a38b32169c2e5895885d7117423b8aac836706cc17544938cc22962248c5990b4e4c8c09e88fb12b1047608e89708837218c2d088ac882725a42d08aee874b16642d385cd12250e662cb846102310bae4bf85a1160d0a9e56185a112ad074e24992d6836716642d38984827b19242cc8af4823b168457c40cd82c616842cc8adb10c501b63c18be90f062a7c4a4406580da0194066811d03a606cc3409387027a30ea0e9c2070367059409d411d80ca033403a81d2819b019403680cd023a04f60dd813a823b019403680cd01ca06ec0c18425023311fc28e80db8dbe046428540cd80ca033406d82eb13621ca4715806d1daa4a94324862509e2222c81d87c1023a49a41d583a51f1a4cfa08ec06501b6191c0368681027a1b1409a81b30b1a26e435b8c4081b711d423b82a70ba6030a066c0650e520474715806d1daa081c4d892a50c92189434084f1111640ec3e080db1c8e04ec0d985fb1352)) (q (ReplayFast.packedGroup 6 0x60c0328162847b0d048f192c9047906be72492ed030601141b18065057e08540d78163a54a239c0f78162847b009c9aa41af93d2187c9aa4183808a41c485192ed12c10116977804481df060c5c240b58c8e0b2c19a90711386393c0d793c0808b01149f480ef0baa0c84139827b016a478c8888e13053e08760d68a7c816b175405a41f38a6a37444d940ef8ba218b4057924d008a19242788782816b255471b8e9f0bf102be4e18a7b034e3c1c4aa8e370bf101160228323015e175413d85d50c5a3b42057c04502ca192427985d126c608cc12284db0c8a444410a81bd035a1af4045821c808b01142ea832104e609ec0f980af0c2e1ddc05a40458c92011411e84e926c603bc26d83410c8a444410a82b5a0323c5c179423d86360cd41b74045808a0b2c18d833520e2270c51a914705fa185c2b592ed12aa09020f9d36312aa091a077d363048a174407740458ba21924279835726c6091402291030add03be1ab8605008b04ec2ac8c0d117e000c61e8c45188e01140e7827f01de0ad438986eb03e502be838823d0baa08d418d917d066a0b2c31684bf05fa282c0578e2094b30d0421cc64508712476633891c94af4bbc3f79387040e295622e8f5294a7197c58b4a518e8640049694a4d80ca485a472c8e500dd292e081827a94872f843d44a3d97c2181a0c1c1830231030e06187a8946f094460e4a35a19e4c02302c0bb24361812511c4c92565272e32289ca9003193c20a83c082c7058c90b421d813208744004a0b98aa2912400cc0d1001058e5f2816293d319144fd925c883339f420c428f86a60a3a4e5c35302a20bf24e4c6f31ea209da4e3c8bd12b6029448a425384a64cb497248df91be460a058c5d3016127068628bf293772afc9088ab09373174c06a82bd053a137a4dbc1ed12d526b69328ae28947128c4ba896d097a2592085c10b08f1269e0728174934b2b7c1c98abe93432ba433d448f92de123a4cbc6271e61262e330865f14b9080e70082030d0d0cbe01f832e930b266c61c489b89da226a4b9c9b712e5260631a863315dd25fe301896a8afb151c2be497b8b96199a4b9cac90b9e271a4b8c5171589072e26181ca8847108c0aa8b868bf317ac2fc496f92de2b8c1c68391158d25be1c78391156125ae313927492d34bfc28348af932e22ba4b3cf6d03a92216628888517b116de6ec85b71a9125664b3895907f60fbc1fa8bc489bb4cfc8c9919709b904c608781312691259e4ac896707e20fa45ea496797920fdc6d6495992b2259c1f583ed17b1259e5e983f31bbd258e29083aa92c317442a8856c92bf257c5d3488f9c6e3a7a266c88f11161332346cd0902b231822bbc68d0d7603b460f457592c215d42bb8d8092c3340c2b98d0e92bf340c1f08d0692bb1fbc9ce938692b336c46d583f9178d255e15f83630482282a10ec957176e2e7410e8cca92af33ec5808cb88b6f16dc6f3495581aa038c0e04813807a00ec001464f8c9e204a26ed1932315133626684dd098a229a266c8ab099a2bb24a9c1ed101d253e28f86ce929311fc499837b0a15251e83e8af11909251631a84c72045250e213843318590ace32687bf0f821e341594279813a026413c493f8b92485a49dc5d321d9217e289860681633e8c54280b101d10c2e30d939d06161a1a0bdce7710be05ea49ac65f0c4a49e2499c47f266e165a498c65f0c0d132e2658874920f171c50249038b8e1b4247fc1350266315247ec0a323e923ee1118ebe91e321740f6886891cb197c90b48e1923207b44c548d984621764916426d84da28ca0b7c02b02dd0a5614a8df291770d244d045af89a616ba036c06d129d20b607b8a368c2b1854416474781da1d1a0efc60103bd15562aa89b8917304245d0430b86162b9a45bc18d093a04ea45ac0671f0122c632f90268567189c15948ad80c23aba454c0612101228e5ca8bec86d300fc1b4432b883a0caa006c05300191dd60cf87748e930f9c8f94663852a1d22131c65f04c5077e33181de879f0aa41e7432d82b60cb2105c219041500260cf8008913b0c54635439981f62eb200bc097002d05065d88c8a8233046421280e502820e6244dc1451b25225e763805d076122160aa8ca090cb4a9490b469d849648b2304c0650cc21804304865f11b2294434e888490c70e8c96941718ba617da08ec171023905be18e8033003a302454d823b02de03a22ccc599114506c623b81b085cf198432f8934857714849c683a305ce187415d8c5490c3176403741b395b606ca428d2fd263e284a35fc4550d7d0d0e1a18829949e17ea40ec8b10a3624723dcd30f17f91ec6385825689bf137c13947838232414a3b6c76d134e171c4d6476d8b92173c53f46b791ca146c541467d8466070a26cc26909b1193e8d0918717860fac5e5433394aa144c52641d18c6219f2061c609091901960e880c300ca0ccc32744b593c6144c4ee433387461a042e88c4f0d6e12d4969934d281e4c4c0da8332892318b42b284908e47198432f89a48e430c9436746ff8c6a18cc51146a7a81e3e6434244bfa19e12fa34fc635142115862a6915306f24aea199c681189e191431685d10d6e179c98884db0d121a9c37f81b71e96293c199873883a3030c03285d10d6e179c340869f0ac2074437f81b5150e17f237fc62d0c8a159434084b50c46) (ReplayFast.packedGroup 6 0x4d470e8087019e0032123c1330c5e15e20bdc5590c9205ec123821d051a07ea123c5210942120409a862f0602180c10892cd175505ee09981350c5e156424b824702f61e5c2f186c5006e3ac42d745e3805e25722d7c4970c924b7a0bdc17b0439091e31781350266125c2af85590c9215e4123455fa2fa16ba123c3010bc2178c2f284970a4218bc2ac895d006a157c12388fb01a64cac05885e11fc634dc66c8d4f1ade23844ea824b0652262247dc1350a4218bc70e8fe325be0f4c5df8d771a6e33646a7804104fe092c47d495d892e4b3409a862f0d8a32122bcc21d21aa15e2121c1650485167e2cf84148c0f0194318860692af44ec7e585f4929f05949a84511897a1494288906910311d263148a088db7015c85f8f292106439a140c0f305021d22184c7312391005e00b86db06112526364873b09661144a0491a6928f06ac0d692208d4f0e0c3534941928233746a88223178125064a08bb5044e33224a2c9591c3e1372129c2ad04a525061128229173510d62f88434926744e474f49298ba624a243ec87d032d24a63798a4b0115247606a8faa91ff3e548528684859f0b3c72c48ed8c8a0d0415a911091cf147c4b446038c32180a469cd0308a2342a448c0650f75222e81c8eff04ed220e5318a6914de29cc53684d114e9195e27386568623433c965831090fb069c8e043a58ba20e92432d1590fb5217e1d1885090571764519481d8c8e467c977856100be35fa3cdc46d0bd512e623f862f250a38a214dc29b1d0e159a057c4b9015d1e0e2918f188ec318a450a4713930e1674587413d8c4e04f2382d06d1cd2288a375c32114b11afe07181528d3f000c4cd82511885192e32e92888c13430c9714605a28e25a2301c61d0c424dca300c39114010ff61c783fd129917e623e89708bd719749a545df94fa09da268c4d10c6e0edc29287608b4f19142d345af8596251a17ad33b244a0bd22d5c0e301ca17aa2d3c34b1055161e117879a8af31d4c2afc035249d04a6324887d0251131e0fd821c86cf17344db433da0de22443c5417ba70e07ea0aec8c90c0d030e0ae80c3004e4a1c0328a2114562f844a2415d8186009c18540c3818605ec4648a0500de197c1b340c3867a0b2c0bd8065043a009c2e185c513622af453388ed01860c743188ee911a649443df832705521b8c8a4827b02ba24a219ec17b067a273c4648a050cc20d9e6fd8a02867b05ec10e85c5067a030e5678645156a2af42ae84c701850cf6032817b043a277478589ce82f723240bd85cb00ca157c1a5806f0cbe181c73d86fe82f7232403283670b961b4446b82b307160cf4300864d0a3a11fc8308b850f7e1f1c25d812b0dc61e140bd8a3286cf01941b3455f80ca01bc909855f1192172c0328941242e0e2c2b5c4bb20c1157e2e588e71282181c1c9869e86cf172c47386d106ce0ace31282b30c06180486c430b8b56281a0f2c1e5061514ee28e894889af147449944bf859e272a1cecae10ca50e36230853a86df026c2c3436985221afa08ec0d902390cfe53d89c2859b0b3444142b187e60da2006c39d001908761588065154208720dec1bb037a2fea10ec33f05621eac8888e1309b6087219fc2b1004e0cfc39489b1046a0dbc40e82e717ca249a1b7c9b10e522324909836f17ca266211ac7290c8a0c6c16585df046a28d42bc436f83da077a19fc2b1004e1ca494389b1130228f2191c4bb199d0ac619182b1004e28ec4968a0f0b4e0cfc51985af051a28721b3c39314390cfe1918a0f11ae146c0138a3b0b9624b42d3920d067b491c3034335983614d2191c06505620c8c77487c50642174c160806f1dca157a191c2b100ea009c50a8a2b0e0a2882158c02705620c8c4b98065125a283c4cf8a330a26077e0ef897f0c0d0c8e1588323047b17340328ee90f7e1974312823d05e70194179432380ca3ba43e0865d0c4a263c2e590e113290bce77487bf0f1a4edc03742b1804e28ec0328027140e18c432e82b10b9e217c51542b1937e144c4d886d0847b247449141af8646439a0c1c325129d037e872847f190902d628b84d7071a02d2013d2d30306191401383a701be4d549b1861d0c3e18b4018851f26ce282a0c1c027074e037c9aa93630c3e185c31680310a3e4d6c505402791161924013830100ca06ba0b1c2cb1bd60c4a055c0f10155037e01381c281871f2439787c70f0a2af453380df11d902d631280b50f7e192c30092ea816b1d8c06140458276197c7788b28804f4bbc0228863004d02be30e88ff274d009e057802714ae32ec9b1895c804f009c1b280b4804f02d41b68026816b02bc0bb804500ca1924276814506ae17443a192d326c6162c6b38d2319de3fa41588c30815f011443180af016a0d8c19a833d008a01942e88a51058241640b140b5815e011419e833f0ba217f43408a4e815f011443184cf11ce02bc2a68bb926d6170c05a8609149902be02280af1c26444432285d126aa1d0c9b184db0c3e162c17e81b71e9502be473804500ca18b42e8935514a24d8c013861f0f56060c4ab80ae804f17449aa93630b16009a0b1c13b184622fc62440459116058c02292ef26c60db411e416382c619241194163a5de058a0c1c1ef10c9058e032804502c6060c32481af89e2364a0c1c5d106ce4eca0b1c04505824b4c97681af047a))) (q (q (ReplayFast.packedGroup 6 0x11c21986b10eba1ecc8ca87cb0492093465b89691a1d011e67b8701174d00566088433008e04fc00d801d00a2013c65b8c3f1a1a156c025814719ee4e648ca81f10d62005407041478866011c0f081471a061cdc204839b091634220a3c6b11f2205dc0bc8147194d07862198047076a0dcc0f083970aea1ccc5fc873b1a161de42598f1318c1076e22484471a1e2fe4685413f8022387208dc4330b5903e63798c108097022c008c0110096187c30d80d701a62ce40808ba70236340407c8bdd18c21a340aa8e91187e127c87c84ec81f3046c68080cf01ae03545448cf701a629f46088101174e042468380f908523e2c68240f9930a1fc435186af0076012c30d862101d603540678b3921a646540548249049a03e465b817719ea329c0ed805f040208fc0bc82d1074204fc61f411b819e035c06a8a8919ee034c53e8c1102022e9c025861b0c4226140848d0701d62ce421982ab194e0c3c7de90d302f209241288c3f196e046c02d875304020dc42ac916e861f034c06a80d714fa30440808ba7019e2a2467b804b0c3e186c59c8bdd18c2055461f830f049209441268cb719ea253c71f430f8212341c21989850f661c0435842ab81a6035406b8a7d182204246838433019e2a2467b8101174e03e43d986ad0e62140415540f98096187c30d862101aa2ce4124824d01f10aae8e48d0481f30c3c67a404b8a5a03e406780d7002203545448cf702022e9c4c2804b1312434a07cc0f90021012e0808ba700963424346815b187e034c17d404b820203ec60881091a0e012c681801101ae03540678ba715120aac18c81091a0e11144c280eb2816033c06b80d5151233dc01d80eb0f6602a4124824d02ee33d40e1909f0bba3a4218cccf7196e0cbc78291948557004407d8c1101f3042468384291a0a10cc7c58d00809700444c281091a0e479c6808d0d0096304407c80fd174e480467b8ff90d520c643ce8d0522b2041e2b880ab80ca16ca025c99b0022479c68081091a0e10cc59c80d7055202ac2048ba72402012c18c84491a0a343c8ac84fd1fb902ae7ca83cb0b0a17ea008c1091a0e035c06980d51a16111c0808a7d020e2e9c6088cf70022012e4c281091a0e03ac7928802802300440258d0301a6035406b81091a0e342c53e8c110a72342421989868097034c06a80d71a1629f4608804b1a0a1d6406980d501ae29f4608810719ee262406980d501ae04246838a7d182204045d38447130a03aca0587b280970424683810719ee034c06a80d714fa30440808ba7088e0ddc214804b15a21ab4398841e809703544c440118212341c6858447130a012c68180fb182204040838ba719ee00ec2378d050852004405582ab227d11be0808ba70076041c67b86dd0212341c223898501d61d64237913f0eb62ecc35787b3049209344b447598212341c06b843320ee3402380c6a510051b76687899b0122019c0848d07088e26140758285105a1d643c387010346259a197cba717660cbc65b404b9a16012c36e8d0513360e0414289728dbb042468384470efa1d743ad86a50e961b744cdc10719ed1b764c281091a0e03ec60891c91a02200c36e8ba69007200c3f5477d930a042468380eb08de10a460880fd285233da025c04b0a5b03ec608404b8212341c6858447130a03ac06b80910096318403181a30f0e1b043ac877d08de10cc680852d095a400c684404b8212341c685844701d6035c06a80cf0202012c5d38cf700c2266c3809147194d266e01d898501d61a84401807c80232e9c01d806119ee02440848d07088e261407580d5085202ac237913f049209343ac8bb319ea1c04008909f194e0c3467f4989849209441268cb7203633d24c2c1091a0e035c1e989851a120fa41ee8d011f0e340a4c2c1091a0e035c4c28d0d07d6261e8018d00930b04246838d0307be34324c0cba71a0625fe1f38d0c92e728946874969a03a33d24b3cca7228e31824b0c64513f6488244dc301113507d60fa81f71415079611d8276836f489426d81e51c2644445f9820305fa06dc0ec8a7d0f55094e19482528edb1db4776495992ce25624aec1d513f923ee223844d1ba50d8e292906710310d0e1b18342915f116c70a4813898612f443b47618c4e1d8234fc52324b9108e211869f13091f9e04a8fae8f2f24ac9c8899c8a571f9c295461583d208722f1c2cb146a058a2d7c5d1063a41d4320858b02c515e6165814c885b191c316842d05963f3a2afc0650da11486032923489c30d2c34344a18c4e27da24cccf119c62e7c67487b51999125e0fb814089031934774863315510c8e91489da85eb07dc0fa80368567204c03d42a38dc645e2140c9c5115d09fe2e8926f0bea4494231907722e1091e228828082f7174492f817a83ff0c84915417b884a4be4231868a826b4a0c8b8854f252a1052099c2a3270a0b5c143408791c22792006c0650c8e003201fc05f00b24d4a006c28d0ab226c4006803f010e1564037865f0266144c9ee413385660c8c90b4087a532263a01fc55903f60874324830119b100360c58133026a18bc2ac864902f612642af8247060200343cb929d007e185417a403f9b2e01ba006c6490ab205ec24c8247060218bc09a81330abe127c29085e50f2e3f8c7f981ff001a336469b8d4f1b262efc125827f044600fc2708ebe801b) (ReplayFast.packedGroup 6 0x34240398d070012004483083a30172100c09a8019078e04fc29c8d0b035a071c6e48e910c86260a09fc065115500666868d09001219ec4d0801901ca342c17d84ad18c104d632c89a110c902e6686800b1a12002468180850cb601944534085895612bc6858f1b18c1002e24f8d0100e6341c244800900160f4c0428d0306e604d409f8ba7008202e49e8413f80223b0a09ac49f1a0210cc05b8c10810b139c24f8d011a1a021421392831a09021600480651129002e24f8d0100e6341c244800900220214681800b1c4e2e9c68283ed008204ae9e8842706ea02e2042c49f1a0212740398d0707aa021205cd1630d4502160048011110e13c42198c1100aa3ea41d980b880e700440428073263a1f6a039c07320c201cc68080851a0a0dd424480090fae139c5d38d0d056232dc68280091672019444a842f0db63042042d295010a34243eb8ba7001212240398d010022115c23c8d0d080a340c1b982b1196e016c09a8f8e810b15ac039c0110ed60214206849f00e5044e3b884e480e7343403280090cb601cc2f880d1a402219a042c0110ed6127c23c845d00e7343432d85910aea019451f404f87ca12bc01dce750fe100664528599114d00260398ba7009e00646088073174e03b403080910012341c008803b03823c7c0cc81ab0352342c67f8c61010a0f4c202840b1a06234c68084b306e60ee4765873f05220a0c68785f119ed021600880091a0e00ec98781c0807700246838073174e343401d83f307ce34041e48d02807700ec0048d0701a218446878d0d0d0200646088073174e03b403080910012341c2c88575129648041c38cff06d2342c45c82bf010903460048d07013b117474f403b803230440398ba700760024683801107a61014205868108ea02742f8800f19ee480467f82831d7e0924053c24d04a233d44a78cb6813b00246838d011a0634341e98177003230440398ba7007603b4687870f0e7a1d1435786ab0152029c3f5842f04922e64682813503fa4a52039c0091a0e3f940398e7d187d01ce684815718c2388c28f812b1a12055c6308e23002206a46e48019228e065a00cc019031230fc0c781910012341c0088b39013a2e9c0ad803d1a121844681807308f2115c22e8fb11a0a343c6868cf70ae61ed2039c0190322062461f809d174e0554630815b1a12002468393db027e342c30881a901323434068807306ca3e7c687868b0aea488c67f94071e9103460048d070032062461f809d174e056c68486111a06102c68083731a1a0f4c0c8815518c24f6c09f88d30302329c08981a9007a024c088809919ee480407988a90d763ff413e8bfd0ae9027600c8181031230fc0c781910012341c3839359082234240ab8c6105f2459200cc01103821bcc5d381a918c2055400c400980121bcc008809d038206a463081ab038600245d38155187e0344745409d801200440c48191187e02745d3815518c206a40e3813f1a1606a43c18152827f06a478b812311da1812089c0110352071c0cf819d1a1633fc78b83410246181204ec6f30011006605b8c3e802b2a1c2fd4009802a3404004801901ca04fc5d3868d2006304400c81ad1a1604fc0048c61002a34045d3868d02aa30fc24f81ab19fe027403180f101222ce468681130276062c0c68fe2827f00546808011045900660048c61013a00546808c11003234243468157174e30fc76a8d0d07a6100c09f8cff06ca470209fcd03095e1a040ed806301e202440d0813f1a162fe468785750f5a3b2c1df413f9a0603c404885390226083c68284291c21044e687857506d1006604e91c1013a00246308b39002200546808e1b174e055461f838719fe06840318c1101e207040bb817f20e6329c08980191a16111c7518cf505260984121401981e2024400891e71a0611147518cf5052600640af8d0f1a0a0a4437690908013027409f8201001211ac4af8f11187e30448a38ca702f206a40a9802b03b6010c0088d0d00ca07c468281e10aea16448318aa6827f06a40a9801d027d08061e980091e2230fc6089147194e05e404e81a902a600ac0ed80430022343403281f11a0a07842ba8591147e3f9c30441f18852011a004cf11187e30448a38ca702f206a40a9810d002a34040048401080607c468440099f26389c68580091a0907c60ad8ba683c30a642318f56813b004400a8d01045a2e9c04e814787f2343204ec09d02ee304400880151a0208b45d3803b19ee051c65b8bb31eba3c14a114147813a05dc6088011002a34041168ba7007633dc078805f10061a8c3578747014e33d41248f0e81c3045c582409d9a1a004400a8d01045a2e9c67b8c1101e22bec04e83f9100622cc35486ab0e2a1d7c78f8d0b088e11c405281c306ae0ae204ec3d319ee00546808c11012211ac0088ba715f600ec04e8f1f0802234c0e08199035615dc1418cfe813b2e9c027cd090d1a056c7888c3e808f03c4a0580a8802b004400a83d307da022c5d34015982210cc00a8047013a03641c3804f238102760ed843301e20274124940b1fd902760ed843301e202740bb940b1f2102760ed843301e211c43ad875f0d5e3e44740836b16720e1c67f8ba700c2024479a93bd033206a465386c10d1a05e41488c3f1a1e22dc7f1404f99fe026c04e8b95194e33d4182883a808f00545d38cf71822)) (q (ReplayFast.packedGroup 6 0x1461f8063194e05e40098fe5013e0552031c0051a02002c61f8009228e318408785011a16018c0398d0311a6469c25986d30e8a3e741ec8d0c80e7300400c40638032451c63085011a16068c0058c3f021e018c04880051a02012400480111a0e004c078817700e6111c681845f1c4e2ab41e9840904fa3a3409a407387aa1114023d1a70966010e36987451f39001600c800b187e00240028c1102fe340c0218d07002603c40bc8ca71c362e9c4af82b30d42451c63089490119010e00c845708163a7a002c37b0032002c61f800900220164755817700862e9c01e804707a6102c68380f500f61a8c74c8005076212240978055821e04444b3400580223fa483a800520ee01640088eab08c23c62023c05900223aac7f4837b075a2c64392404380b2004470c80198016010c6088047009a020402a8d010806006202ac0a702ee01cc65380851a16067c0058c3f022234240048f7900aa1b0a053c0431822011c02680111d5502060218c11008e01340088eab010a342c6848d030956234c023800b187e01cc6538111001205dc0708d01022e341c29c8774808f021468580431822342420e8b39174e011c04080f31a0e33dc9418f9f1a060f940538191031e3ec2053c4ab001630fc00487d10186340424581130fb90216042802125f102167c58d0109fa002c61f8073194e04440218c111a1200240088b391d5605dc7bc86c30daa06441c481610336067463082e919fd01ce0468043182206040218c11083a01cc6838f4f01032e9c07a804680e7010c608801108ae01cc0bb813880e7069c27d800b20a600440218c111a1230fc0398eab23ae1f447b9801d1a02030c0ba848b11ea0c749f540738086060460840439a12027c0048043174e021468183e50fe201cc021841d01020232042c41d008602046858ba7029e02a2021c04307023824021845f1a12002c61f8d07002605dc0bc8ca71c46318404680f1088e12b40ab404b80224cd2021c04b1a12002c61f800907a6021423581171a023434245804318c2388c32d84a9014d010e6818373001630fc245804300122cdc59d84af0172046c8a280c90261046e24580430e7a1d0439a8773072a138c28984370a7d02e63ef8e310fb902166818d09001630fc0048d07002603c40bb8179194e388c63085011a1614e4042408d8a02342a042c44512923cfa040cba701da011e6848d05001630fc5d3803d0012011c05c8d06808f002c61f8ba7007a0024008845708f20f4c03d86a10e76471c6848d010fba4a0c681401986f64692009cd0701e2002c61f80430012006468480471a020fa42458f9102361ac40098080808f00646848d07001630fc02180851a0a10a4221804707ea3432042c08d06f200646848d07001630fc0218009010a342c29c84471f722e9c029840323490216046814f00220214054c09f001206243f8408d80323424683800b187e010c68183dd088a011c2148d0506f64be46838d03088a342400480111a1614e47dc822d174d006600c8d0701e2002c61f8043011a340c2048e271a0a10a405486ad0e62386c2048e271a0a341c8e48d00811b341c0058c3f008611140468d0108660f54023408d80320044207808c8033341c0058c3f008600245d38fbd1a02051c3f880190d421aac214875f1a0a027c0bf8d030292342c0c4c50100e701cc653414981e21114239800912923184789811f029105fe2008e26828f341c0a38ba682af02440058c3f0012004408781a31d7609f45564073801630fc0bc811100e505560058c3f194e05e45d380ed022200246808fbd065a341c6848c0122021fc4039c6a10d461b543578161001630fc0bc8011033e06746858cff08c22a3c5438072829310cc680800b187e329c0bc8009002211b41168ba70f8609240d4800b0022054c6e481c1003a147c796413f802209bc98e938a82730d54755411786f6014c20691a481c31f749858f788117102404540d1852a019406840a780ca227a042d335174d01ce67a874719ed017600486c91d51015636a816080331fc40768fba8017343402e8055182202140bb81171a0200641e9800b00120384681837300e634243eb8ba70fe21f0c35082490e7641e468785f1014e33da070c40501c10156042805d00aa420c0ca8b39032501ce25d800b00e504d65d3800900fe1fc490094071d9e304208bc05d0032002c20580e19a1201ce32d814480bb01740398419003101ce02e8d0900e6342c00584651d22385c0a240898e761b241dc8013029101ce005808918c2045c03990ef1a01022602e8d09095a038468340738112342c02e8d091a0e01cc63084ad01c314e400488a080e700440d487af00e5022673e8011035a341c039cba700e6070202ecd0700320f4c005800900220224680805d081e10045d38d0301c23c7c09c81c91a16043463084b3174a469a070cba7001205dc0c4817f1822329c3f886a10daa2c14070810d18c2066c0b04089811239f45d34089801604ec039c00902ee06240394085801604ea039cfbd1821006600c800b0d26342200cc4eb001700240398d070016342400c8089111a0214681813506f201cc683800b1a12006429c8ddb1a1504d60059060811300441f483f71a022e9c02e8088810b002c68480731a0e0f7400c808513e502e622385391f71006668686810016) (ReplayFast.packedGroup 6 0x21e2026cbe11721012e4a391c10e224172024c04b0c8219843b086551cba214417f84bb009201340278a130bf2287a027c8510cc2013c0378b9113be27842a087670a3e1e441d988e12345013e428804f13be27844f685410a4a39b2027c6611db61f5419487691452150450e404d8cc2288451589e50a56015a024c0490097172c1854049a2d60c0c42886610ec2012402687d51db601543b48329009e012c1c98057972228ea02ac7610cc2012418188510faa3b6c3b4832900962e44281404f8cc245ac181804d0faa415c76d876909760ca4025911b09aa2202026c8c510da278c4f2812d09aa104a025ca2b04da233443b8393223604b4132404990a2277c7a28a1310a22e449a08a1c808723dc1db88e2807718742b284a6803302cc13b40158696058a009c06512610046194889080170b042e983210682384c888864509b606b40db85de8013293c542905c800b2e4c347800500122f6c1118cf2801308a41128ba2800b35ac5dd822719a1000600a80111a02000402183ff1a0e0014682842918221ddc1bc8059001200ec5d383d3001630fc01e80f500f61a8c74c81770eae329c088812f0912004a00ac00900762e9c02183d3001630fc01e8001002234041ff8d0701ea01ec355875f000a37546824011802a342402183d3001630fc01d8ba7007a0014682800916720dd4245812b1a0e34341588cb700221a8c3f8807f026a3044900805700a900460058c3f002a3424245800900762e9c0028d0506ea010c01e83d31a1a0ac465b80110e6a3a641ca842f18223dcc0bb818100323de200ac04307a600ec5d38001000a341400484050802341c00a8d008087010c6838001002209ba021c0051a0a010c680803b174e00249e883090d41010e00083791c66119495c8e87000a2ce402191470c061432021c00108ca342c01d8ba70792341c07a8d0f088215c40058c3f007a00146828097001231840d18049008633dc14292011159012601d8ba701ea343c0028d05012e33d487f828b0bb644ca021cd0f00021194685803b174e03d42b88061000a341404b801100860da467f404381ca039c1b28fc52386097412f911723f2222a01dc0010096010c684803b1a0e0014682800b187e340402483e9091644f2021c0010022022a01dcfe51c1600042038459007631840d482f08077002c61f8d091a02122c0028d0506ea01240008407002234341f78707182210bc1ca87330d921f7c98e8d0a800300040d48011038200040d48b390076451c30188ed11cd00ee00081a90022071a009c39907610006681801118c200ec00084b3095e342c6848f1f02ee1bcc6088fe50025000600080051a0a340c02186cb0e961dea023c30d2675010e630800b187e00240a5403b98c2340c0028d05001630fc0048ba7007a00ec4c0804d0fe500ee5d3800118c2340c2598d0b12fe002c61f803d000a3414681844b001200ec68380f51e4a01ea00ad3d101ea005201dc1ad1a06001468280111ba234343bd86810e9a2fec765857523d500060058c3f18c2043c0028d051a06112c0048b390002341c01d8d01085e30440219101008e342c0d68dd121f21b6c65b92d31a1a501c2ad806512f901363a087451c5e1aac58493488087002c61f810f000a34142258009009a3d3c3ab8e2502ee329c684819b07ae12bc7bc80890d8500ee63080011a0e340c008805d182200ec5d3840d263a342c0d1803b174e386c68484af001630fc0028d0500124d24369874500861fca01dc0051a0a002401d804f1a1100ee0028d050012102c09f897f0075017663080011a0e00146828d030896002c61f800916721f4499481810322063c653819b00ba33dc7058ba7007a03cc0318d0908163a7c22e83b30b22343482d806c80c70f94257807b01121a8202ec7d100b201561358ed08003002c61f810f000a3414681837700ce025c00480110852109c6088d0100b21ddc7f4875702ee329c0cd805501ea03dc5d38cf71c36097c1348d0919ea32dc2578001039e3e2202ac19b001630fc08780550d961b5c0b04055833611ac0058c3f1a0600249a484af1a12386c5d3895f007a01ec02e86a080870f8c68640198222329a00ac6ab0ebe5042002c00b187e00146808049003200240088b3900c6304400a84570c223a7c68183d30822019c5d38d0d008609f40398d0f244615d43878453104e3fdc05f805480e7115c2f68ed1027101565d380091d961d1439f86ab01e601fc67b8f9f1731010e00c801508ae3a7c1e986111a060014680809f001630fc004801102be20947ab8d0b11a6329c63084b30222010c8d34015800a340404f80090022341c0398ba701ea01540408d0308be4564686808518c200540748199219900560088009013e341c03980811a06117c8ac8d0d010a31840028d01174e4f4435280e31a0e2e9c07a80610022005467f81a126c2076c546943919e900561528014810b3d5c87b80d0810300240028d0100e62e9c9e886a501ea01840318c11002202046308f13228e06a400e8ca7012602140cf819d1a1633fc230815f06a23a42042c445013e004439f827d01d2118c68787e7050a33d485a8cf68103111402a8009000a34040398ba727a21a8436486a501ea018400891a71a1614040af8ca704fa024c0cd873e80ab002c02a8c3e80e703e4031c00b0032)))) (q (q (q (ReplayFast.packedGroup 6 0x5c509813b02d6000c05d8a1b0e71018e0098a31223612ec4108c4d0bd2175c87c863d12461744037854b0ae226542e4865f0c56274411885bb0f4a1e9c3b28799143e18ec03189f50ca6284c23e9167086218341c5938505924b4c8028961036a1a9c98940638c76168c2bd405f932a08c42ac892327ba16745f788df13c6175c2ec91e31465004e4ca806f0b92197c032801300ce28b4319815c802726540508067145a017c009850f00c6019c5168633132a01bc03281650a9619344e887bf0f9208c43d1872f0b76175c9f389e30ea20c9c97289228027019c5168633002601ba031c063132a19240508a3300ce28b441080650da22144070805f80be28aa070c5d1057608ca050c5cf1409019e03280671456265449193dd01421ca473d89e306960ab44e8880f00dd02860338923132a28ac1798a3280cf20846278067233d02260b288c880cf2654324806300ce217c119406780de17242af8a3280c7265403785c914661974464860680bb28145188065104201bc03191e30e52175c516805d07160e4c50981bd018607a446f822f20e203ba031ca0500de15242e58a31011228ca02fd3dd1dc1017602e85cb1409017688e8a3080af0d2c16592c509fe4ada02ac31d057a0792027c6410ca501362a48996808f174415d4017808e013c43c801710fe017443b88710a2621b42e586270099013e02780550fda011c627887b10fe18cc43b88710a26294c0374055809e21fc3f68047189e21ec2d0885c809f1fb40238c4f10f6015c1ce886f009e168c42e404f808e015c2e887ed189a175c627887b10e221dc43a929b0fb6148c1ce886f076e11b488d84bb0a26119a023c04f110221c4023805510fe005c43c9381236e4b6443d806500cd01561ce84e700be21e2023c87711024b6c437805510f211b4289806310fe21d4023836310c221ea031c86f099621dc032910d0f8e1e14933887080af015c027c04f1101015e037865f10e2171c02b88790c7a39743f68c4d00c621b4050874309d502862f38bfb0a66314a031c8512756018a02bc06f10e2171c42893ab0cbe21dc02e8b9110d9013e4288873275621dc32e8875102611f4027805710f2028424687690ec641548bc40a1872621c202bc8750ba245e43b191670716442c969887b00ae01bc23585d906c5019e4308e88809f21cc43a88130cee46dc428887710de13ac25b87c7009e40ec43f404f896e1f9440c85d71ec621ec2688e71072211ac027405f802e458443f405590e2144c2ac865d00ce21e443885cb002e21fc313863f1ec612ec02a88730ca621d443b886f0a261e6a02ac87110f2145c00b887f1ec612ec33b85cb0c4e0152023c8710a9a21bc31f88750fda21dc28992db08da4d548cf85d1189e3d8c02f8561110213ac0eb8363093607e42eb86cf04ce17da00bc649002e1924023887b00de15242e287291102022630a852080bb156442e808910f6167402e4089811221bc3f690f71cf617841a283428113156442e85a900bb017443840678d8e21ea031cb9110ed005e43f8047002e21ea023c06f0a92171443f808910da0d743df87bd0f4637bc023888100ce1764031404780de15242e280650c6637f40f48073008e21c40618393051a21ca044c87f0c6601bc2a485c500ca37f41ae81e90f7e1e8c044888123c6175c2dd822f20e221ac5f887ef10d1022643f835d0f7e1e8c03785490b8a01943198dfd03d2019c2ec89ab0b75019e43f863100ce21a202ec8790b96017407181e901120c84070887301ce21bc1c793eb0ba61eac2878d2b10ee028443d846d087e44244a640e781c221cc31e865281c318f43f680e10a3221ea071c8790b96038c43983930ac61e4c3b488770a8221d2071c05d0fda384c17f86570dd63a7c437887703f602242368cd680bb21e42e5887f043a07a4037854900ba37f2070c5470b960c8428b839303c61e44070886b06761a1c2eb92b50b0e01ba070c661202d035e06b844d08aa36f206bcdb9089e372a068d34f0ad103262de85f4817f08c412940b989ba27f2059c54f0ad902a661793650f3d029e0ec9226811b275451d408b8f2e2cc2044c8f110f1021617782ec8103039406b80dd0f1d01fe07280d701ce0374559407380de019484e406da2521944193893d0f8d019e03788cb10b9017631a8874808f019432687bf0f4601bc2a485c5213a191432f886924aa01742eb80470b7e08c4270886a808f01bc032909d0c9a1efc434865f008e495202ec5490b8a16e4023c42b10e1005e032806f0c9221b43f6830100ba4bbc66c887911e217142a485d3046e220477487bf0f7a1f243d18def0e5e018c2eb801710d61f3c77c401790da01bc02e92ef10f20194324830119b223c42e285490fda174c11b88811dd21efc3d187bd1bde018c2eb85550c62427442e81eb0cbe18943f48067064e0d1c8c685230146361c6cb8047195a0cac00b847b022a1a5a033c6471c95018e0e880110b760c9c435822f0af1017603787ed03d2017443c81fb0b8a15242e98521046e220202ec64900ca0c0442e864710da1fb462788811dd21f143de86fb1bde01742eb81d100220c9c725886a80bb467c2a681e90c8e16342c7820504560aa41e485fa80af41747a885d122e24c4c1c2859e80ab21d423e8877110219742f584c112e211ac2eb804fa4fe) (ReplayFast.packedGroup 6 0x52e009811580ca03ee96c8650802705544088013100e20140a580930122025415680fb04aa19940be86e70e5a3bea07dc70b0e563bea009c0fb106e0454418801302aa1fd4405881100920c74808816b0dce205c396902502b9057e95b84f72525045600987f50006024c04a90110dc21c6418383270229057680886e90f124884291881b097a39da08ac0fb106220dc80886e90f124884291881b022a39da0a4c62712f503ee07d81550292024c04a880b209220420a4c71d0dce004c0a480028297004c3fa40fb863a20c400980fb0ffe211c28d93eb0ba61474429884d20221b8c42784bd22f103ee0a5801302c60c7432e8831012e025407d815d0ff61fdc29293eb0ba63a540b78827097a45e43b1860b0a820e2c8cf87fc82bb025c04a90110dca1ba43d3815e81f7004c0b185c30b8e4ecc3fb88411086404425e82a2802720c40aa801302ca204407d8093012a202c41b90490e3605720afc5bf0bfe199a07dc0130c7a05d4970817901f648849bb820306a629f43e940fb82f205d4009817f0fa603ec925815e82ff18f410141798c7a004c101817502f21404970863d0c56024404a922118260b54898842482eb004c31e8093012e02540ba8203195105d6009817502f318ac0c28187103e19d20bac63d012e024404a8203182905be28f851d0ff105ae40f93b282c7145428987f682c3171c4244155a2d620c20a5c04910a9020e77a888480f308f40aa814b11ae08f403c8155010605840b18acb0a2605ac3df8e0f1a42296a0b5c55d15ed058e006807882c3020c03c823d02aa003457f4083847a0554124808306ba1efc707816513b1020e11e815501050576393934082af165429b917a80f305540ab89c5000628a450e855d0f7e1d8c03c8a0e82af21442e68649028a4c320aac06500064b6432887bf0f921e343d1872f02ba055400b835f24120c9c3a885d702ad05560aa84b482bb4b642e688e482af01bc34e80f082ab01948f185d7029601bc96c86510f7e1e8c9168bf1045e41c4461880d0379052e0a581e902ee030a0a5c0650b9a077c28a8002829340443fa41479e2a09ea09fc5d3058207fa09cd29f00dd04d675c8a308263151c2ce8366825f371c6898221179904ae19b831282531bcc7b5827a823700740108117884a1b7a08ac4c9002d044e54389788223189c492410f8cba172c09e8edb0e4e19e41af88d10a7d03e64a3915a81ef0af42f485f681eb13142f540f180de01948c140ef8a2e1ea2073d2bd1cb902fe2e480be81c70e3c3004019864a006206fc59b07f902ee8728850816b197426040b18c5e037a050c3250161027609489ba811301947744067829a018e12d85f714aa17f202ec01d08ba0b04190816f1fa233b2008c067270d000e024801100ba012451880650006004416085d3064220840448739113200749c382070bae11d403186cf02de3f449d8829f20b1022600180110092022481091e30466223a044c0030022019e04e820680bb01745154063809228c40088821064e2ffc3dd8a32809736cc4944049a2d60046037801113ea012c5188065140a171c02480b51425004e2e986b8802301bc32f80030ba6004451680631456171450f80671eca284c00b86b90025019e4108003002228b428c8a3300de018c51585c50a9228c40328ee90a421efc0f4878d140a078c061800d1425018e32f8a050b8e287c0088a2d0006174c9bf8a13233e217c1c588210a3228cc41a847d17d628c2008c003104215c400880651462248c2d1859d13ea28ac2e9839d113241d450f8a13002e162c0338a3325ea018a033c06f0cba28142e380310027072c46640118022241c0374011800615c40258013146233543df87a31466278c037854b0bb216ec00887bb045e274402fc3270af1012e00185d30d72070a009c0130096017a031c4db113212fc004405f80de152c50280130c7a28ac02488511426078c1c987930ed2397450f84bb22cd0126001828d0385004e51886250c66004c428864d0f7e2814037865f0b8e1ea2009c003051a23345188625124624e43df8a0527ca01ba001c06f000628b402f89d1124626541188013146218fc32a85c910420bfc4f1804914564bbc62781e904a628ca024c9951246004c518863f0caa0bfc4f182ad0ab2254c2d489f51eca0124502405f800628b402f8a2b233e0e2c0098a310ba21534068882125de3d8c25d863f132a01bc2e4865f0c564014a028e85152e124423d885111d2284a02fc165000628b40378995119a28140528559002628c47b184bb124624140fd805f13ea3d94509801702d610ea02fc38f0b52303c8818cde800715c403789951246000c4fa85a300be174403389d10462018c9a68957143e0edc69f81e70489018e037854b132a17244288a130c52018c41588b080cf174449189f50b460594033405f9246000c4fa85a300de28ac9ee805f0111000e491806f000628ac9ee805f0b3a022693b808913a1000e0098a31143e18ec037854b132a172432f839d10a2284c50286290e9211f43d480630f4e380c3f08a331cce0b242ec8a17083a22c4291823113a2059456680030ce640ba031c9230ba2004c518863d00c6059400189f50b46019e4fa8995140a23340528571143e0a6c1db8c290d3602ec07f91030c9d000e4ca8a05119a02940098a310ca6)) (q (ReplayFast.packedGroup 6 0x164c16e821b24ba16ac0a940cb88a211348928068818b2c845a4824d16a1030614f8241006a2892038c2491a9601c480e8007146e334a038cd4b049234c45c4824b275e334a034c07100d235e41e484051d9235c490081791b0d01a60608d531e2600ac00e810d0242048c08f8caf05ca2dc412486231ca634e41268c2501fe4ca40348f611b4205dc6cd8fa71b761b643528ff8818310148d88fde8157113412481611abe02ac61680971a86092c0b140ab849209441268ce7203a350a04bc1a9186d025622a84510002024c291844d012a025c1c08702812f000404980970492148c22a8451089a02540038c2b1a8209341278d5d08aa114467285f30e06497c0fe40978a461154228844d012a11041248425006a00cc35f8240812b375c6c480d716f23f7a049c001089a114422a8093192e328c6008c8c812700042268093192209242918a49089a17c463b8c95045205d2049c00108a2024c04a85f118e90256124816e8127456400080c1019609242b88589012600f404b8ca118ca02540a7807d0d423a9c75a80ab053e31ca055ceb504124e8463940979802000204ac221045217c462f40938492300461a93a9180e17c463d824d04a231cc80e8c5c8003024c2268451088e115406080cb0492000464c8c8f193a321c1c080951866456404b80411906100424f936e812f326c59685710b0a15fc2c4906518c608840a58ea70d4201f41f98b05190502562238455193a1144643844d191e326c06080cb049200f48ac85710b12318c713822102960f4c74d40018492000422884471b7e11346e7838108aa37846c580c11c4e456416e852707a615c46cf8d1b1bbe08848a38cb30de2082c6a3901d19d5000622684470882092400080951c4e38cc0778d82812b09240008451088e115422085231af6370c9a28b7305c20b7416c82e52262025489292ba812b367468881551a76451c0558cb08003114422384410a4602540008d7b268a025c16e91471b3a32c417081551a2234ec055c6f10442370204bd125022e08147024001812a0f4c22684470182032c20080971b0636346b9838122b2010429385710002088403e86a11d4e082475a81cd1a66407466b409788020f4c22684470182032c22080fb0ae216249418da911f634640208221286a01f204ac451088e115422080968127114422384550882024c04a8097905e3f246e14095818a024c22a8ca308a21154646844d1802325a049c095089a11442918097015605740b68c91012632220b6c16d18ea300463b416d849205b4524817582ea30149948c81080a32540bcc3f3123505d61248251049a316480e8c6e82db09240b6816f82de31b480e800718ae0944601416f849209341258c03275e315a0b6c381080a4ae20b1d3af19cd0586228844d012609246db8d5702c2309c128824d19c2407469e41618492001a0aec0c50155055692e8f528157025c04a844d08a2111c06584410a46055405581611af605749a24161a2b203ec6c140ab8182032c22080ab1b6a2ddc0b040ab815636fc5bd81618b0a15fc57940ab815635ec0aecb73224a086c78940ab8ae216242c2857f2006389c1e9815d008201f435086a91d4e1e7410680ab1a3905765b48af282ab092463c8c99191e321c64d91590ae21624631814b1d4e1a847fc90031905052e1048eb5039a31c480e8c5a812f0d5c124809681f745641e880ef96ee3f5204bc2991cbd02561ab844d08a2111c12482ad012a025c07785f11d4203ec6bd8c871b82088408bc2e11a2103ee226844701f623ec11094171a3103ee07d82211b1a326c5be82d902a645640918fdc81f703ec62d8c630b12432a07dd41722b22cfc2c2857f17b903be0778d55282e358c1108cf881df031463d8c7718ea101482f8c7d0b12088462f40c586ae4f6a04bc44d08a2111c22a80971aca35a46b08c011ab9025e228844708aa11041638ea1012e08840628c9d1b1e0b8468f40c597be31a46928fdb1a2d025e6f18ca51bce3f6c6e6409580e21144223845503d2089c04a8d6b058e3a8411c844708aa11045ef8de2812b086411381e900e202546b18b93044e359c7648d5a812b17c468e94171b81024e1c08a24812314c429989a8811f3a1480281168113283446a80a51339004e03780890026019406290508113004c0488097012602540a5885b01121efc38d9049107e0b2c37188570c5a0194047802710a640443ff816d163600c40b28cad05be07d204bc01300ca025c062c7a50f8203ea04bc0130122052c0aa88270c8e197c3128093012e02540ae8859108a02242e387bf0b7e1c6c2a29049107a0b2c06280ef109505762a692ef042605740098065012e0254752827f1a8905762e8854d01a2467c977862d0026191c032808f012e02541658ec7148a16940ec8d4482ab025c04a854b249205842df414b8126025c04a814b0f7e1c6c3d1815d104e058c193834b00de152c2df85c702a9058e0ae882702961efc3d1806f06b6025c04a816282bb023c6278822812302440098089106e004c032809110221ca496c9115104d024640887bf02ba05bc03a88230e12024404a88070b9a479412b416f9046205c3aa8815012e02442e5904c81e31e34078416b91e616920aec62d02b9058e2a585c082bb1efc001881f0dc6024c04881af10121fd20aac3071071) (ReplayFast.packedGroup 6 0x14d46e880808013007403480090baa06b4011936b04f209cc30b80db1509008e0d685d501ee008c04c82690bfa293c65a40238baa0074034800904ee0b0c0d6801103060712004c01d00221754339832500d2008c977936b0ade187430b803300121f4413882c30be2010c06c812280131754011936b0c2e004433992ef0ade187401980e3001216c416180b900874d9c06a40338066039422d807f03e500ce0608e60804717541338011064a480c2fe40098066008c62785d50c36048c27a90750c3e03dc10a80d10022002455182b5269a3e9418040098baa03dc30d80db035a0022011c01103060b8a00ec0d700464fb400e80430c3e0b4c44c805880870c7483a833508ca11a471e8310806706b40658dd124fd007601180d7063a41d42ea848500864fb444c801d00660b4c0188eab113a306c02a811680870c7406b8023008602a42ea806301ba019a054d1dd0b2211a419a40678046035c242931d0baa018c072878e80c7121498e876e80870c742ea84650a6a0cd406c861b0c3e0b4c44c92a90ac20a6a011c0432552008c02c80630c8e1582031c02300864aa406b801100ce018c1be927d0cf9018e1a482cb171617549548569063a004417a80631c7205a40e282c32436136413b40638baa018c2b4406785961754021856901ae019a02cc31d20ea0164165831080b3175406892a920ea2e2c216402380864aa41cf85d501a215a4051831d20ea008c37c88fd092e04744dc917d0011014e37c863f1ec6400c2c9402380864aa41cf85d501a215a406b831d0022014c011889905a205a4031831680a7010c02985d5008615a400880d717160d1c1a48a4f05960c7402c80a905860482054cd2f09bd0166165825b0bf6486c0904053a5520e7c2ea84970ad1010e09a861f0086452418e8daf02e62262021c0d70c3e153409a80af0006185c2a7862d0c3a053411d82ed00a616bc0214053892e009a021c011079a0c742ea8559147e05040fb856f11de0e2c02983a900b2220c2748eb304f60aa4054814703aa11ac8d588bd008604ba0a3c9f30a4a2aaa054cde517ae2ebc05440af8c3e04d48a4831d1b5e185c06b8169113202bc77e8232826b004489c854d01ae0c7430f82af1b5e17542fb82c30841048e2fb868709de1a1205cc6450171048618e8cfd037e2ab496a81c4823f14cc92e405d89be4e7400f8eab028d00460c1813f00ba436c008889904fe081c9c38487053e0bac065850c80bb436c2ea864500ba0482023c28d008d035606d80e917f617dc14b8686816302c40238fa50c8a174420d84db0d02048c06a8a4f01b6044c82e40d586a612fc4b040b1829619142e88123083602c405cc3530d224972058c6810ba2191406d84db01d202c4a1d8edc81631744058814f008e035474284a5016204d40a780d50ba2106c322881d11fe011c75988510c5a15944a280b913e618d408f40d58ba2136c06480b10d02191406d9355224a03520a7c5d10c8a036c26d868101d20b1474f85fc826b02c4322862d067e05ac9f7834b0ea2179c06a40b18c5a048c058833f0602169a058c1230d0202c42e882cd25ea1a62058c04709b6174406481450161032606485f6816302c451889b5008e1a04627898b0ba24bd491f84db10a204d47d985bd020619ea058c04710a24b6405886ff023d048e2e881d70246162a0a5c04709d904d62e885fd08d606d434f8eb88247438c62740d5808e13a475980d500ca4cf206ac5d10296011c75984e92086313c47f923f10a218b44da80d50d0e1a242f48523026a4174091943b17c2075454589f315022a7423e8eb9128623a209ac46b0d12148c4da8eb3247e21440e18be3131604d206ac14b09d2053c06a81550bee13d480681c282ab16f4a1d895c829f4234960414b81a63a84960411fa4261ad2059c3a10165011e08f886321ba047c05380470385047e2e8811f0bfa191406d8e9e82473e7c07e8fe90add047e2e8864501b6439408940db8bce0a9c7e340cf819e4b02053c5d10dee036c1d081230c32186c30b8569014e286428e93b309ae047c80283ba8247036c1d185d121ca048666d85f70bfa17a43dc411f8ba24a841b0817a81b7174437b862d0a3a11fc5c2911901b623cc08c4117915e1e3a058c54d022e17449a680d10161045e9fe8851022a1f0431281170b8648343db411780ca045442884cf00061efc3b18117233e153406882130c5a191c3de8def00de047c33f8da5064e175c13f8e3d0aaa163c7c2836f080245342db411f80ca240c50141179452271450e91670716442a086c1fb0185004e00988b481f7004c35d40c580261e1a039c0131dc500360788559078203ec4ff863100e6030c00680c481f7019407d85590782019424087bd1bde1efc3d189ff00de27e42e28a171cce148c20e87da81f727c436689ee81e307a407880ef8f7e0452071c6710ad24bbc2a8858a81af0c740af905a819711a474840c581c60ef2060d1c70edd025673d90f705b60252055c275222d025631e91170bc23912049c4eb09b901c698b854080d341d42e89059273a0af42fb405d8ba24bd43a18bcf21b64e1c103907517fe017444c40079a5a0f3c1278cc68003000404980950be202ac228844d00d2300403882e508a211340348c0100e20b842918451089a01a460080710492030400380c50196))) (q (q (ReplayFast.packedGroup 6 0x25bc0228001001e119433586131c4e3982007c00d0c5a18bc1d591af16cd000604c8001011e18b431783ab001a01a403340018c5618bc27693cf001e00041e99413011e018402c862d0c5e2dfc5a98b6116ea03cc14181a508a20314350841717023d6c114824700fa004c5a0803d096643bc1708b24801f003c045400181160004007c0590cd217dc23a84770d02003a000c08f00b218ac3178001169a2d8403f8b648003016404583ff011e18ac317800127a62d3c03f8b6a8003023c0008081034a183c34483d300c20164316862b0c5e01040418b81165e2d5c256815900be02740798283072601ec56c8a130d4214a40624083811e000404080590c5a18ac317808316562d4c256805f013a0e4c0328ad68107023c30983d30cd608a47fc86a90f3a041c8ac8504810318bc02c862b16aa2dfc5c1807f8452128a000c05901160ffc23b9413011e0b740008b5516da2e0c5b180f304520a0c7fc86a90e2a0adc1ab91ac8003022c047847700b20ffc23a860f0d1200045af8b4d16ca03cc1148ff90352388434086a9038e324c38a835704fa0ada000c08b011e11dc02c86690bee050c1e981a50142010403f8b53170203cc11482831d7e000407d407f80b219a404585f708ee023c335866d0c5e01fc5ab81a91c42025c0e390f116960d5c21e87d9168501fe047804100b219a404585f708ee0f4c34080a5012e10f403f8b45166a02dc04080831ee1029602081a501e608a41418ff901f61aa43ce81070c5a18ac3178281019a14a44d285b481430ffc02c8b4f0d0206a404b843d038e2d1c59e83570fb10266315862f09d9023e315862f279e13b458a408b80b229c2041c05901e603b458e408180b2088410f8b1280ff0164593815b002d01a61fd83f116dd019e5b583f31701017e0d989ac80b318ac786805900ca2d7202cc62b0c5a0164a0a879680b3505431681fb00b20db493140598c5a18ac0fd808a805304b4382400d80fe01644ed89f300ce14ac4e6805f00d200a4463805911ba01fc00692db002e246c4f989db0c56149451191a90efe0aa41568def131a2064552902c80ff0124006405f80be29dc006405f93f20034004806f00be019c2ec8081011e01fc4fb8263045e04fa02fc0670c6e020403f800d001227dc2508547013201bc2e288b101063774117805e81332184033408f8102003403486b881070c8c6ee4081801a002403f8be113ee246c098898c80ff01fc04080830a1e01a40068f7d064a1ada041c00d00120f02040c07f13fe02c41e0407f80fe143c034800d131a49cc03f891b001a276c004808113ee0c8c430859d0c6e1994858833d22be1f8c10b87990af902062878069001a18ac9588f7d063e230203fc50f00d2003400489f7123601fc27c86f513b501fe006800913ee246c8f0878b0f42003400489f7139a23640374069801a00244fb85d300d2059446e805917c2276c4f7898d118e0524052870d220a246a034c671001a19bc9f5805913b62634037891b00d227dc0f683c1139a02fc4ff40698cde19c495f800c80cf0034004892e80b345ac006d40313fa00343128be10eda0452006c00d004627da006c9fd001a005a022c06f008a04543df885112690116022805900c700cc0584059822a1efc02288510c4a018c022864500ce000c269805880cf002c03286451426277c96c806c80c7240432f88eb0f51016600580650006233c03689e480a71894521404580a6060c022405589261ea2029c05306a6047a029c04509b6191402987170141014e02283251276014c96c84db022a1f1c3c288510c8a3a940018055150a3f1c291853c80ab174c19283390d79014e19290e8808b189442881150f7e05940588e4300871c8c03c8492807f17a434a40079a5a001c5308c1880631a242348686802b0cec4519297186d002e00a800b0062131a00ac33b062a1d3c18d86490c8a10e434380650596178c00a92d9050e18bc2768b80806300fc3248027008606ec0a280650062423c27681530106005a021c03f0c9213b401f84cf008604ec0328c50808700fc2678011008a019442888bf127e3bc201fc51d179e029a00cc51d08fe3a14802808f134e135a004d16b003200242e8803f0cc6075c40e910b25de0e9c0fc403f8012174401f881d22161534029403f8c8200242e8841b00323a84058803f200a054c17e8297211a486c064403f8c82397400c8009243202c42e8803f02161dba01fc5d10ade102c3b74019a2c2002405885d10bfa17dc22e841b0032102c2b7919f0ace401430b81dd268616ac0a9858b05f90066004881d001202c460b400980661c8400e80630ba201a419280090be209dc00c8fd0801301542a686171cba153c2ea80330012004400e8325259a00fc03384eb00860ecc428806308d612ec83a858b0c3e000c02c815105fa0c9c3c18d270a86279a033c0111632070a031c01103861754031856f20ea0c941cc87cc80c7417416180550c2e39742a6854f03ee1594031804324a5018e0198b191f49015603185d50ad2015413392a900ce034431686411f4a188c9a680cf1545019e30c80e680c717542b4805504ce17f490592a880ab004402a81c280b30bdc93f40558baa12c2021d40f080a49fa01fc54f20ea175417a8037007e15ba019c0110385008e0088183038500260d680090baa) (ReplayFast.packedGroup 6 0x1a1a012c01b0ba21a04011802d005e00942fd402f800e11dc082800d27360eac27484dc804b006c0168681004617b42768101004900b600f801b0d02008c06985d10ec219142e982030cde170c4288717000e45ac32a81fb005a0b7416d82d5005e1a142f685ef011e03e45c9880105ce005c02c807f20ee000c1d88bf7015a108c5c88908805f19140168e5d0036174c8b5868109b61a0c27581b51cbe17ea016c01b0ba2007c2e1925d0a46191472e84bb0ec22144024921321e9008e322871709b601f200dc01b004602c200dc6810036191438b84db000e00bc92e8533149e00b406a402f800e0a3c0da802d820a00349cd83ab0125006e32287170bfa006c089402b83f61954a0380428037191401580b10bfa1c5c003801b005e0f441d8880100363902015c5fd0bea136c0038031013600b4015809f042a00cc284850b0d0618848918961013100ce339851f006624ea018c2c30c8a1c5c147811f1509007e036801f0ba601742fa85fd0bce01dc5424025800e179c048401f80da001c32284db01620d2c16592930ea2015c33886730b620094045806d27de136c322834b00624a4c45d80e9006a007c0818751000e169ca0788011f060ec43298098804b19141a5806d09b60b2c00382150372009417e40918cf62564006408b818e13fc041406d80da01de1a7811e80db01b4322834c80db1a04527823500da174c03b8109258101de4d785f1086a0044345406d8d020594527858280bb035c18e893a80a7242c486890f1226037c48840078bc201749fa81710d0201743218e7b015617840fd807721ee03840038829069a0a8414e9399198201bc029823100d9001e03b800d21ee038400581fb00ba445c2f085fb263a247407f8c0b19b216a402980dd0486001a03bc05d1cf6190c88b85e10bf606d416d8e4480bb02ac2f0805d22a2470202ec0bf222e024402e8519189e03342f08e7b222e29e414b82a9064e190c0558531287607ec070808b040602dc037800b00ee01bc1c5841525060c044de408b869639ea02ec2a90156445c006805d189e02442988a85012a033400580e11cf60c9c03780b7071e01de84d87950e5e152432f899706b2144c05c405d812a02fa028c46d0019012e1938e07015d009e9cc8042802306ac008800f238100462e980110bf90056241808a802306ac388800f80ea0054006801100160c8400b84f31d66012c02880cb02762e3403b800f004d014619085d300ea005475984f30096014400b800d0022258c06c8bc700ee010a00ad38701da0b042e985fd06420b042e9847508ee03bc915805d047600547a940ef864201440dd8191186e4ec2076d0db0ba6081c9c381b108ea179407481bb0ba606c49c385e521b6081c23a82c10642017417586950256028c310850c81cf03d400640e58176029400180a9016e18e42898525251d002e0058a388113002c04440e3801628fa070c00b0f2d037600589c681b7002c38940d98016123a068c00b1315033e0058a2e819b002c4a840cb8016224a064c00b22b903160058b108187002c4da40c1801623ba05fc00b106502ee0058a268173002c53740b780162832057c00b13d502a600589d6814f002c4ba40a58016291a050c00b11b501b6005893680cb002c4ad4063801625b202ac00b1339014e0058914808b002c46a4043801624aa013c00b12c9006690a800b8016011402193e900160114021801920e2009c94280111e1d006602280430022010c0138019001701140218011022a1efc428800b0c4a4834297404580860114029803303dd014e0218649008a014c03186ee80a71224324806511350116324800b00860114029805480c74b3404e4055822a1efc312920d0f51014e42880bb01390116464811500a61efa021c00b008a010c51d404580de010c022805511f2019477487bf0c4a4f9455c405580aa019477487c70f0a010c00b8a231441015602288eb008a019402192870da1011603c8165098e04543df80030f7a37bc0058043161618944d887a90a264a34199815714c9002e001800b008a011e02380628017011402a92d900160194021828d00da279203ec28f023e03a2036c0430c8a01b44674055816201f40b281150f7e010c31289b1161a015203ec645008a12e4061404381e2010c0618079864a01f2021c0ef0086198403c813d000501e603c898e808703bc050855900f2010c4e8813d134502860b28559021901f62e9807c813b011c07040018002074a02bc00100ad02660009180800b000400240858002021204bc0010265023e00086a681170004167408380020bb2040c001138101fe000889680fb0004873407b80022222035c001079501a6000828680cf000483240618002446202fc001070501660008ec680a3000433a40418002188a01fc6271b8900f616b91dc8043007c010855680270b149ab400f87220eac6254001800218b43368669001e01440fd8ffb03b22722007c01300020164334800f082217f2007d3cf001e000402c862d0cda18ac3348b330f2e1bcc13d4013a40e0002007d4130002040402c862d0cda18ac3348129098e0c02000c60f000219a49e1800f002600fc343400f8002003c04593c308b606d403540138116000422d8e90801f4f3c00791b11629003e000800f002646c47c98b6a802718bc316862b001a)) (q (ReplayFast.packedGroup 6 0x2494000892d000e249c4308011000a00044968921123e1444001400780220014000892d0cba24840058851000601bc25d85251ab10016008800f000a001c0048a1510a2000c0008a3b1442005c014906b0a56233c1938b1b13a5001e00880050012285400b84c31441001600880070cba0054006800f10a2000c002803f1332264c4308510800f004401d8007097600340008a1d145229042a3859d12ee283a007c011005e003c00480270096000c012806f00e200b2007c0010012009c00e800f002200bc25d8851000600942e991790ec6150401640118036015400c804500a6003400f828d008d0036010800b001a008c02181ab009a18449c181a7007a031c0048055006611ac25d8003254a1d84428813921150036010800d00a6005485e8f26801b00840298015217a16c40108053002a42f42fe80210032004c01a801100560b5c02f8059082a0032015c5530002002c02280350b263a441e283810fb613aa008c0210b86002c00c80130d02005400481fb00a642f401a8011172600c40b2802b00661b1495d40318032004c00885c3006200840058015001207ec02990bd0032004c5c98001008a01440158033009e38cc9c1402b800224b432e811110a21ea4393802b2682245a018c01502ca0062009c6f31cfa01240d381968023005400c81650042084400c868100a6005485e8035002600dc2fd85810021004e01082d7002a002c02990bd008a00d4009803300d6003424a80308027008400a8053217a17ec01080151bfe0b5c17082db0b1201a45c785c3002a002c02280530032002425d8571084a004c0108001254a11ec01c90bd082a3a441c58afd155a03ac020876110a2000c474864b1421010600092a510a207ec496808d1476250424c8cbf034a4d14039871f066200fc1e14031812e17ea00ac0790031004e1d5800c8023019c0098f2c801b00340084013824e049402040118022004c00a4011978a36b40188da2800b00440024055802224ca029c0112495014600890fc809f0044662404d80224f6a025c011010d0126008915a808f004472f4045802244e2021c0110e21001e72e80068077190400340358c7e001a019c4e7000d00be00889de805b00444ee402b80222462013c01113c9009600889e08043418c003401d802227b200dc04f000d006600881c28027009c0158bca801b0034019802d00962f0a006c013179200345e840159b8201245ea4013806a011c6d34011a2d6001a007d161000d002e7b1800680130024003c01100020294009800b00ae147423f80bd0182001c00e80bb016e000c0448051001e160c591400b80ae147423f936700164e3443185510a9e00ec94080610231004e02b851d08fe4d9c010800b8032005402180130002002c31380e4802b014c00586270cba03043d4878100a6011400180bb1446005a009c007015d003e02880e6800f0004009805700ea038401280070036003c32380150552059c03780cf018249b405b82591bf208c4050401580ae005401280130182002c03780bf0dfa255401780d31052175c5fa87da805f38dc4aa80570dfa2ab42cb4025816e015c03a801301c2002c0378549008649b400d800f014a000c0648513208a407c026842f0f610056009800b005e004c02b807503f6038427884cd19dd004e003805700ea4e0440e400f80ae01d402a4007801e001c02b8013002a4374802805b004204da00ac00700ae218c00a85d101660f34009800100ba038c79080bb004a133405b80550182173c001808900a22c7c9a580a48027001c02b80010ba2018c1d180132582015c28e83a480c72e1402b400780ae00040628075019a01bc071800b24da018c00380b680c7038c2ce80db00ca018c2ec80b5014d018601b817300c1015e0008851247e007402b40618a164be4283404d80de0314026405d819e14740304057814a000c05d81450c95010e0088164805f00bc021405380020292006c3d50019012e1ef800c80930f6c006404787c2003201ac3ed001900ce1fc800c80630f9c006402f8b520032016c3eb001900ae1ec800c804f0fcc0064025876e0032010c0090139007e000931480230004008800f000602a405280af0a5602ea00ec06f0b8e02da00dc00f0185005600082328023003c00a800101820074005806f002208bc13185d724da02bc05280b7021e000a008c0110af100560088ad30022028c280914a800f002c2a380e112d6144c001400593be264401f891e8003191438b801b21ca011c089801f0036191400380150a3a11fc38b8005051a1b7c08d800123fd001600f801b004219140038015004a009c0118004804f4974872851d08fe06f41c686de8047006c87281090045001600d847f000e4394011851d000a14ec285915902022002002c01f0c8a136c00d847f000e020c872802301a61acc01085d701021c5c01383011cba013c903800d11fe0014327801700a6451c24f8a7d0845009e32a8026804b007c322801b0042147438b86830b2e1f6c7f791fe8043006c8728023004204242fd4021803e191400d90e5024617442e9867123c61a14343802301a6147423f871709b6001c4d7943b01fa021401582d5011e0104400802107120dfc1d7807b051221f200dc01f0c8a1c5c428801b0b8617443b086810046034c01680d1004a0aa42f789a90096) (ReplayFast.packedGroup 0 0x240088761000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29032 : (runProg 6 (evenMask 217) (s29032,get4 s29032 0) p29032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h80 h84 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4124 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5363 u26 26) u90 90) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,Z6906,Z1846,Z1846⟩,(R u57 Z2938 57)⟩,⟨⟨Z166,(R (R (R Z4798 u26 26) u76 76) u90 90),Z166,Z166⟩,⟨(R u7 Z1135 7),(R Z5661 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7266,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3256⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5043 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5852 u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2336 109),(R Z7589 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3521⟩,⟨⟨(R u80 Z680 80),(R (R Z5183 u84 84) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1698 65),(R Z6694 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z7753 u28 28),Z2652,Z2652⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4288 u26 26) u90 90) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R (R (R Z5384 u26 26) u90 90) u107 107),Z980,Z980⟩,⟨Z1894,(R Z6997 u28 28),Z1894,Z1894⟩,(R u121 Z2963 121)⟩,⟨⟨Z247,(R (R (R Z4869 u76 76) u107 107) u112 112),Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5694 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z7288 u116 116),Z2183,Z2183⟩,Z3351⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),Z6074,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z7627,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3610⟩,⟨⟨(R u7 Z722 7),Z5223,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z6804 u116 116),Z1746,Z1746⟩,⟨Z2675,Z7797,Z2675,Z2675⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4515 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z5411 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z7104,Z1977,Z1977⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 Z306 7),Z4925,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1223 120),(R (R Z5737 u102 102) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2245,(R Z7502 u28 28),Z2245,Z2245⟩,Z3390⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5127 u84 84) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1586 91),Z6434,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7672,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3647⟩,⟨⟨(R (R u80 (R Z806 u76 76) 80) u112 112),Z5298,(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112)⟩,⟨Z1791,(R Z6854 u116 116),Z1791,Z1791⟩,⟨Z2745,(R Z7825 u116 116),Z2745,Z2745⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,Z5592,Z1106,Z1106⟩,⟨(R u71 Z2018 71),(R Z7217 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z329 71),Z4997,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1375 91),(R Z5775 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2262,Z7548,Z2262,Z2262⟩,Z3451⟩,⟨⟨(R Z621 u45 45),(R Z5151 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1634,Z6586,Z1634,Z1634⟩,⟨Z2585,Z7722,Z2585,Z2585⟩,Z3707⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z6887,Z1825,Z1825⟩,⟨(R u120 Z2856 120),Z7845,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4258 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,(R (R (R Z5368 u26 26) u90 90) u102 102),Z940,Z940⟩,⟨Z1853,Z6920,Z1853,Z1853⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z190 u84 84),(R Z4839 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),Z5666,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z7274,Z2136,Z2136⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5060 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1475,(R Z5858 u117 117),Z1475,Z1475⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7593 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3528⟩,⟨⟨(R u80 Z689 80),(R (R Z5194 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1704 65),Z6719,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z7758 u28 28),Z2658,Z2658⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R (R (R Z5389 u26 26) u90 90) u107 107),Z989,Z989⟩,⟨Z1928,(R Z7020 u116 116),Z1928,Z1928⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z269,(R (R Z4883 u76 76) u112 112),Z269,Z269⟩,⟨Z1182,Z5701,Z1182,Z1182⟩,⟨Z2188,Z7337,Z2188,Z2188⟩,Z3357⟩,⟨⟨Z436,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z436,Z436⟩,⟨Z1557,Z6155,Z1557,Z1557⟩,⟨Z2409,Z7631,Z2409,Z2409⟩,Z3616⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5249 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1758,Z6814,Z1758,Z1758⟩,⟨Z2682,Z7803,Z2682,Z2682⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4551 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z5521 u102 102),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z7135 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z5742 u102 102),Z1235,Z1235⟩,⟨Z2249,Z7513,Z2249,Z2249⟩,Z3422⟩,⟨⟨Z515,(R Z5132 u84 84),Z515,Z515⟩,⟨(R u91 Z1591 91),Z6466,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2512 57),(R Z7683 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u112 112),(R Z5308 u117 117),(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R u80 (R Z810 u76 76) 80) u112 112)⟩,⟨(R Z1813 u107 107),(R Z6861 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2781 62),(R Z7830 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z5615,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z7226,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z5005 u102 102) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1379 91),(R (R Z5796 u107 107) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7554,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3458⟩,⟨⟨Z631,(R (R Z5159 u84 84) u107 107),Z631,Z631⟩,⟨(R u80 Z1644 80),Z6610,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2608 u116 116),Z7729,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3713⟩,⟨⟨Z864,(R (R (R Z5348 u26 26) u90 90) u117 117),Z864,Z864⟩,⟨Z1829,(R Z6891 u28 28),Z1829,Z1829⟩,⟨(R u120 Z2860 120),(R Z7852 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R (R Z3985 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4263 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1862,(R Z6961 u28 28),Z1862,Z1862⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4849 u76 76) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5675 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z7279,Z2161,Z2161⟩,Z3319⟩,⟨⟨(R u1 Z392 1),(R Z5067 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u125 125),(R Z5871 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2360 62),Z7613,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3546⟩,⟨⟨(R u80 Z693 80),(R (R Z5198 u26 26) u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1726,Z6761,Z1726,Z1726⟩,⟨(R Z2662 u116 116),(R Z7763 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4307 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R (R Z5401 u26 26) u90 90) u112 112),Z1032,Z1032⟩,⟨Z1936,(R Z7032 u116 116),Z1936,Z1936⟩,(R u57 Z3019 57)⟩,⟨⟨Z287,(R (R (R Z4905 u26 26) u84 84) u90 90),Z287,Z287⟩,⟨Z1203,(R Z5715 u102 102),Z1203,Z1203⟩,⟨Z2204,Z7378,Z2204,Z2204⟩,Z3375⟩,⟨⟨(R Z464 u26 26),(R Z5109 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1578 u27 27),(R Z6362 u28 28),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u109 Z2441 109),(R Z7645 u28 28),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3620⟩,⟨⟨(R u71 Z745 71),(R Z5262 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u102 102),Z6818,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2690,(R Z7813 u116 116),Z2690,Z2690⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4614 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z5547 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z7168 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4947 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R (R Z5754 u107 107) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z7521,Z2253,Z2253⟩,Z3428⟩,⟨⟨(R u91 Z531 91),(R Z5137 u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1597 91),Z6506,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2542 121),(R Z7703 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3668⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5333 u26 26) u90 90) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R Z6867 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7834,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3874⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z141,Z141⟩,⟨Z1123,Z5642,Z1123,Z1123⟩,⟨(R Z2053 u56 56),Z7233,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z338 7),(R Z5011 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1386 91),(R Z5805 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7564 u116 116),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3501⟩,⟨⟨(R u109 Z641 109),(R (R Z5172 u84 84) u112 112),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1659,Z6630,Z1659,Z1659⟩,⟨Z2613,(R Z7742 u28 28),Z2613,Z2613⟩,Z3725⟩,⟨⟨Z887,(R (R Z5353 u26 26) u90 90),Z887,Z887⟩,⟨Z1833,Z6895,Z1833,Z1833⟩,(R u120 Z2914 120),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R (R (R Z5378 u26 26) u90 90) u117 117),Z973,Z973⟩,⟨(R Z1869 u116 116),(R Z6982 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4861 u76 76) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5688 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z7283,Z2171,Z2171⟩,Z3326⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),Z6030,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2367 62),Z7618,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3589⟩,⟨⟨Z705,(R (R Z5203 u26 26) u90 90),Z705,Z705⟩,⟨Z1736,(R Z6796 u28 28),Z1736,Z1736⟩,⟨Z2668,Z7772,Z2668,Z2668⟩,Z3787⟩⟩,⟨⟨⟨Z35,(R Z4379 u102 102),Z35,Z35⟩,⟨Z1049,(R (R Z5406 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1945,Z7083,Z1945,Z1945⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z296 u102 102),(R Z4915 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1208 u56 56),(R (R Z5732 u102 102) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2213,Z7497,Z2213,Z2213⟩,Z3384⟩,⟨⟨(R Z488 u76 76),(R Z5115 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1582,(R Z6410 u28 28),Z1582,Z1582⟩,⟨Z2459,Z7667,Z2459,Z2459⟩,Z3641⟩,⟨⟨(R u71 Z751 71),Z5271,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z6837 u116 116),Z1787,Z1787⟩,⟨Z2740,Z7820,Z2740,Z2740⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),(R Z5573 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2010 71),Z7209,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u71 Z324 71),(R Z4975 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1370 91),(R Z5760 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2258,(R (R Z7529 u28 28) u116 116),Z2258,Z2258⟩,Z3445⟩,⟨⟨Z555,(R (R Z5143 u84 84) u102 102),Z555,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6554 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7715,Z2560,Z2560⟩,Z3689⟩,⟨⟨(R u65 Z843 65),(R (R Z5339 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z6879 u116 116),Z1821,Z1821⟩,⟨Z2836,(R Z7838 u116 116),Z2836,Z2836⟩,Z3878⟩⟩,⟨⟨⟨Z162,(R (R (R Z4793 u26 26) u76 76) u90 90),Z162,Z162⟩,⟨Z1127,(R (R Z5654 u102 102) u107 107),Z1127,Z1127⟩,⟨(R (R Z2078 u102 102) u112 112),Z7243,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3231⟩,⟨⟨(R u71 Z361 71),(R Z5036 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1391 91),(R Z5838 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2326 109),Z7583,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3508⟩,⟨⟨Z657,(R Z5178 u84 84),Z657,Z657⟩,⟨(R u65 Z1689 65),Z6670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7748 u28 28),Z2632,Z2632⟩,Z3755⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5358 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1837,(R Z6899 u116 116),Z1837,Z1837⟩,(R (R u120 Z2928 120) u128 128),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,Z6910,Z1848,Z1848⟩,(R u57 Z2939 57)⟩,⟨⟨Z180,(R Z4821 u76 76),Z180,Z180⟩,⟨(R u7 Z1137 7),(R Z5662 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z7267,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3257⟩,⟨⟨(R u71 Z366 71),Z5049,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R Z5853 u117 117),Z1447,Z1447⟩,⟨(R u109 Z2339 109),(R Z7590 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3522⟩,⟨⟨(R u80 Z682 80),(R Z5185 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1700 65),(R Z6702 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z7754 u28 28),Z2655,Z2655⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4291 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R (R (R Z5385 u26 26) u90 90) u107 107),Z982,Z982⟩,⟨(R Z1897 u45 45),(R (R Z6999 u28 28) u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z265,(R (R Z4870 u76 76) u107 107),Z265,Z265⟩,⟨(R u71 Z1174 71),Z5696,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z7289,Z2185,Z2185⟩,Z3352⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),Z6081,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,(R Z7628 u116 116),Z2401,Z2401⟩,Z3611⟩,⟨⟨(R u7 Z723 7),(R Z5224 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z6805,Z1752,Z1752⟩,⟨Z2676,Z7798,Z2676,Z2676⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4519 u102 102) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),Z7107,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z308 7),(R (R Z4938 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1224 120),(R Z5738 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2246,Z7503,Z2246,Z2246⟩,Z3412⟩,⟨⟨Z493,(R Z5128 u84 84),Z493,Z493⟩,⟨Z1588,(R Z6442 u116 116),Z1588,Z1588⟩,⟨(R (R Z2480 u16 16) u64 64),Z7674,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3649⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u112 112),(R Z5299 u117 117),(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R u80 (R Z807 u76 76) 80) u112 112)⟩,⟨Z1792,Z6856,Z1792,Z1792⟩,⟨Z2772,Z7826,Z2772,Z2772⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,Z5596,Z1107,Z1107⟩,⟨(R u71 Z2019 71),Z7222,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z330 71),Z5000,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1376 91),Z5777,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2264,Z7549,Z2264,Z2264⟩,Z3452⟩,⟨⟨(R Z625 u45 45),(R (R Z5153 u84 84) u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1637,Z6590,Z1637,Z1637⟩,⟨Z2586,(R Z7725 u116 116),Z2586,Z2586⟩,Z3708⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5345 u26 26) u90 90) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z6888,Z1826,Z1826⟩,⟨(R u120 Z2857 120),(R Z7848 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4259 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z941 u27 27),(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1855,(R Z6949 u28 28),Z1855,Z1855⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4840 u76 76) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5670,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z7275,Z2151,Z2151⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),(R (R Z5062 u84 84) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1484,(R Z5859 u117 117),Z1484,Z1484⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7594 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3531⟩,⟨⟨(R u80 Z690 80),(R (R Z5195 u26 26) u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨Z2659,(R Z7759 u28 28),Z2659,Z2659⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5397 u26 26) u90 90) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1929,Z7021,Z1929,Z1929⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z270,(R (R Z4887 u76 76) u112 112),Z270,Z270⟩,⟨Z1183,Z5707,Z1183,Z1183⟩,⟨Z2194,(R Z7358 u28 28),Z2194,Z2194⟩,Z3359⟩,⟨⟨Z440,(R (R (R Z5086 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨Z1563,Z6190,Z1563,Z1563⟩,⟨Z2411,(R Z7632 u116 116),Z2411,Z2411⟩,Z3617⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5251 u112 112),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1759 u102 102),Z6815,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2686,Z7808,Z2686,Z2686⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4567,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z5527,Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z7148,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z316 7),(R (R Z4942 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5746 u102 102),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2250,Z7518,Z2250,Z2250⟩,Z3424⟩,⟨⟨(R Z517 u27 27),(R Z5133 u84 84),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1592 91),(R Z6486 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2518 57),(R Z7690 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z811,(R Z5309 u117 117),Z811,Z811⟩,⟨Z1814,Z6864,Z1814,Z1814⟩,⟨(R u62 Z2789 62),Z7831,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R Z5619 u107 107),Z1118,Z1118⟩,⟨Z2030,Z7227,Z2030,Z2030⟩,(R u126 Z3205 126)⟩,⟨⟨Z334,(R Z5006 u102 102),Z334,Z334⟩,⟨(R u91 Z1381 91),(R (R Z5797 u107 107) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7557,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3491⟩,⟨⟨(R u109 Z632 109),(R (R Z5160 u84 84) u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u80 Z1646 80),Z6614,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2610 u116 116),(R Z7732 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3715⟩,⟨⟨Z868,(R (R Z5350 u26 26) u90 90),Z868,Z868⟩,⟨Z1830,Z6892,Z1830,Z1830⟩,(R Z2877 u117 117),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4270 u26 26) u90 90) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z961 91),(R (R (R Z5375 u26 26) u90 90) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1865 u116 116),(R Z6972 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4852 u76 76) u102 102) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5676 u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2162,Z7280,Z2162,Z2162⟩,Z3321⟩,⟨⟨(R u1 Z398 1),(R Z5068 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u125 125),Z5986,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2362 62),Z7614,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3547⟩,⟨⟨Z695,(R (R (R Z5199 u26 26) u90 90) u107 107),Z695,Z695⟩,⟨Z1729,Z6793,Z1729,Z1729⟩,⟨(R Z2663 u116 116),(R (R Z7764 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4308 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R (R (R Z5402 u26 26) u90 90) u112 112),Z1038,Z1038⟩,⟨Z1937,Z7048,Z1937,Z1937⟩,(R u57 Z3020 57)⟩,⟨⟨Z290,(R Z4909 u84 84),Z290,Z290⟩,⟨(R Z1205 u56 56),(R Z5716 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2207,Z7388,Z2207,Z2207⟩,Z3376⟩,⟨⟨Z473,(R Z5110 u84 84),Z473,Z473⟩,⟨(R Z1579 u27 27),Z6386,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u109 Z2443 109),(R Z7647 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3632⟩,⟨⟨(R u71 Z746 71),(R (R Z5264 u102 102) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u102 102),(R Z6829 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2691 u56 56),Z7814,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4659 u112 112) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1098 u30 30),(R (R Z5552 u107 107) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z7203,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z5755 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R Z7524 u28 28),Z2254,Z2254⟩,Z3430⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5138 u84 84) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1598 91),Z6518,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2547 121),Z7712,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨(R u1 Z825 1),(R (R Z5334 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z6874,Z1818,Z1818⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7835 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3875⟩⟩,⟨⟨⟨Z158,(R (R (R Z4789 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨Z1124,Z5645,Z1124,Z1124⟩,⟨(R Z2055 u56 56),Z7234,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z340 7),(R Z5014 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1388 91),(R Z5806 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7566 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3503⟩,⟨⟨(R u109 Z644 109),(R (R Z5173 u84 84) u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1663 1),Z6634,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R Z7743 u28 28),Z2619,Z2619⟩,Z3729⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1834,Z6896,Z1834,Z1834⟩,(R u120 Z2920 120),(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,(R (R Z5380 u26 26) u90 90),Z974,Z974⟩,⟨(R Z1870 u116 116),Z6988,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5689 u112 112) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,(R Z7285 u116 116),Z2173,Z2173⟩,Z3328⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1530 126),Z6031,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2368 62),Z7623,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3591⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,Z6797,Z1738,Z1738⟩,⟨Z2669,Z7776,Z2669,Z2669⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4380 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,(R (R Z5407 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1948,Z7084,Z1948,Z1948⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z297 u102 102),(R Z4916 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1210,(R (R Z5733 u102 102) u112 112),Z1210,Z1210⟩,⟨Z2242,(R Z7499 u116 116),Z2242,Z2242⟩,Z3385⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5118 u84 84) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1583,(R Z6411 u28 28),Z1583,Z1583⟩,⟨(R Z2475 u64 64),Z7668,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3642⟩,⟨⟨(R u80 Z787 80),Z5276,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1788,Z6838,Z1788,Z1788⟩,⟨Z2741,(R Z7821 u116 116),Z2741,Z2741⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4719 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5580,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z7210,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u71 Z325 71),Z4977,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1372 91),(R Z5768 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2259,(R Z7530 u28 28),Z2259,Z2259⟩,Z3446⟩,⟨⟨Z561,(R (R Z5146 u84 84) u102 102),Z561,Z561⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6555 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z7716 u116 116),Z2576,Z2576⟩,Z3690⟩,⟨⟨(R u65 Z845 65),(R (R Z5340 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z6883 u116 116),Z1822,Z1822⟩,⟨(R Z2848 u56 56),Z7839,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨Z163,(R (R (R Z4794 u26 26) u76 76) u90 90),Z163,Z163⟩,⟨Z1128,(R (R Z5656 u102 102) u112 112),Z1128,Z1128⟩,⟨Z2083,Z7244,Z2083,Z2083⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5040 u112 112),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u91 Z1392 91),(R Z5841 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2330 109),Z7584,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3512⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5179 u84 84) u117 117),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1692 65),Z6674,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7749 u28 28),Z2634,Z2634⟩,Z3756⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1838,Z6900,Z1838,Z1838⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R (R (R Z5366 u26 26) u90 90) u102 102) u112 112),Z917,Z917⟩,⟨Z1849,Z6911,Z1849,Z1849⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4822 u76 76) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5663 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7272,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,Z5855,Z1461,Z1461⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7591 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3524⟩,⟨⟨Z686,(R Z5186 u84 84),Z686,Z686⟩,⟨(R u65 Z1701 65),Z6713,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R Z7755 u28 28),Z2656,Z2656⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4294 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z983,Z983⟩,⟨(R (R Z1920 u102 102) u117 117),Z7016,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z267,(R (R Z4871 u76 76) u107 107),Z267,Z267⟩,⟨(R u71 Z1175 71),(R Z5698 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,(R Z7292 u116 116),Z2186,Z2186⟩,Z3353⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),Z6102,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,Z7629,Z2407,Z2407⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R Z5231 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,Z6807,Z1753,Z1753⟩,⟨Z2680,Z7799,Z2680,Z2680⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4531 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5414 u26 26) u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),Z7114,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z4939 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1228 120),(R (R Z5739 u102 102) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2247,Z7508,Z2247,Z2247⟩,Z3413⟩,⟨⟨Z500,(R (R Z5129 u84 84) u107 107),Z500,Z500⟩,⟨Z1589,Z6450,Z1589,Z1589⟩,⟨Z2507,(R Z7676 u116 116),Z2507,Z2507⟩,Z3651⟩,⟨⟨(R (R u80 Z808 80) u112 112),Z5301,(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨Z1794,Z6858,Z1794,Z1794⟩,⟨(R u62 Z2777 62),Z7827,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4763 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R Z5602 u102 102),Z1109,Z1109⟩,⟨(R u71 Z2021 71),Z7223,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z331 71),Z5001,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1377 91),Z5778,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2266,Z7551,Z2266,Z2266⟩,Z3455⟩,⟨⟨Z628,(R Z5155 u84 84),Z628,Z628⟩,⟨(R u80 Z1640 80),(R Z6594 u116 116),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2596,Z7726,Z2596,Z2596⟩,Z3710⟩,⟨⟨(R u65 Z854 65),(R (R Z5346 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6889,Z1827,Z1827⟩,⟨(R u120 Z2858 120),(R Z7849 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4260 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u27 27),(R (R (R Z5371 u26 26) u90 90) u102 102),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1857,Z6955,Z1857,Z1857⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4842 u76 76) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5673 u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2157,Z7277,Z2157,Z2157⟩,(R Z3263 u125 125)⟩,⟨⟨Z387,(R (R Z5064 u84 84) u107 107),Z387,Z387⟩,⟨Z1487,Z5862,Z1487,Z1487⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z7595 u28 28) u116 116),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3534⟩,⟨⟨(R u80 Z691 80),(R (R Z5196 u26 26) u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1723,Z6744,Z1723,Z1723⟩,⟨(R Z2660 u116 116),(R (R Z7761 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5398 u26 26) u90 90) u112 112),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1930,Z7023,Z1930,Z1930⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z284,(R Z4889 u76 76),Z284,Z284⟩,⟨Z1193,(R (R Z5710 u102 102) u112 112),Z1193,Z1193⟩,⟨Z2196,(R (R Z7360 u28 28) u116 116),Z2196,Z2196⟩,Z3372⟩,⟨⟨Z453,(R (R (R Z5087 u26 26) u84 84) u90 90),Z453,Z453⟩,⟨Z1569,Z6214,Z1569,Z1569⟩,⟨(R Z2423 u45 45),(R Z7633 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3618⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5254 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1760 u102 102),(R Z6816 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2687 u56 56),(R Z7810 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4575 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5536 u102 102),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z7155,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4945 u26 26) u90 90) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5748 u102 102) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2251,Z7519,Z2251,Z2251⟩,Z3425⟩,⟨⟨(R Z518 u27 27),(R (R Z5134 u84 84) u117 117),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1594,Z6498,Z1594,Z1594⟩,⟨(R u121 Z2535 121),(R Z7693 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨(R u1 Z814 1),(R (R Z5328 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),Z6865,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2790 62),(R Z7832 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z5623 u107 107),Z1119,Z1119⟩,⟨Z2041,Z7231,Z2041,Z2041⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5008 u102 102) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1384 91),(R (R Z5800 u107 107) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7561,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3498⟩,⟨⟨(R u109 Z635 109),(R (R Z5163 u84 84) u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u80 Z1649 80),Z6618,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2611,(R Z7737 u28 28),Z2611,Z2611⟩,Z3716⟩,⟨⟨Z877,(R (R Z5351 u26 26) u90 90),Z877,Z877⟩,⟨Z1831,Z6893,Z1831,Z1831⟩,(R u120 Z2907 120),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5376 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u116 116),Z6976,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4857 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5678 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,(R Z7281 u116 116),Z2164,Z2164⟩,Z3322⟩,⟨⟨(R u1 Z404 1),(R Z5071 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1497 u125 125),Z6014,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2364 62),Z7615,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3550⟩,⟨⟨Z696,(R (R (R Z5201 u26 26) u90 90) u112 112),Z696,Z696⟩,⟨Z1734,Z6794,Z1734,Z1734⟩,⟨(R Z2664 u116 116),(R Z7765 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4310 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5403 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1940,Z7049,Z1940,Z1940⟩,(R u57 Z3021 57)⟩,⟨⟨Z294,(R (R Z4910 u84 84) u102 102),Z294,Z294⟩,⟨(R Z1206 u56 56),(R (R (R Z5721 u102 102) u107 107) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2209,Z7490,Z2209,Z2209⟩,Z3380⟩,⟨⟨Z484,(R (R Z5111 u84 84) u117 117),Z484,Z484⟩,⟨(R u91 Z1580 91),Z6406,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7648 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3633⟩,⟨⟨(R u71 Z748 71),(R Z5266 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6830,Z1765,Z1765⟩,⟨(R Z2692 u56 56),Z7818,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4667 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1100 u30 30),(R Z5566 u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1997 7),Z7204,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z4950 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1368 91),(R Z5756 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2255,(R Z7525 u28 28),Z2255,Z2255⟩,Z3441⟩,⟨⟨Z548,(R (R (R Z5141 u84 84) u102 102) u112 112),Z548,Z548⟩,⟨Z1603,Z6522,Z1603,Z1603⟩,⟨(R u121 Z2548 121),Z7713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,(R Z6876 u116 116),Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z7836,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3876⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z159,Z159⟩,⟨Z1125,Z5652,Z1125,Z1125⟩,⟨(R u120 Z2062 120),Z7241,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z341 7),Z5019,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1389 91),(R Z5809 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2323 109),(R Z7568 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩,⟨⟨Z646,(R (R Z5176 u84 84) u112 112),Z646,Z646⟩,⟨(R u1 Z1666 1),Z6638,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,(R Z7744 u28 28),Z2620,Z2620⟩,Z3752⟩,⟨⟨Z897,(R (R (R Z5356 u26 26) u90 90) u112 112),Z897,Z897⟩,⟨Z1835,Z6897,Z1835,Z1835⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4286 u26 26) u90 90) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R (R Z5381 u26 26) u90 90),Z976,Z976⟩,⟨Z1871,(R Z6994 u28 28),Z1871,Z1871⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5691 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,Z7286,Z2175,Z2175⟩,Z3337⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),Z6058,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7625 u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R (R Z5206 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,Z6802,Z1740,Z1740⟩,⟨Z2670,Z7777,Z2670,Z2670⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4399,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1054,Z1054⟩,⟨Z1949,Z7091,Z1949,Z1949⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z298 u102 102),(R Z4919 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1212 120),(R (R (R Z5734 u102 102) u112 112) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2243,Z7500,Z2243,Z2243⟩,Z3386⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5121 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1584 91),Z6418,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7669,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3644⟩,⟨⟨(R u80 Z798 80),(R Z5279 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1789,(R Z6844 u28 28),Z1789,Z1789⟩,⟨Z2743,Z7822,Z2743,Z2743⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,(R Z5582 u117 117),Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z7211,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z326 71),(R Z4991 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1373 91),(R Z5769 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2260,(R Z7537 u116 116),Z2260,Z2260⟩,Z3447⟩,⟨⟨Z599,(R (R Z5148 u84 84) u107 107),Z599,Z599⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z6562 u28 28) u116 116),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2581,Z7717,Z2581,Z2581⟩,Z3691⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z6884,Z1823,Z1823⟩,⟨(R Z2849 u56 56),Z7843,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z164,Z164⟩,⟨Z1129,(R Z5657 u102 102),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z7246 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z5041 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1393 91),(R Z5842 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2332 109),(R Z7586 u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3517⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5181 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R Z6682 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z7750 u28 28),Z2635,Z2635⟩,Z3757⟩,⟨⟨(R Z913 u84 84),(R (R Z5361 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1839,Z6903,Z1839,Z1839⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4191 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),(R (R (R Z5367 u26 26) u90 90) u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1851,Z6913,Z1851,Z1851⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z189 u76 76),(R (R Z4838 u76 76) u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R Z5665 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7273,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5059 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1471 u30 30),Z5856,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7592 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3525⟩,⟨⟨Z687,(R Z5192 u84 84),Z687,Z687⟩,⟨(R u65 Z1703 65),Z6717,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R (R Z7757 u28 28) u116 116),Z2657,Z2657⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4295 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R (R (R Z5388 u26 26) u90 90) u107 107),Z986,Z986⟩,⟨Z1925,Z7018,Z1925,Z1925⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z268,(R (R Z4874 u76 76) u107 107),Z268,Z268⟩,⟨Z1177,Z5700,Z1177,Z1177⟩,⟨Z2187,(R Z7322 u28 28),Z2187,Z2187⟩,Z3355⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z6126,Z1553,Z1553⟩,⟨Z2408,(R Z7630 u116 116),Z2408,Z2408⟩,Z3615⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5247 u102 102),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1754,(R Z6808 u28 28),Z1754,Z1754⟩,⟨Z2681,(R Z7801 u116 116),Z2681,Z2681⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4539 u102 102) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u117 117),(R (R Z5417 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),Z7124,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 Z312 7),(R (R Z4940 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1229 u84 84),(R Z5741 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,(R Z7512 u28 28),Z2248,Z2248⟩,Z3415⟩,⟨⟨(R Z514 u27 27),(R (R Z5131 u84 84) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1590 91),Z6462,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2509 57),Z7678,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u112 112),Z5302,(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R u80 (R Z809 u76 76) 80) u112 112)⟩,⟨Z1797,Z6859,Z1797,Z1797⟩,⟨(R u62 Z2780 62),(R Z7828 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4766 u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R (R Z5604 u102 102) u117 117),Z1113,Z1113⟩,⟨(R u71 Z2022 71),Z7224,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z5002 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1378 91),Z5788,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2282,Z7553,Z2282,Z2282⟩,Z3456⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1643,Z6602,Z1643,Z1643⟩,⟨(R Z2607 u116 116),(R Z7728 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3712⟩,⟨⟨(R u65 Z856 65),(R (R Z5347 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6890,Z1828,Z1828⟩,⟨(R u120 Z2859 120),(R Z7851 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4262 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u27 27),(R (R (R Z5372 u26 26) u90 90) u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1859,(R Z6957 u116 116),Z1859,Z1859⟩,(R u121 Z2949 121)⟩,⟨⟨Z194,(R Z4847 u76 76),Z194,Z194⟩,⟨(R u7 Z1148 7),(R Z5674 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,Z7278,Z2159,Z2159⟩,Z3318⟩,⟨⟨(R u1 Z389 1),(R (R Z5066 u84 84) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,Z5868,Z1490,Z1490⟩,⟨Z2348,(R Z7596 u28 28),Z2348,Z2348⟩,Z3545⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1724,Z6757,Z1724,Z1724⟩,⟨(R Z2661 u116 116),(R Z7762 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4306 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R (R (R Z5399 u26 26) u90 90) u112 112) u117 117),Z1023,Z1023⟩,⟨Z1931,Z7031,Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z285,(R Z4903 u76 76),Z285,Z285⟩,⟨Z1194,(R Z5712 u102 102),Z1194,Z1194⟩,⟨Z2198,Z7377,Z2198,Z2198⟩,Z3373⟩,⟨⟨Z462,(R Z5103 u84 84),Z462,Z462⟩,⟨(R Z1574 u27 27),(R Z6226 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2426,Z7639,Z2426,Z2426⟩,Z3619⟩,⟨⟨(R u71 Z742 71),Z5256,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1761 u102 102),Z6817,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2689 u56 56),Z7812,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4607 u107 107) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z5542 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z7167,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z318 71),(R (R Z4946 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5749 u102 102) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2252,(R Z7520 u116 116),Z2252,Z2252⟩,Z3427⟩,⟨⟨(R Z519 u27 27),(R Z5136 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1595,Z6502,Z1595,Z1595⟩,⟨(R u121 Z2541 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3666⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),Z6866,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2792 62),Z7833,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R Z5636 u112 112),Z1121,Z1121⟩,⟨Z2052,Z7232,Z2052,Z2052⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z337 7),(R Z5010 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1385 91),(R Z5802 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7562 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3500⟩,⟨⟨Z637,(R (R Z5164 u84 84) u107 107),Z637,Z637⟩,⟨(R Z1654 u128 128),(R Z6622 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2612 u116 116),(R (R Z7739 u28 28) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3722⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5352 u26 26) u90 90) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1832,Z6894,Z1832,Z1832⟩,(R u120 Z2908 120),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4275 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z5377 u26 26) u90 90),Z971,Z971⟩,⟨(R Z1868 u116 116),Z6978,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4859 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5687 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z7282,Z2166,Z2166⟩,Z3323⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),Z6029,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2365 62),Z7617,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3551⟩,⟨⟨Z703,(R (R Z5202 u26 26) u90 90),Z703,Z703⟩,⟨Z1735,Z6795,Z1735,Z1735⟩,⟨Z2665,(R (R Z7768 u28 28) u116 116),Z2665,Z2665⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4311 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1046,Z1046⟩,⟨Z1943,Z7050,Z1943,Z1943⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z295 u102 102),(R (R Z4914 u84 84) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1207 u56 56),(R (R Z5723 u102 102) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2210,(R Z7491 u28 28),Z2210,Z2210⟩,Z3382⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5113 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1581,(R Z6409 u28 28),Z1581,Z1581⟩,⟨Z2455,(R (R Z7650 u28 28) u116 116),Z2455,Z2455⟩,Z3635⟩,⟨⟨(R u71 Z749 71),(R Z5267 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z6835,Z1773,Z1773⟩,⟨Z2735,Z7819,Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4679 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),Z5572,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),Z7208,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z322 71),(R (R Z4951 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1369 91),(R Z5759 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2256,(R Z7526 u28 28),Z2256,Z2256⟩,Z3443⟩,⟨⟨Z550,(R (R Z5142 u84 84) u102 102),Z550,Z550⟩,⟨Z1606,(R Z6526 u116 116),Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z7714,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R (R Z5338 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z6878,Z1820,Z1820⟩,⟨Z2825,Z7837,Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z4792 u26 26) u76 76) u90 90) u112 112),Z161,Z161⟩,⟨Z1126,(R Z5653 u102 102),Z1126,Z1126⟩,⟨(R u120 Z2075 120),Z7242,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3211⟩,⟨⟨(R u7 Z344 7),(R Z5027 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1390 91),(R Z5810 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2325 109),(R Z7578 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨Z652,(R (R Z5177 u84 84) u112 112),Z652,Z652⟩,⟨(R u1 Z1672 1),Z6654,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R (R Z7746 u28 28) u116 116),Z2623,Z2623⟩,Z3754⟩,⟨⟨Z909,(R (R Z5357 u26 26) u90 90),Z909,Z909⟩,⟨Z1836,Z6898,Z1836,Z1836⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4287 u26 26) u90 90) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112),Z977,Z977⟩,⟨(R Z1893 u45 45),(R Z6996 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5693,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z7287,Z2177,Z2177⟩,Z3341⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1536 126),Z6073,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7626,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3609⟩,⟨⟨(R u7 Z720 7),(R (R Z5207 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z6803,Z1741,Z1741⟩,⟨Z2674,Z7787,Z2674,Z2674⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4407 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R (R Z5410 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1950,(R Z7097 u28 28),Z1950,Z1950⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z4921 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1217 120),(R (R Z5736 u102 102) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2244,Z7501,Z2244,Z2244⟩,Z3388⟩,⟨⟨(R Z491 u90 90),(R Z5126 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1585 91),Z6430,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7671 u116 116),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3645⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5292 u112 112),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1790,(R (R Z6846 u28 28) u116 116),Z1790,Z1790⟩,⟨Z2744,Z7823,Z2744,Z2744⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4754 u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5586,Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z7216,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z327 71),(R Z4995 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1374 91),(R Z5772 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2261,(R Z7544 u116 116),Z2261,Z2261⟩,Z3449⟩,⟨⟨Z620,(R (R Z5150 u84 84) u112 112),Z620,Z620⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6570,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2582,Z7719,Z2582,Z2582⟩,Z3696⟩,⟨⟨(R u65 Z849 65),(R (R Z5342 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z6885,Z1824,Z1824⟩,⟨(R Z2850 u56 56),(R Z7844 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨Z165,(R (R (R Z4797 u26 26) u76 76) u90 90),Z165,Z165⟩,⟨(R u7 Z1132 7),(R (R Z5659 u102 102) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7253 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z364 71),Z5042,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1427 91),(R Z5846 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u109 Z2334 109),(R Z7588 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3519⟩,⟨⟨(R u80 Z679 80),(R Z5182 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1695 65),Z6690,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R Z7751 u28 28),Z2651,Z2651⟩,Z3758⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5362 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1845,Z6905,Z1845,Z1845⟩,(R u57 Z2935 57),(R Z4107 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29032 ok29032)
