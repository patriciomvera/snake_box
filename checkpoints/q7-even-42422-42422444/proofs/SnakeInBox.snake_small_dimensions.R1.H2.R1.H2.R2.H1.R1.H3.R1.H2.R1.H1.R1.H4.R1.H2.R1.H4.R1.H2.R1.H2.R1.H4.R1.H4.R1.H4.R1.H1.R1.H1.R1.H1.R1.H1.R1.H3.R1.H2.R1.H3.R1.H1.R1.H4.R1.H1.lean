import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s40149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 828753601236353050) (lf 57349)) (node (lf 12819095703) (lf 1035947767908483083) (lf 12819095703) (lf 12819095703)) (node (lf 11732412989545260630046) (lf 1026926274868150324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 59930162520101) (lf 134700107366420) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 13490004101) (lf 3506539) (lf 90166933454884) (lf 13490004101)) (node (lf 88859811084653856798556166) (lf 864776896133988380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276696404162) (lf 1116992771199778870) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941733) (lf 134702925938750) (lf 1941733) (lf 1941733))) (node (node (lf 9731940489) (lf 116557292929064) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 100062672109608) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 8265096218100487585864) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 7453340364479616499720) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 100064618692662) (lf 1269787) (lf 1269787)) (node (lf 65425170161703) (lf 819749695953223724) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 1026940568922259546) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 792710507210866700) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597573) (lf 3440973) (lf 909828290133966874) (lf 1597573)) (node (lf 10805813393) (lf 1117015862219309152) (lf 10805813393) (lf 10805813393)) (node (lf 7084410014100092207262) (lf 1117009263874179124) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 65428391796839) (lf 765696606900404250) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 3020005381) (lf 3449251) (lf 101166210678822) (lf 3020005381)) (node (lf 57727112241161) (lf 9150539909450900865052) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 900822185827434554) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15973843120) (lf 630578721601978376) (lf 15973843120) (lf 15973843120))) (node (node (lf 10403111059) (lf 837764092583575563) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 109956934729768) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 8412724213885960978504) (lf 6510223439) (lf 6510223439)) (node (lf 1941693) (lf 828743704692031500) (lf 1941693) (lf 1941693))) (node (node (lf 120409073868947) (lf 900825487650652224) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 900814489246040108) (lf 135802505322647) (lf 135802505322647)) (node (lf 990912328639266970) (lf 1103463281693196296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178789) (lf 7010456383720266088468) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3227993) (lf 828755800662294560) (lf 4630585349)) (node (lf 11208532131) (lf 819740897712603164) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 125351439925300) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846534) (lf 1103503965234642976) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385035) (lf 126452897726475) (lf 7453367404769078444074) (lf 385035)) (node (lf 90068884532267569981440010) (lf 9150620974244193681436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899512329) (lf 8486511182484352008250) (lf 4899512329) (lf 4899512329)) (node (lf 111830139851395718072385586) (lf 6272613635771236352008) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537312389) (lf 1035922481624170540) (lf 10537312389) (lf 10537312389)) (node (lf 35737416605737) (lf 125351037157416) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 828747003226963980) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397525) (lf 1035937874786959432) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957909034) (lf 1026915279752052780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321435) (lf 666609718516678668) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 7305658332095684329492) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3375461) (lf 765702101975515172) (lf 1105927)) (node (lf 55528894341157) (lf 900805692213329948) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 8412616117599299239990) (lf 15235342531) (lf 15235342531)) (node (lf 13282128667113555558440) (lf 134701315325990) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695879) (lf 1026906486276390940) (lf 12348883024) (lf 1695879)) (node (lf 26941055082509) (lf 105557411659816) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181262915) (lf 1008911876090413120) (lf 7181262915) (lf 7181262915)) (node (lf 2040053) (lf 8191102041038283653128) (lf 2040053) (lf 2040053))) (node (node (lf 10805764245) (lf 125351036878859) (lf 10805764245) (lf 10805764245)) (node (lf 3691421747) (lf 1117019159478976552) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 119853881704534) (lf 5839052823) (lf 5839052823)) (node (lf 3293453) (lf 7453223273088327909388) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 116557561544788) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 900819985864507444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709958095008) (lf 1103503963892465676) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473717) (lf 828755799991205910) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548869) (lf 3522881) (lf 747682205907861530) (lf 548869)) (node (lf 1318945) (lf 1117012563684425818) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 109956934729780) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 1103473178237517846) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 106507) (lf 3285391) (lf 7010528451209908797478) (lf 106507)) (node (lf 127005875298467) (lf 900805693153017884) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026937276495052932) (lf 9150566945342316298294) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503516619794991923246) (lf 134703328591940) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456905) (lf 119856096297000) (lf 11879456905) (lf 11879456905)) (node (lf 8707655931444491223180) (lf 102260353220648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 9150539933640156676168) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437688) (lf 891787498379329544) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738740763) (lf 900822189384204346) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957927) (lf 9150404810258172526636) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388194831515674) (lf 8486529217773582450784) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293467) (lf 101164465848332) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3178833) (lf 84669375315994) (lf 1597575)) (node (lf 123705863938193) (lf 125353654567012) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028256) (lf 126450683002932) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 1103489671180615706) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293082253) (lf 3219847) (lf 7453376409769309945894) (lf 95118293082253)) (node (lf 57727649128457) (lf 85769021210652) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 8486403096093294919738) (lf 44535120453701) (lf 44535120453701)) (node (lf 958563) (lf 666607518621007880) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 954857684640038919) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1035937872303685672) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 16577847487) (lf 7453151215494289850380) (lf 16577847487) (lf 16577847487))) (node (node (lf 8043618171440365453450) (lf 1026926277485690944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 8486403088396713525292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1103472077786349576) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 6125039689778361270292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 6272640672762163413028) (lf 4630814725)) (node (lf 11476983971) (lf 1026906483658653724) (lf 11476983971) (lf 11476983971)) (node (lf 869299194036617376) (lf 136347495776308) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720617126) (lf 101166076616740) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647215) (lf 774704907143184412) (lf 909820590197129258) (lf 647215)) (node (lf 102816082649251) (lf 837764092583575592) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874249) (lf 1026922976736215098) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007219) (lf 828752500516749320) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 100064886702132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11215841098488869093392) (lf 1008926169741606952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330785989) (lf 8486511196778003169364) (lf 121510330785989) (lf 121510330785989)) (node (lf 3547567) (lf 8781343810401557757964) (lf 3547567) (lf 3547567))) (node (node (lf 88521223348365) (lf 1117002668079775816) (lf 88521223348365) (lf 88521223348365)) (node (lf 105016045559979) (lf 8265123224305089069100) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070927) (lf 1103466580496564236) (lf 14967070927) (lf 14967070927)) (node (lf 3440941) (lf 7453367392674450538516) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3506533) (lf 7010555471708161441828) (lf 581639)) (node (lf 125905692565637) (lf 1026906483658752028) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704851525) (lf 954863182332723254) (lf 5704851525) (lf 5704851525)) (node (lf 109412288176133265261609034) (lf 1103490771766001706) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7600842271574581133446) (lf 1116978478555529244) (lf 909831583702794302) (lf 7600842271574581133446)) (node (lf 11068532859376786292772) (lf 119852807651368) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119860593516682) (lf 981890278997311552) (lf 119860593516682) (lf 119860593516682)) (node (lf 8121147495) (lf 7010528434717234380808) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458903) (lf 9060565044) (lf 12416458903) (lf 12416458903)) (node (lf 12282388643) (lf 864785690750517292) (lf 12282388643) (lf 12282388643)) (node (lf 5839167561) (lf 123152416637014) (lf 5839167561) (lf 5839167561)) (node (lf 3260687) (lf 6494001588452941152268) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 123154631229526) (lf 4228112411) (lf 4228112411)) (node (lf 12953559213) (lf 1026920777309929524) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 1103466581033435156) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 6125039693076896153626) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 7231889373497756303386) (lf 286739)) (node (lf 87046201075363972919820304) (lf 1035951068658057312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575599) (lf 1035937872303685684) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 1103489670912180246) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 3359091) (lf 7453277330577507614758) (lf 1155211)) (node (lf 1035927981061849222) (lf 8486403079600620503068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 9150593966940080570422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911055) (lf 1103512763877933126) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 125351036780555) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 102261695397928) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1035937872303800392) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 999873891047030792) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897410068490) (lf 1008908580172857402) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107859607) (lf 9150422824656682041388) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 9150621011627589025888) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440925) (lf 8781559983183671934988) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3293521) (lf 7453223284083444187168) (lf 1335443)) (node (lf 15101075617) (lf 1117019159478976519) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421873) (lf 1026940568519524404) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214782563847118798886) (lf 1103473178908606496) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774698310208405636) (lf 3441021) (lf 999890383721447462) (lf 774698310208405636)) (node (lf 1400875) (lf 8412724189696705167388) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 9150539925943575281722) (lf 57729796874311) (lf 57729796874311)) (node (lf 974931) (lf 7010438362724686807048) (lf 974931) (lf 974931))) (node (node (lf 46731190509587) (lf 981879282806915083) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 981901273039798312) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 9150620998433449492552) (lf 6107586627) (lf 6107586627)) (node (lf 16510730430) (lf 8781316788803793485836) (lf 16510730430) (lf 16510730430))) (node (node (lf 18143888236557) (lf 954873081225707592) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526455) (lf 8043735273822407524396) (lf 12953526455) (lf 12953526455)) (node (lf 1008927827197329564) (lf 134702523547656) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326247) (lf 7305631310497920057364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3211615) (lf 7453232293481722200100) (lf 13221568645)) (node (lf 15235113123) (lf 774704901304713244) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 837769593363054646) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 1103492970386636836) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302673) (lf 837755301926486044) (lf 107764488208452) (lf 1302673)) (node (lf 837764100167843978) (lf 981879282806915112) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514207752328) (lf 8412616123096857378880) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859795) (lf 8191093033839028895752) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238822162438) (lf 116553870114827) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11879702701) (lf 1117012562409111592) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364884) (lf 1026937270387376212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227913) (lf 828750301761896460) (lf 3227913) (lf 3227913))) (node (node (lf 6936696433977169445004) (lf 1008922871206674439) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911276715) (lf 8486511174787770613804) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338129) (lf 747674511809495052) (lf 6510338129) (lf 6510338129)) (node (lf 3178801) (lf 81370840432660) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3457383) (lf 891813892295540772) (lf 1630343)) (node (lf 125355399856260) (lf 7379517370382741323804) (lf 125355399856260) (lf 125355399856260)) (node (lf 97926681115941660810297348) (lf 8486457137089800208438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176132714901618730) (lf 96765278486576) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288473613) (lf 9060122664) (lf 909835983359918150) (lf 3288473613)) (node (lf 97318390292645) (lf 136347495333928) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436432397) (lf 9150593972437638709312) (lf 5436432397) (lf 5436432397)) (node (lf 7986798647) (lf 7010555456314998652936) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416360585) (lf 837769595577647158) (lf 12416360585) (lf 12416360585)) (node (lf 837769598262853778) (lf 1008900880973856812) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120885321) (lf 1117018059967332438) (lf 8120885321) (lf 8120885321)) (node (lf 3195157) (lf 7453232280287582666764) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 126453166162006) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 102260353220660) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 1103475377126588436) (lf 7181459491) (lf 7181459491)) (node (lf 3440955) (lf 7305631313796454940698) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 765696606027989018) (lf 1106053)) (node (lf 123705863954589) (lf 123154631311456) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 1008922871206674484) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 134700241584150) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3252619) (lf 891813892429758502) (lf 1155085)) (node (lf 22542605918217) (lf 8265096193911231774748) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007486189767) (lf 1035927976967716918) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 16442523728) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 9329000488) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 1035933474257109032) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 8412697192288196706376) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 6051198665889813790732) (lf 2007277) (lf 2007277))) (node (node (lf 120407060603027) (lf 1035930175722176523) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 8486367059599694495788) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1117018059967381604) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 6051225691885624573972) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3473749) (lf 7305658338692754096160) (lf 1089541)) (node (lf 2617548835) (lf 136347495776267) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 1035951066443415604) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 1103489671583268896) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 3383707) (lf 891813892698193962) (lf 253969)) (node (lf 58827831894059) (lf 8486529180390187106332) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 1116994970223034426) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007667) (lf 7010456377123196321800) (lf 1007667) (lf 1007667))) (node (node (lf 10182981046450943836164) (lf 1008900883859898412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040583343) (lf 116555346772008) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1026937269984608340) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 6051225687487578062860) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635348) (lf 1008916277022687304) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136352328261814) (lf 954857686116761644) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909938767) (lf 1103492968507588616) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 7453223277486374420500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 6494019616045590200356) (lf 11074183301)) (node (lf 29140078370853) (lf 8412490002516081475612) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 9150449851752004452406) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 1103512761596231716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433739) (lf 85771235803164) (lf 108864000032838) (lf 1433739)) (node (lf 26941055131661) (lf 94565113888808) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8412670166292385923136) (lf 1663051) (lf 1663051)) (node (lf 991349) (lf 828753600028393480) (lf 991349) (lf 991349))) (node (node (lf 12282159251) (lf 119852807651339) (lf 12282159251) (lf 12282159251)) (node (lf 11879686289) (lf 1035953265466703912) (lf 11879686289) (lf 11879686289)) (node (lf 5839151175) (lf 1117009263874359380) (lf 5839151175) (lf 5839151175)) (node (lf 3178765) (lf 6125057699778824273932) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 1026937272601968724) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295844221098) (lf 1026915280154820652) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401457250336) (lf 1103489670241091596) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326257) (lf 828747003898052630) (lf 3326257) (lf 3326257)))) (node (node (node (lf 79791760605864921497911300) (lf 3359083) (lf 101166076461092) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 819740901202378780) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377215173) (lf 1008906378532274230) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742765) (lf 134703731900490) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957257) (lf 102263909990440) (lf 999910174930747466) (lf 5435957257)) (node (lf 103915728511141) (lf 100061329932328) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495254455284219916) (lf 9150620994035402981440) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 16712130743) (lf 891813890416492552) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808402580) (lf 981884783653765174) (lf 101165808402580) (lf 101165808402580)) (node (lf 1387172460461588500) (lf 1116987273641361452) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120967241) (lf 8412724223781565628506) (lf 8120967241) (lf 8120967241)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 136348770959446) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 1116994970222805044) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 1103490770289606676) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 6493992588950267789338) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 7010510430214329516058) (lf 90117)) (node (lf 14966579351) (lf 1035947770391609434) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 105560230330420) (lf 106115691405495) (lf 106115691405495)) (node (lf 55531981545509) (lf 1103466581167652886) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13490069641) (lf 3539307) (lf 999889284209819684) (lf 13490069641)) (node (lf 88859811120682653817520134) (lf 8265006121918684200988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954873085387358340) (lf 8265123229802647207990) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941677) (lf 1103490773510832196) (lf 1941677) (lf 1941677))) (node (node (lf 10805715085) (lf 116557561364520) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 1116992771199516712) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 8412670170690432434248) (lf 5436465223) (lf 5436465223)) (node (lf 8121147497) (lf 7305793433487435923464) (lf 8121147497) (lf 8121147497))) (node (node (lf 32437673631771) (lf 100064887128118) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437512784544503578662) (lf 8264961094718503436332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844703002698) (lf 9150612001129799385178) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 882806691430170636) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3457357) (lf 101165405175834) (lf 1138823)) (node (lf 12953329821) (lf 1035953265466703883) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 119852807929908) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 1103475377529241626) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3020136461) (lf 3473785) (lf 1071957877524906022) (lf 3020136461)) (node (lf 26940786647049) (lf 1008892084881113116) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177416278150) (lf 8043681238323460374586) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15973843120) (lf 6051198663690790535176) (lf 15973843120) (lf 15973843120))) (node (node (lf 12013723795) (lf 837764098019508268) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 981894675969933352) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 8486511190180933402696) (lf 6510223433) (lf 6510223433)) (node (lf 1810621) (lf 7010429357724455305228) (lf 1810621) (lf 1810621))) (node (node (lf 6862900449933387776138) (lf 981890281211904064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135801968320663) (lf 8043681230626878980140) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 1103464381204840456) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 7305604288900155785236) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 7453250305681208459296) (lf 1409392645)) (node (lf 11476967587) (lf 837755296490520604) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118384) (lf 1117018059967332404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365720846502) (lf 1103473179177041956) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647179) (lf 136348770959367) (lf 891806191687614506) (lf 647179)) (node (lf 96218878664867) (lf 1116978477548781596) (lf 96218878664867) (lf 96218878664867)) (node (lf 57729259970569) (lf 1008908578226700346) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 720650714149552136) (lf 2023669) (lf 2023669))) (node (node (lf 14295474325) (lf 94565113888779) (lf 14295474325) (lf 14295474325)) (node (lf 26941055115281) (lf 126450683002920) (lf 26941055115281) (lf 26941055115281)) (node (lf 5704933397) (lf 981901274113589332) (lf 5704933397) (lf 5704933397)) (node (lf 3293443) (lf 7010456379322219577356) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397517) (lf 109960223342664) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 1035922479141011500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 1103463281961631756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326251) (lf 7453232284685629177876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3391845) (lf 8191120070829955956772) (lf 73735)) (node (lf 88253503491431971867082756) (lf 954848888547082268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 8486403093894271664182) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757367775272) (lf 1103512761730449446) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 122058139566174) (lf 1433759)) (node (lf 59926672416805) (lf 109955995041832) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181393995) (lf 1026926274868330560) (lf 7181393995) (lf 7181393995)) (node (lf 2007269) (lf 747672311913824264) (lf 2007269) (lf 2007269))) (node (node (lf 10134659209) (lf 125353654517812) (lf 10134659209) (lf 10134659209)) (node (lf 3959857203) (lf 136347495776296) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 1117012562409111638) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 8191093036038052151308) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 1117009265149542484) (lf 4228128799) (lf 4228128799)) (node (lf 12953559227) (lf 954863182198259764) (lf 12953559227) (lf 12953559227)) (node (lf 15101313184) (lf 134699570495500) (lf 15101313184) (lf 15101313184)) (node (lf 3506485) (lf 7453250300183650320406) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 6494019610548032061466) (lf 155659)) (node (lf 53330676293661) (lf 1026943867054456839) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372719) (lf 981894675969933364) (lf 106115691372719) (lf 106115691372719)) (node (lf 107598678058756990325784612) (lf 1103475377260806166) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 221195) (lf 3309935) (lf 7453250308979743342630) (lf 221195)) (node (lf 127005875364007) (lf 8043681221830785957916) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404100) (lf 8412724203990356328502) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1648378493627121710) (lf 134703462613062) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 11879587985) (lf 123154362794024) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 1008908577555300392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 981894675970048072) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437688) (lf 891787499989942280) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738707987) (lf 954865384912748602) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107957911) (lf 8264979109117012951084) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 1026943867457142880) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326235) (lf 7453340366678639755276) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204363) (lf 3211601) (lf 6125057710773940551712) (lf 1204363)) (node (lf 123708011454621) (lf 1117018061242564708) (lf 123708011454621) (lf 123708011454621)) (node (lf 1441187619047604256) (lf 7114244148) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 134700509823002) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 3375485) (lf 909818391173873702) (lf 95118293049477)) (node (lf 10920688686960707141640) (lf 1116978477548617756) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 4899528773) (lf 9150485882748046737466) (lf 4899528773) (lf 4899528773)) (node (lf 958547) (lf 5682272789415183171592) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 954857684640038923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 109958276907048) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1026930673317609544) (lf 5839167571) (lf 5839167571)) (node (lf 16577716415) (lf 666609716033650700) (lf 16577716415) (lf 16577716415))) (node (node (lf 8043618172539877081226) (lf 1035933474257109003) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 900814490588217388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 747672312786239496) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 6272613642368306118676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 6494001601647080685604) (lf 9463472261)) (node (lf 12013854883) (lf 1035913683047612444) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 7379535399074901999670) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1103486373316771876) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 85770967089180) (lf 101166881767472) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 864785690750451752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028745) (lf 9150611983537613340730) (lf 7047028745) (lf 7047028745)) (node (lf 2023651) (lf 7010501413119470108680) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 102263909990452) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 1026940568519524392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 1008922871877861460) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 6051252709085342334988) (lf 3383707) (lf 3383707))) (node (node (lf 103914654638221) (lf 116557292945492) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559963) (lf 981879283881033772) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070879) (lf 1103469879031496716) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 882786896194338836) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3539301) (lf 7453277329477995986980) (lf 1122439)) (node (lf 94569074278532) (lf 1035913683047710748) (lf 94569074278532) (lf 94569074278532)) (node (lf 6778593349) (lf 8043735279319965663286) (lf 6778593349) (lf 6778593349)) (node (lf 109412288176133265261609002) (lf 134701583761450) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187857) (lf 1116978478823964700) (lf 891820483728162884) (lf 1187857)) (node (lf 11068532859376786292748) (lf 123151745187880) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119860392116362) (lf 9150566950839874437184) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121147479) (lf 7305676339897124077576) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376969) (lf 7113965579) (lf 12416376969) (lf 12416376969)) (node (lf 12282388627) (lf 900814488306352172) (lf 12282388627) (lf 12282388627)) (node (lf 8120885333) (lf 1117015860944044118) (lf 8120885333) (lf 8120885333)) (node (lf 3293455) (lf 828753600296828940) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 125353386082390) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 100062672109620) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 1103469879568367636) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 6272613645666841002010) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7305676349792728727578) (lf 548883)) (node (lf 10625756967207516225552) (lf 1035951066443415563) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575583) (lf 1117002666804314164) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 1103490770423824406) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1269899) (lf 3391859) (lf 792724800862027814) (lf 1269899)) (node (lf 1035927981531652230) (lf 900805694495195164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768226848774) (lf 8486529194683838267446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911023) (lf 134703731048522) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 125353654517800) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 1116994970222805032) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 109958277021768) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 5534689831825006821388) (lf 1007675) (lf 1007675))) (node (node (lf 87421711769747) (lf 1008908580441292858) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1117015860944126048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 76972793921548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3342673) (lf 738678306798600224) (lf 1597587)) (node (lf 123708011454609) (lf 1117019159478976523) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421857) (lf 119853881704500) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 1103475377931894816) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774704907479523466) (lf 3473789) (lf 828759099868315690) (lf 774704907479523466)) (node (lf 32438747504683) (lf 8486511165991677591580) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 1008908577555529786) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 675614717875765256) (lf 974899) (lf 974899))) (node (node (lf 29139004465157) (lf 981879286095626284) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452267) (lf 1008922871206674472) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 1117002666804592712) (lf 6107586579) (lf 6107586579)) (node (lf 16510599358) (lf 5682272791614206427148) (lf 16510599358) (lf 16510599358))) (node (node (lf 15944730714125) (lf 954873081494143048) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184567) (lf 8265096202707324796972) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1103489669972656136) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7453205263087864905748) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 747687703466000420) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7379472334386467536924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644392003) (lf 9150422830154240180278) (lf 6644392003) (lf 6644392003)) (node (lf 66527500755017) (lf 134701180911652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 900805696709787676) (lf 107764488405060) (lf 1433745)) (node (lf 837765199679471754) (lf 1008900880973791272) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 110514207752328) (lf 9150485886046581620800) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859763) (lf 738665112659066888) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044239291965446) (lf 116557561364532) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953460911) (lf 1026943867054456872) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 9150611997831264501844) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 7010483400919983849484) (lf 3260681) (lf 3260681))) (node (node (lf 8117288054694580748428) (lf 1008922873824018516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911276699) (lf 1008900881645305900) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 1103473177566429196) (lf 6510338081) (lf 6510338081)) (node (lf 3211569) (lf 5903651740395191353366) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3178857) (lf 909828290805055524) (lf 1122313)) (node (lf 1026915284114751620) (lf 7822239228152575868956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853827) (lf 954863183674900534) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941613) (lf 134702926594110) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 9328558120) (lf 8781560015069509140550) (lf 5435957261)) (node (lf 97318390292621) (lf 837769590141796392) (lf 97318390292621) (lf 97318390292621)) (node (lf 5033730061) (lf 8486529200181396406336) (lf 5033730061) (lf 5033730061)) (node (lf 7986667575) (lf 7305703361494888349704) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 900819990092513334) (lf 12416458889) (lf 12416458889)) (node (lf 1387172460461703204) (lf 1026915279751774252) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510256201) (lf 126450951569494) (lf 6510256201) (lf 6510256201)) (node (lf 3277077) (lf 747674510937079820) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 7114244107) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 1008908577555300404) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 134702523645972) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 7453205266386399789082) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 7453277323980437848090) (lf 1138821)) (node (lf 12953329823) (lf 1117015860944044039) (lf 12953329823) (lf 12953329823)) (node (lf 12819325087) (lf 1026937269984591924) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820014244) (lf 1103469879971020826) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 24740957921293) (lf 3375481) (lf 909828290939273254) (lf 24740957921293)) (node (lf 57727112241189) (lf 8412670146501176623132) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007486173379) (lf 9150620988537844842550) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911023) (lf 5460866824533992112136) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 136348770959400) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 105560230330408) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 8486484168583169130568) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 6124985642184786214924) (lf 2007261) (lf 2007261))) (node (node (lf 120409073885339) (lf 1035930178205564986) (lf 120409073885339) (lf 120409073885339)) (node (lf 100617327796375) (lf 864785693569187884) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867210) (lf 1117019159479009382) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244321) (lf 6125012668180596998164) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3490133) (lf 7453232291282698944544) (lf 872488965)) (node (lf 2885984291) (lf 136348770959466) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171377) (lf 123152416636980) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 1103490771094913056) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 85771235328007) (lf 909828291207708714) (lf 385041)) (node (lf 58827831861283) (lf 1026906484061798428) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436416069) (lf 981886980462428218) (lf 5436416069) (lf 5436416069)) (node (lf 811091) (lf 7305604282303086018568) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 1026915279751708683) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715651750) (lf 1117009263874179112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1035944469373567060) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635340) (lf 1026930675263766600) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 134699301863432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 6272640663966070390804) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 828755800930730020) (lf 13221666949)) (node (lf 55528357437477) (lf 8486276978811053899804) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235326147) (lf 900819986804178998) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738601) (lf 134702523793446) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695883) (lf 981870490002604060) (lf 1071965575314260038) (lf 1695883)) (node (lf 24741897609229) (lf 1116987273641295912) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107553867) (lf 8486457142587358347328) (lf 6107553867) (lf 6107553867)) (node (lf 958565) (lf 7010510420318724866056) (lf 958565) (lf 958565))) (node (node (lf 12282224791) (lf 119856096297012) (lf 12282224791) (lf 12282224791)) (node (lf 12953460881) (lf 125351439925288) (lf 12953460881) (lf 12953460881)) (node (lf 6376054855) (lf 1008926169741606998) (lf 6376054855) (lf 6376054855)) (node (lf 3195149) (lf 6272631652368769122316) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615890572) (lf 1035944469373550603) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 855787295844221082) (lf 9150611975841031946284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025212065) (lf 1103490769752735756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375413) (lf 6272631657866327261206) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152082650513412) (lf 3391851) (lf 1071957877390688292) (lf 9740205152082650513412)) (node (lf 56628540153895) (lf 9150404801462079504412) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111478853765) (lf 1026920777310191670) (lf 117111478853765) (lf 117111478853765)) (node (lf 893029) (lf 16443179088) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 105562444922920) (lf 1071967769371410506) (lf 3288604689)) (node (lf 97318390243469) (lf 1008906378532012072) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254454881517580) (lf 1116998268758081600) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2023655) (lf 101164197216264) (lf 2023655) (lf 2023655))) (node (node (lf 101165137297544) (lf 1008906381149601846) (lf 101165137297544) (lf 101165137297544)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 1549291054145634376) (lf 1008926170412744794) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3277079) (lf 765688909446594572) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 1008926172358901850) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 900825483422728244) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 1103492969312894996) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7453223280784909303834) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 7305658335394219212826) (lf 155653)) (node (lf 14966841503) (lf 119853881704459) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 1116998268757737524) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731139018789) (lf 1103469879702585366) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 900799099506311300) (lf 3162479) (lf 6494019617145101828134) (lf 900799099506311300)) (node (lf 88859811120685952419553286) (lf 864776897476165660) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026930679425286276) (lf 8412697182392592056374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 1103492972534120516) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 9060401192) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 864793387331960872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 8486457146985404858440) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264583272) (lf 882780299124572168) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 32437539397651) (lf 1116992772475125814) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437512784544503578646) (lf 8412535047308448284716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844703002650) (lf 9150621008329054142554) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244315) (lf 909828289194442764) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3490125) (lf 1071957876719599642) (lf 1204359)) (node (lf 15100813469) (lf 1035953267949748324) (lf 15100813469) (lf 15100813469)) (node (lf 35738356162593) (lf 123151745466420) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 134702523695130) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 7305766428382346068006) (lf 80999653353768227677749252)) (node (lf 57727649128485) (lf 1026906483659030556) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035941177349128326) (lf 8265042167208377647162) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1949872) (lf 6124985639985762959368) (lf 1949872) (lf 1949872))) (node (node (lf 14161207443) (lf 900814492534374444) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 1008916274136809512) (lf 7449600047) (lf 7449600047)) (node (lf 6510223377) (lf 1008916274808094792) (lf 6510223377) (lf 6510223377)) (node (lf 134156258083004) (lf 7231790286609372577804) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8043492070650799079562) (lf 1008911878707740736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 8265042159511796252716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 1103466580228128776) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 7453178241490100633620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 87967910199328) (lf 2483200005)) (node (lf 12013838499) (lf 900805692213231644) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 126450951569460) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1071983720075411622) (lf 1103475378200330276) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385055) (lf 85770966990876) (lf 909820588586516522) (lf 385055)) (node (lf 102816082665643) (lf 94561490010152) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047094345) (lf 9150593969139103825978) (lf 7047094345) (lf 7047094345)) (node (lf 2007267) (lf 6125057697579801018376) (lf 2007267) (lf 2007267))) (node (node (lf 14295408773) (lf 94567328989228) (lf 14295408773) (lf 14295408773)) (node (lf 35737416572945) (lf 7114244136) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704818709) (lf 9150566961834990714964) (lf 5704818709) (lf 5704818709)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 109960491778120) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751532957843482) (lf 94565114232876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321423) (lf 666609718919331852) (lf 15101321423) (lf 15101321423)) (node (lf 3375405) (lf 909828289731313684) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3424613) (lf 765702103586127908) (lf 188423)) (node (lf 88255274378863047984037892) (lf 85767678754844) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235375299) (lf 900819988146356278) (lf 15235375299) (lf 15235375299)) (node (lf 59930564976683) (lf 134702523826218) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695903) (lf 1035913685531148316) (lf 1071978769453793374) (lf 1695903)) (node (lf 59926672416781) (lf 116553870114856) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385788735498) (lf 105560230510656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007253) (lf 8781397851398063046664) (lf 2007253) (lf 2007253))) (node (node (lf 12416376981) (lf 126450682724363) (lf 12416376981) (lf 12416376981)) (node (lf 3959873587) (lf 819749693805723692) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1026943867054456918) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 738667311682322444) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 119856096297046) (lf 6375612447) (lf 6375612447)) (node (lf 12685107373) (lf 100061329932340) (lf 12685107373) (lf 12685107373)) (node (lf 15101296800) (lf 1103512759985618956) (lf 15101296800) (lf 15101296800)) (node (lf 3522869) (lf 101165136936982) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 828755800259641370) (lf 286731)) (node (lf 10625612834976808796176) (lf 1026943869403299936) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372703) (lf 1008916274136809524) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678076771388835266596) (lf 134702523662358) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 352267) (lf 3342703) (lf 765703203097755686) (lf 352267)) (node (lf 819750800901554310) (lf 8265042150715703230492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648378493358686254) (lf 1103503967784779846) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 792721505079361672) (lf 123154631229480) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8707709974640019669132) (lf 1026922976333217832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 1008916274136924232) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 909801898499457032) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85231410240267290920763402) (lf 102263910219834) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091751) (lf 8412553061706957799468) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350227) (lf 9150612004428334268512) (lf 122610379350227) (lf 122610379350227)) (node (lf 3375389) (lf 855760900383555596) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3244369) (lf 6272631663363885400096) (lf 1335435)) (node (lf 12953329809) (lf 126450951569419) (lf 12953329809) (lf 12953329809)) (node (lf 175926222913568) (lf 136347495612468) (lf 175926222913568) (lf 175926222913568)) (node (lf 65427854647335) (lf 134700510019610) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 8781559997477323096102) (lf 6346382602072256233604)) (node (lf 10920940892388331929636) (lf 981870487788011548) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 40136939708425) (lf 8412670162993851039802) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007735) (lf 5903633718300100444168) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 954857688331354156) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 1117002666804314152) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 9150611991234194735176) (lf 6107603027) (lf 6107603027)) (node (lf 16040845503) (lf 8191020978444014092300) (lf 16040845503) (lf 16040845503))) (node (node (lf 1286173) (lf 1035933476740448320) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 9150485875051465343020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 1103473177297993736) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 828750302298767380) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 828753601907441700) (lf 10000343173)) (node (lf 15235080355) (lf 85769020833820) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 8264979114614571089974) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1103489671851704356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 85771235524636) (lf 891817192172601406) (lf 1187979)) (node (lf 783720904639398026) (lf 954857684640038952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 110514274869385) (lf 9150620990736868098106) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 7453223270889304653832) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 109960223064116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11215908654132681310224) (lf 1035947767908483112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330671253) (lf 9150593983432754987092) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 6125039685380314759180) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 116557561380948) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399648923) (lf 9150566939844758159404) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008928926708908190) (lf 1103472078054785036) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506477) (lf 891794097059708948) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1237127) (lf 3359079) (lf 792723701350400036) (lf 1237127)) (node (lf 125355869642914) (lf 85769020932124) (lf 125355869642914) (lf 125355869642914)) (node (lf 55531042054213) (lf 8265096208204882935862) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261412394) (lf 1103512761998884906) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1140957193) (lf 94560953106443) (lf 891820485338775620) (lf 1140957193)) (node (lf 11068532857727317475340) (lf 125351036878888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981897982089117834) (lf 8412724209487914467392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 7453250292487068925960) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805747849) (lf 9329000500) (lf 10805747849) (lf 10805747849)) (node (lf 12550824099) (lf 954857684640104492) (lf 12550824099) (lf 12550824099)) (node (lf 6510272585) (lf 1035953265466703958) (lf 6510272585) (lf 6510272585)) (node (lf 3326223) (lf 7010510422517748121612) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 125353654517846) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 1116992771199516724) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 1103472078591655956) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 828750302701420570) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 7453250302382673575962) (lf 548899)) (node (lf 10805829789) (lf 123154362876000) (lf 10805829789) (lf 10805829789)) (node (lf 105015911309471) (lf 116554004594740) (lf 105015911309471) (lf 105015911309471)) (node (lf 1099008066820260004) (lf 134700241387542) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1400971) (lf 3424627) (lf 855785095410728998) (lf 1400971)) (node (lf 8486322024707295297670) (lf 9150485866255372320796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 1026920777712959542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958095) (lf 999910175803162698) (lf 1958095) (lf 1958095))) (node (node (lf 1812127763) (lf 126452897726504) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 900825483422728232) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1117002666804428872) (lf 13893198023) (lf 13893198023)) (node (lf 1007725) (lf 5682263784414951669772) (lf 1007725) (lf 1007725))) (node (node (lf 102815008792731) (lf 1026922976333217803) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669463) (lf 864785692227010604) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 1035953265735155812) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 5682272796012252938260) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3375445) (lf 6272640670563140157472) (lf 1597603)) (node (lf 8265006124671624773776) (lf 1117019160754192486) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691389105) (lf 1117012562409111604) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 134702523744288) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907278172292) (lf 3506557) (lf 7453277332776530870314) (lf 774704907278172292)) (node (lf 32438613270563) (lf 1008892085552283676) (lf 32438613270563) (lf 32438613270563)) (node (lf 7047028807) (lf 1026922976333447226) (lf 7047028807) (lf 7047028807)) (node (lf 1007715) (lf 6125012661583527231496) (lf 1007715) (lf 1007715))) (node (node (lf 46731190509573) (lf 1008900883591462956) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226791) (lf 1026937269984591912) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 981901273039814740) (lf 14698586323) (lf 14698586323)) (node (lf 15973728446) (lf 6051207673089068548108) (lf 15973728446) (lf 15973728446))) (node (node (lf 18143888187405) (lf 109960223178824) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 8412670155297269645356) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 891787500862357512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 6125057704176870785044) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 8191102056431446442020) (lf 11074117765)) (node (lf 1351717) (lf 7822194192156302082076) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 7822284278442500816950) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 1103503965503078436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 954848892238331932) (lf 108863999836230) (lf 1695889)) (node (lf 1417261) (lf 1026915279751708712) (lf 1417261) (lf 1417261)) (node (lf 13490503816) (lf 954868679890862144) (lf 13490503816) (lf 13490503816)) (node (lf 1728691) (lf 6272640657369000624136) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 9060401204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 1035951066443415592) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 1035944469642133588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 7305631306099873546252) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 1008922871206674443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911211163) (lf 9150593961442522431532) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1103475376589717516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 6051225692985136201750) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061023700435124228) (lf 3228009) (lf 101166076264484) (lf 9740061023700435124228)) (node (lf 125355869642884) (lf 8264961085922410414108) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907571876035) (lf 9150539923744552026166) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742821) (lf 134703329247300) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731785) (lf 100059182333963) (lf 108858631127110) (lf 2214731785)) (node (lf 103915460059301) (lf 900819985864507432) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436383245) (lf 1026926275271098432) (lf 5436383245) (lf 5436383245)) (node (lf 2040055) (lf 7453277314084833198088) (lf 2040055) (lf 2040055))) (node (node (lf 828750302433935496) (lf 954863185889493046) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1387172460461703188) (lf 1035922479140732972) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120967253) (lf 1117019159478976598) (lf 8120967253) (lf 8120967253)) (node (lf 3162391) (lf 828755799320117260) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 9329000534) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244527) (lf 1026922976333217844) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 1103486372243030036) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 6125057707475405668378) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 855785094605422618) (lf 1204357)) (node (lf 15100813471) (lf 1117015861950873696) (lf 15100813471) (lf 15100813471)) (node (lf 12819292335) (lf 1035944469373550644) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 1103472078994309146) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 3408249) (lf 101166210482214) (lf 3020038157)) (node (lf 26940786663433) (lf 8486457122796149047324) (lf 26940786663433) (lf 26940786663433)) (node (lf 927851487757353094) (lf 1116992771199942710) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040960177) (lf 6272523563778688778248) (lf 16040960177) (lf 16040960177))) (node (node (lf 12013707411) (lf 94567328546860) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 1116998268757737512) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 981894677043822664) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 6272559594774731063308) (lf 2007229) (lf 2007229))) (node (node (lf 102815008776339) (lf 102263910383674) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 134700912828448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277089) (lf 6272586620770541846548) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 747685504442744864) (lf 1409359877)) (node (lf 6644080675) (lf 774704900767809564) (lf 6644080675) (lf 6644080675)) (node (lf 106115557171361) (lf 1117015860944044084) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 1103492970118201376) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 100064886702087) (lf 101166479114282) (lf 647185)) (node (lf 90067113590792198824411146) (lf 9150611967044938924060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 9150566947541339553850) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 6051252706886319079432) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 1026915282369413164) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 119852807929896) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 116555346788436) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 1279038238836817932) (lf 1026930675532202056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 981879282807259180) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 1103503963624030216) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244331) (lf 6494001592850987663380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 7010528450110397169700) (lf 13221798021)) (node (lf 55528894308389) (lf 774704904928591900) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 8043681236124437119030) (lf 13624729795) (lf 13624729795)) (node (lf 57731139051561) (lf 1103490771497566246) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302663) (lf 1008892087498440732) (lf 111063023091786) (lf 1302663)) (node (lf 59926403964965) (lf 100059182432296) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181295691) (lf 954868681233039424) (lf 7181295691) (lf 7181295691)) (node (lf 958549) (lf 7453232278088559411208) (lf 958549) (lf 958549))) (node (node (lf 100615985488019) (lf 123154362794036) (lf 100615985488019) (lf 100615985488019)) (node (lf 864788446912544912) (lf 1117018059967332392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986733143) (lf 1026940568519524438) (lf 7986733143) (lf 7986733143)) (node (lf 3244301) (lf 828752500785184780) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1035944471856726100) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 9150620983040286703660) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101313244) (lf 1103492968776024076) (lf 15101313244) (lf 15101313244)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152083120300038) (lf 3441003) (lf 7453340379872779288612) (lf 9740205152083120300038)) (node (lf 56628540203047) (lf 7379535384781250838556) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 1035927976699150390) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693613) (lf 134705074077790) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 109960223064104) (lf 122052770775120) (lf 5436088337)) (node (lf 130304007577765) (lf 1026920777309929512) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495254455284170764) (lf 954873077937373256) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 2023607) (lf 101164197412872) (lf 2023607) (lf 2023607))) (node (node (lf 101165808402568) (lf 1008906381418037302) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638307680295) (lf 7379517379178834346028) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7010555458514021908492) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 1008926172627337306) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 954868679756480564) (lf 34638576148511) (lf 34638576148511)) (node (lf 1035953273856082082) (lf 134700107169812) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309887) (lf 6272640667264605274138) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 7453232287984164061210) (lf 286725)) (node (lf 8191210140627843104918) (lf 119856096428122) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405471) (lf 954873077803057204) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076773038304280644) (lf 1103472078725873686) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3244399) (lf 828755801064947750) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 9150449837458353291292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 981884781439172662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 134703328395332) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 9328836648) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488486564) (lf 900822184887795752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 954873079279550536) (lf 7449747535) (lf 7449747535)) (node (lf 16712122612) (lf 882780300735184904) (lf 16712122612) (lf 16712122612))) (node (node (lf 50031738724379) (lf 900822189115768890) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512780695877238806) (lf 819749697295401004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844702937114) (lf 1117012562409242714) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 101164465651724) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3539277) (lf 7305766421785276301338) (lf 1335431)) (node (lf 106113677893777) (lf 125351439925259) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028272) (lf 125351037157428) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 1103486372645683226) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 86321394720901) (lf 3187075) (lf 7453340380972290916390) (lf 86321394720901)) (node (lf 57727112224777) (lf 1035913683047989276) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 8412616119798322495546) (lf 1646665) (lf 1646665)) (node (lf 1933488) (lf 6493920521460625080328) (lf 1933488) (lf 1933488))) (node (node (lf 12013756563) (lf 900814492802809900) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 1026930672914726952) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 9150593976835685220424) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577847519) (lf 7305577262904345001996) (lf 16577847519) (lf 16577847519))) (node (node (lf 8043618172539944263818) (lf 1008911876090232843) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925158) (lf 8412616112101741101100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 1103469878763061256) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 6051252713483388846100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 999887085186564128) (lf 4630683653)) (node (lf 15235063971) (lf 85767678656540) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305052832) (lf 1117019159478976564) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108012517094375590) (lf 134702523777060) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647199) (lf 85771235426332) (lf 8191264189316566958122) (lf 647199)) (node (lf 102815948431523) (lf 819749693805658152) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436416009) (lf 8486529196882861523002) (lf 5436416009) (lf 5436416009)) (node (lf 2007251) (lf 6493992579054663139336) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 1116987274916986924) (lf 117108525670533) (lf 117108525670533)) (node (lf 91880723694654925561987088) (lf 136347495612456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 8412724220483030745172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 1117002667811340360) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104749883086422042) (lf 1116987273641639980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321375) (lf 1103464381473275916) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 101165002719252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3457381) (lf 828759099465662500) (lf 319495)) (node (lf 125905692565667) (lf 1008892084880834588) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1103489672254357546) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 85771235967004) (lf 130854232637544) (lf 1695919)) (node (lf 59926403915789) (lf 5771788328) (lf 59926403915789) (lf 59926403915789)) (node (lf 113263322349706) (lf 1116998268757917760) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023543) (lf 6494019600652427411464) (lf 2023543) (lf 2023543))) (node (node (lf 10805764233) (lf 126453166161972) (lf 10805764233) (lf 10805764233)) (node (lf 12550856883) (lf 837764092583641132) (lf 12550856883) (lf 12550856883)) (node (lf 6510272597) (lf 1035951066443415638) (lf 6510272597) (lf 6510272597)) (node (lf 3244303) (lf 6272640659568023879692) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 123154362794070) (lf 2080595991) (lf 2080595991)) (node (lf 12685107357) (lf 1008906378532012084) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 1103464382010146836) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 6051252716781923729434) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7010528444612839030810) (lf 548875)) (node (lf 10625756950164884652048) (lf 1026943867054456843) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953575607) (lf 1026930672914726964) (lf 12953575607) (lf 12953575607)) (node (lf 107598678076773038304034852) (lf 1103486372377247766) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 614411) (lf 3482023) (lf 828759099599880230) (lf 614411)) (node (lf 1035923583015338118) (lf 8412616103305648078876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 1008906379203444790) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958119) (lf 134703462809670) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 125351036780551) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 1035930175722176552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1026930672914841672) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 74773770665992) (lf 1007723) (lf 1007723))) (node (node (lf 85232590831888008332066826) (lf 981886982677020730) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091735) (lf 837764095804915756) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 1035951066711900256) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391773) (lf 909804097522712588) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3260753) (lf 828752502127362080) (lf 1597579)) (node (lf 15100813457) (lf 126453166194790) (lf 15100813457) (lf 15100813457)) (node (lf 106115691421881) (lf 1008926169741606964) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563847118798918) (lf 1103472079396962336) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 702640716170477700) (lf 3416479) (lf 91266445082662) (lf 702640716170477700)) (node (lf 10920940892388331913224) (lf 9150566931048665137180) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5436416071) (lf 954865382698156090) (lf 5436416071) (lf 5436416071)) (node (lf 974947) (lf 6272568599774962565128) (lf 974947) (lf 974947))) (node (node (lf 29139004465171) (lf 94567328825388) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 116554004594728) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1035937872572366920) (lf 6107619411) (lf 6107619411)) (node (lf 16510730462) (lf 666609717644263436) (lf 16510730462) (lf 16510730462))) (node (node (lf 18143888236565) (lf 1116998270033264704) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 954857684774584364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1103475376321282056) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 7010483405318030360596) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 7010510435711887654948) (lf 11074084997)) (node (lf 12013887651) (lf 1116978477548240924) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 8412553067204515938358) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 1103490771363348516) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 819740903416971292) (lf 909834889216999492) (lf 1187975)) (node (lf 837765199746654346) (lf 94563771711528) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13490503876) (lf 1116994970223198266) (lf 13490503876) (lf 13490503876)) (node (lf 2023603) (lf 738665111048454152) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044682629126) (lf 109960491499572) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751783085) (lf 119853881704488) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364932) (lf 8486529211176512684116) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211529) (lf 6272613637970259607564) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 981901276328181844) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399583387) (lf 8412724198492798189612) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 738667312957390860) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 909808493958610964) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3408231) (lf 882806693040783396) (lf 1368199)) (node (lf 1026915284114751620) (lf 1116978477548339228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6778691653) (lf 8412670160794827784246) (lf 6778691653) (lf 6778691653)) (node (lf 109412288167125515646877738) (lf 134701986414640) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731789) (lf 94567328481320) (lf 107759119499332) (lf 2214731789)) (node (lf 11068532859376786243596) (lf 126450682724392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436432453) (lf 1008911876761583680) (lf 5436432453) (lf 5436432453)) (node (lf 7986798679) (lf 828759097586614280) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458901) (lf 136348770959412) (lf 12416458901) (lf 12416458901)) (node (lf 12550824083) (lf 94563771777068) (lf 12550824083) (lf 12550824083)) (node (lf 8120967255) (lf 125351439925334) (lf 8120967255) (lf 8120967255)) (node (lf 3178773) (lf 7305658327697637818380) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 126450683002891) (lf 6375596055) (lf 6375596055)) (node (lf 864795044787617948) (lf 900822184887795764) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181459523) (lf 1103473178103300116) (lf 7181459523) (lf 7181459523)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 765696604417376282) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 123152416636939) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325111) (lf 981901273039798324) (lf 12819325111) (lf 12819325111)) (node (lf 1099004218327990436) (lf 1103503964563554326) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 3473779) (lf 882806693175001126) (lf 1663115)) (node (lf 26940786663461) (lf 954848888681562140) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007083520195) (lf 9150611981338590085174) (lf 127007083520195) (lf 127007083520195)) (node (lf 1958063) (lf 134705073340496) (lf 1958063) (lf 1958063))) (node (node (lf 3422773267) (lf 126453166161960) (lf 3422773267) (lf 3422773267)) (node (lf 4228259887) (lf 1026926274868150312) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 8265123239698251857992) (lf 14966972619) (lf 14966972619)) (node (lf 208915397509228) (lf 5903624713299868942348) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 120407194837147) (lf 1026922978950807610) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 8412580083304722071596) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 6051207677487115059220) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 828753601639006240) (lf 7158066364012550996100)) (node (lf 1335331) (lf 136347495776263) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 1026943867054456884) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 1103486373048336416) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139275) (lf 3539325) (lf 792726999885283370) (lf 139275)) (node (lf 58827831877675) (lf 9150593952646429409308) (lf 58827831877675) (lf 58827831877675)) (node (lf 4899528713) (lf 102261695627322) (lf 4899528713) (lf 4899528713)) (node (lf 1007699) (lf 6272586614173472079880) (lf 1007699) (lf 1007699))) (node (node (lf 46732801187861) (lf 1008900880973791243) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 1035944469373550632) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1008922871206690900) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 6272568601973985820684) (lf 3162371) (lf 3162371))) (node (node (lf 10477894764999764770828) (lf 981894679258415176) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711688377) (lf 8486457131592242069548) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 1103490769484300296) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522857) (lf 6493992585651732906004) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 747687705076613156) (lf 13221601413)) (node (lf 29140078338083) (lf 774704903586414620) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 864791191127326774) (lf 13624713411) (lf 13624713411)) (node (lf 57731273269289) (lf 134701181108260) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302667) (lf 85770967367708) (lf 999907981276201030) (lf 1302667)) (node (lf 26941055131685) (lf 1035922479140667432) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490487432) (lf 8265096213702441074752) (lf 13490487432) (lf 13490487432)) (node (lf 1108019663920054450) (lf 6494001586253917896712) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671546515) (lf 9328836660) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 1117015860944044072) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653250196) (lf 9150621005030519259220) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326217) (lf 7453205258689818394636) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 1008922874092453972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 8486529189186280128556) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510223393) (lf 134702523580428) (lf 6510223393) (lf 6510223393)) (node (lf 3309873) (lf 6272586621870053474326) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 999900283352629284) (lf 9740205138888510980100)) (node (lf 30239321546787) (lf 8412535038512355262492) (lf 30239321546787) (lf 30239321546787)) (node (lf 125908377182403) (lf 981884780365398070) (lf 125908377182403) (lf 125908377182403)) (node (lf 893035) (lf 134703463465030) (lf 893035) (lf 893035))) (node (node (lf 3288473609) (lf 100064886702120) (lf 111057654382666) (lf 3288473609)) (node (lf 95119232770189) (lf 954863182198259752) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495254455284219972) (lf 9150611986836148224064) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16712130791) (lf 792708308187611144) (lf 16712130791) (lf 16712130791))) (node (node (lf 87970997764232) (lf 100064886964278) (lf 87970997764232) (lf 87970997764232)) (node (lf 11363716796102272647188) (lf 94565113954348) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120868937) (lf 136347495776342) (lf 8120868937) (lf 8120868937)) (node (lf 3211543) (lf 7010528436916257636364) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 136348502523990) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244511) (lf 102261695397940) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789603) (lf 1103489670777962516) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 6272631660065350516762) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 891813891624452122) (lf 1335429)) (node (lf 123708011454623) (lf 1117015860944044043) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819292319) (lf 116555346772020) (lf 12819292319) (lf 12819292319)) (node (lf 57731273482279) (lf 1103473178505953306) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1946263557) (lf 3424633) (lf 999900283486847014) (lf 1946263557)) (node (lf 57727649128487) (lf 954848890023739420) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 7822320309438543102010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1949932) (lf 7010393326728413020168) (lf 1949932) (lf 1949932))) (node (node (lf 14161191059) (lf 819749699509993516) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 954873077803057192) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 9150566955237920948296) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 6493920523659648335884) (lf 1941725) (lf 1941725))) (node (node (lf 120409073901723) (lf 1116994971498381370) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 7822320301741961707564) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253801626) (lf 1103458883646619656) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326241) (lf 828747003763834900) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 747685506053357600) (lf 2483101701)) (node (lf 2886000675) (lf 85765396955164) (lf 2886000675) (lf 2886000675)) (node (lf 106115557105825) (lf 1035953265466703924) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805189808295) (lf 134700912476192) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253963) (lf 123154362793995) (lf 7453340383171314171946) (lf 253963)) (node (lf 90068884478223274941366282) (lf 1035913683316555804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028805) (lf 8412724206189379584058) (lf 7047028805) (lf 7047028805)) (node (lf 679987) (lf 6125039683181291503624) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 1035922479140667403) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 123151745466408) (lf 35737416622121) (lf 35737416622121)) (node (lf 981901281160872082) (lf 1117009263874195540) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260675) (lf 6493947545257412608012) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305586188) (lf 1035937874518523976) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 32439015923739) (lf 1008900880974135340) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195727) (lf 134699302060040) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 828753600833699860) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7453250307880231714852) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 9150359765465805717532) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161600707) (lf 8265042165009354391606) (lf 14161600707) (lf 14161600707)) (node (lf 66527500509225) (lf 1103503965637296166) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433735) (lf 1008892087766876188) (lf 111063023288394) (lf 1433735)) (node (lf 59926403964941) (lf 102258474123304) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107521091) (lf 9150539929242110165056) (lf 6107521091) (lf 6107521091)) (node (lf 958517) (lf 747672310303211528) (lf 958517) (lf 958517))) (node (node (lf 819742003734659206) (lf 123154631229492) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466419) (lf 126450951569448) (lf 1466419) (lf 1466419)) (node (lf 6376054807) (lf 1035947767908483158) (lf 6376054807) (lf 6376054807)) (node (lf 3260685) (lf 7010501415318493364236) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 116555346771979) (lf 2214846491) (lf 2214846491)) (node (lf 846779546229620890) (lf 1116987273641803820) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709958095008) (lf 134699570298892) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424565) (lf 7010510428015306260502) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9731907717) (lf 3457387) (lf 882795693897973796) (lf 9731907717)) (node (lf 88858040197222780681601030) (lf 9150422815860589019164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377182341) (lf 100062672371766) (lf 125908377182341) (lf 125908377182341)) (node (lf 892973) (lf 16443179112) (lf 892973) (lf 892973))) (node (node (lf 5436219409) (lf 109955994943499) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 1035927976698888232) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 8043735289215570313288) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 7305766411889671651336) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808386184) (lf 1035927979182309430) (lf 101165808386184) (lf 101165808386184)) (node (lf 34638307581975) (lf 7822239236948668891180) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 8486529214475047567450) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7453277316283856453644) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 1026940571136852058) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 1008911876090232884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 1103503964429336596) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 6494001596149522546714) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p40149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc40e4781914e1e0292fc111029949760198488a4b7046c01b525984ba444a92bc1f501d1495601a8488a4a70904138525182b204aa912c24104dd1eee3dd82c0a22f025488b476980d6013c04245818b024462065c76901951de60b583ae8ee722243b9476780c6032c031876711321de4912814ca49f02348ec524d901e1d32925c783102147068e080caa4930c6c8ca52479052149a40dc8a91035491604a832701d11d8e03180cb0ec6229c3a68079000e465a921c35901d1471606591c5029d4906082923e89db025c276523f80de0ca4074523d80fa4774109523783d2022c91b522b80c648aa91dc10b0bc948e61bf91a4a46f04541bf91d8a46b1bcc88c476b81961dac919c85711161a32917c50100c61144917523180c648be2598490a45b48b406544e9812e1464274522d8ece476c03c522b801201da3b6c76d019548a6031814ea44f199c272522586f60a32911c5d522451cf6031873ca4431d8c0655197a32e0a0290ad2150195224e45788930d81487e0318299007e01d290ec357088d486e8ed87d4a43310941a652178baa149a8d2c0632392215c3d7827f0022001c8d251c980c61d543be91c8a383470414252158ed21fee44487faa357032c8d58212a427471c3c251af802e032c8d7873a8f83215c3e051b3812a46ca40cc7ff1031484642b87888ecb1d9406551b1877a032c8d8818ca247032c29391230ec5483e196869ea41b04141ae520ba3ba0832904c357061546ee12091baa40f018c07680a500ee476c3ae5205822a053215ec3bd0579480e29785b50b094636037918ca403023415e51ff868210b23f7c8af0fdd47f68e3879a8ec31f0442b8760a3f7041417d835ca39b024408282fb239947e611885e4a3ef227c40251f586520a328f9c70523e31c5c44e88af11591ed644787b4a3df0584222518d865246323f6c6ed0e0a0e0c14f84268e971d2c3f6489f9142227a8f6c76b019547ae36f836306e947a61158446a3cf0d8c1b951e58bd2478e32691128ee31dc4454874ea3c314b488c474582021d128ebc6df06c6475a3ddc0cb235e1eea3dcc8a70f71477e44c87aaa3bb1e6c8edc8990ea1476603280cb238a05528ebc37322e60f0a8eac8b90fd9474e04b84e8a3a31b7c1b991810e0902c604880b08fa71eec3e983488eb722a43ad5193a3260d2288cc6c10e2e4464448519b8d82466c43051cd80aa02b28e1c8a90f7547068e187aa8f4f019c8e647458122012c05647398f4e1ebc39c87450e9a205c8e048138ece032a39ec0cb0ec61d9c39c873d0e9a204c8e0d1c100f1473e44c8812a39b08fc14051cb88a2159424a51c980ea00140a647d391521f4a3a0c7410195471e44c8778a38b1de48e1c8990ecd1d063a087688faf1d143eb51c1801212423bac8a70ee946fe032803f01ea46f603a9191819646443a651bb866a01bc1c6828c8f0f22243c3477b84ba35923a0c7410ef605328dcc091015d46868d087a6a36f079c0a651b5914e1e9a3c1c8a90f0546ce12182d2901f229c40751b18f0646be4548764a35b1e5c10751aba3221e5a0d3c093034d46a6068835ca34f1dec44487aca34b053403a91a38eea4686453874ca33f1e648cec8a90ee1466e45c889084eb025413a5131812e44c28ccc7450f5d21ee457887aa32f1ebc06587450ed509d619882ce84db09b400f82748357024c0d55195847e09fa0d5c1210355464e06587d12323229c3b1518f80de0cd48c6c2410519462e038845509414626010803504d522ae4558716a30f024c0d547eb8d1e1cc23a4c7490fd545ce8b987eca30b092c12686d6a3071bd437083b70e15460644e87dd915e1f723a3c89f0e8e2014213517f8df21c2637083b50e11216e38b85d910b622b28bec247006d1d2e3a5880108511f9e45c87e6a2f71c7c34f485b915e216a8bcc20b085145de110814303a945d62b78bc08fbf1f7c2148747100945ce45c87daa2e30dd489ac717226a1f7a44ac8950d8121163c88837914220da3c6c84511721e328b7c6f50e6145b6425885f0fe945ae45c8844a2d3042c1ae47078dc21c1a8b3c3db07ba0db416645fd8bfa1b5a8b2c79122c722843ef516186b60d4c07445fd806200cc2fe515f84a20ccc166515d87d61c928adc3310595456619782cca2af00740198482a2ab0f6c1ef9153812a090c19882cc85eb090c17a82caa2a310241ed514f812e145422e84eca29b450478784b51e11452e1a487a7114e1f428a4c3e507bd451e06880d50b99451628d82030b99450e1f48724a28313142578f0a893b01c424e4001801200140008503095e1584247814f227f205489ec8890ef544ee06d80e1006d44e636d860f226f1c5c4329135914222c2123c245048e1b5a899c0710a2a1272898c51709d944be34f86a7065a44b628f80e8a257047c29f512983f21732386c6f70e19213e453884ea24f1b8437a870aa24b01ac0848084a247229c41451218e2e109c45688af1005447e38884e30cee44762c1911b8e2e211488cc8b91155445e19982cea22b1c4433b84e30cd9444e36c87050c122274431c8af10c54446174910f8e2e1f2c44788b2a21b1c442718588a21718f4881510982520692883c5370a7200da882c71306ca0fcc1e0510384920cbc14a51018e2216d42978582a1ff43fc62d857918f143fe2b7857118bd) (ReplayFast.packedGroup 6 0x10941ff52f98dc609c297bc04101ee0aa42618078a5eb16b40ed52f3808212b424892f1a49a01da977c0930b8a1704074802503494bb60fd812103454bae2cb9108a54f0294953820ea5d310940f1920aa5cf07b41bf814ca5cb046c0f981c10345485e18d823f242d4b8e0d181a70252166a970c74d00f14b7e02b80b0a5bb1a7439246338c6618e436b52db8e421a7a96cc29924914b5e2d78724a5ab1bf4397445f88c2117c36b51b1811a0c748d847bb811a0c741de87baa40b4684140485586fe48148d3827e8b7b21542de52d388b6120a21fc43f0e494b4634a872ea59f0cac085843906b94b3611c921f234209fa965cfb305d14b26282885ea58f01b410080e8a58b10d41ae52c3898e01dc960c757257f20cc29352bd80a602c295dc201065610d41c78420a5730cb41ae525780da495a95bc57d03214ad61028420a567014c8dc52af820a015495752b187da1a0c1864407880e03a2957c2fb01614ab6102912ca55704640af52a98c3a127a953c75b0f314a96140801509214a8e28d84a4a5430c543128688a25b0ce4896529fa3ba083a94ec4552537146c24e529986c60f0294bc82309f54a56295925ea5270dcc948c7dd1006109a947c5d7041d4a360a78303a27a1cfa180c30306021c92945d1d511554a2622a849ca50f115424152858dc21c92941c7210d4d47f62e9855f041e47f40a7514b862a18948a58280a50315940aa51ad90be46b293fc545027149f60d68148a47b48f421047738ee61cfa93dc455094949e63eb834ca4ef0efc88c52758c3a1292939c055237149c68ed8078a4df147422a849ea4bf1d0c3ed523d86721cba91bc44d092148c602591b8a4530ce4184c51d01d10c1618487210609489e89b860ca44345ac2c152198776108c210448788aa121a90bc0a50ec20afa903c717101210a20e5c1cb039a1c9222dc45b08b21b5a8ebc075234646da057c055015d472e3f387da8fa70c4c16b823b0fa60afa3d2c2630f4a1ef28e0c053039202ba1d6d2490f5a44f48db43a5874a1b3c1d6476780de1d9a2dcc1f10b7146fe289868ca32f018c91e514180ce465a45cc06723811ce60348738916f07848df47ab80ce1eaa15ec08d057922d6282921691670c5c90c48af811e489a456c321246d22a628591ca914f022490348a183c2497a44cc1e1245122562819230911f1c4c8eb488d80b209aa445c4c7228101e6031807880eb018c03a407b80c601ea03bc06300ed01f6031807c8ce31c3c338466d8e1e19b2337c70f0cdd19ae387866a8cd31c3c334458b8e22162a2c3c7110b0d160e38885828c171b6c305460d8db618320c6c08b031909fe033827e857f023415f418f8116063a0c8c08b032112460348490814b0224052448f80d2123a24ac0690929124e03484928507019c141428780ce0a1a140c06705010a16033828482ab01940aa414f80ca053a0a8c06502a1054e0328152829b01940a643778dbe0dda1bac6df06e90de636f83788a8f1b742a343738dbe0dca160c08d0581139604784e48e0b1b6438243c18e260f022c4c7110b1116163888584878f1c4c1e343c58e260f121e1c7130785183e36d860e8c0f1b6c30346098db61822444c8a1112921964508864910b22bc45647c7915e1f1a3c7c8af0f1d21d644c88749083226442047a591321e9242fc8a724411cde45387369017229c4424809901620223fbc80b0fed1f9640587e48f9f202c3e747b790161eda3cac80b0f29217642f885c9097217c425483b90be20ea412c85f10491e4e42f879290ff223c43f4871911e21c2411c88f1045219e44788668e8722e43a14879917221e2436c8b910d91ffe3ff888c90b31ffc42c48338ffe20ca42bc857111521de42b887690ab222442a48439112210a3cec8890f391cee454873a8f4722a43d14717916e1c5a458c8b50e2d22b64568716912f22cc38b489191621c5a360c8970d811d0e44886c0802f1d0c00b473f8e7e005a39dc73b002d1cde39b8016a41703d4031920aa4db0ef40f4831d07fd49260339248a36f045403291b6a2ef16bc8bb51f580de47d28f3c6df23cd480e3889202a2bf02548af5159812a45628adc09522b51c36370870c85eb025417a40b5812202d230ac6e30c29442e037910a851b01bc14644e7812e139a275c09709d50a560378294852301bc148428f80de0a3a149c06f05250b4e04a82d28597025416542cd812a0b32167c095059d0b4604a82d08aa31b942a8449f80e2127a0afc06d02bd02b604880ac8167024405946138dc6184a30dc6e30c35185e37186168c331b8c30c45578dca155a2a9c6e50aa5153e372854e8aab1b942aa408580d60212385c6e10e1544260499108834b024c0d241a38126068a0d4c0930351128603884a0894701c4251526b8dee1c1a899c45d226549a60279124a20701bc881520ba41601d291ec5d7098e48f2933c2ed1f671f843e5c88f0f951d463a888990faa48620e9c3e9060d07460e9872303a13d5e7ab81b1035e3ca27abcf5703663eca932c297069148160f4806706fe481290ac425069502be0488103015d16e62dc81550efa1ff420045b98b7248542005263836206cc81d816f1f85129603884a4a4c3471c3fc521187ca0f723fec8570ff91ebe90887aea32b1c8c22147ab864207a41de919508021eac44c87f8903b)) (q (ReplayFast.packedGroup 6 0xdfc84553c18bd60adc271866ea77f1f9441e53bd9e7a0b848054ff9812202540498f391fee0b647fc53bb8a6a16829dcc3eb0122024c9dac22303ad3fd61f58091012a024c182830d08821c7c0eb4fd59fea3f5448d896f04b2223a7facfd5130a036401680931fea0a3448d8fd304b225ba7fac2d5003600b41354fd5930a036400d802d128e0fa49dc828d123625bc7ea82710d0a48249da4fd581220254049830d0d0a28ac12e8fd39fea0dfc7ea4eab86fe3aac14c8fd49f2b3fa41bf8f951fa606d479953b987d2024404a891b12de223c12a825d061a1a1451553b781ae00ac0af501d830e4072945c6df12dd3fa604880931fd23e6c0da8f3a9c431c4c04a8093078e388494553b587d2024400d8095005a450c9d9d2f906194ec6341830a8fe719e415b83c70cd621fc3f94feb912e219c3034f9d812202540498f3d1fd606d47ce53af90fe19aa981c50926054eb618693ab803600b41385395a63e19aa9c6d3ab0e094826391871f012202549044fef830e281a7d7c71311093d4e389938c9e8702440498f43272a3ebc0d98f529e873d0c7f74fa18fca3e829d5c74911494ea6015801b02914e9e3fb83c2a74b19e44c153a386c645c29d0c02b00361b940a4539f939e15d44fe539d93c215d450c539b844611129ccc9750aea25f29cbc091012616b411281d69f4322943824f439f4206d47a15395835e06c47915393865e09241475391a34605329c7c32927090b9e36f87dd110a0b9c1bc538d8cf20adc45591d507814e2e12782510dad4e2636b825107bd4e1e046831323d94e16120828ea707019c11c8736a703042c220835ca6ff18ac249537d822a47129bdc08f0a16217a9bcc2a921414dde19081f110253e2e27784f51f154dd60fe83d503454dce08581f701d14dc608581f901d14dbe28e84a2a6db0c9c166536b864e0bc412182caa6d317ac306536789e213bc79252f1a5e2123a93fc1031e551f4e33387d28ec30b6405287612401011e023927e8d17199c3455365812a0cc40744771898215143b88076a6c7044408a8f148ee31dc409c51c580ca4712909c1e7031a484c0a7536180ba00da9afc23b05b648029aec5110c4612429adc0e701aa0a3c00f8084a6b307ec090815ea68714549a1535783fa0f541988420a6ab0f548ad42ff85fe04140585353a2c620129a8c40306ce0f629a7c5e90c114d362d58724a69716ac2a753498236068a9a3c6d10c254d1629a854ea687117424f53418f2a06f299fc86510f94cee1bb86bd0c194cce34086a6a6531a04392448b87da1a0c39244818902008424553198e0e1b2c30a531586c21f941b952438b4e14d42a84a338a6a1552516c8ab10f219b2511c4790aad284e08585dd03f244ba500c89710fe19ba4f7c6d10c2a184c02e84590905276e43c87c493571fc48b191ea933316a433849658f2622c2460c4670a9d19c60cd859c8b1717dc2fa8036879714d42cd43c5945a4ca44b28a13118228042d285c10b1621343fb808b011a4cec338859d0e5e1cd436183f10e4a0f141e5493f8d9a166a460c58b109221fc51188c091c70d4492148c191c6162c38888c10dea28cc36c89ab2235230639883f112ca284c2e285c70b16212443f9319109a1fdc3e588c1010e022c044808d078a266420c80e90d460d6419e893f0cfe0baa471c58b109221fc4b28a1311c616ac4ed8a230e5e1bd44f7856b1465288e0468687222a28b2471c58b109221fc98c88e30ce228b2471c58b109a1fdc3ca89651426022c044872f0e6a1b0c1f887252666238c0dd82090bbd19c62c5884910fe4c6442687f70116023c0468687262a19c433c86750d7a24fc51183c70dc6266499ec3e50e494cee2c5884910fe4c6442687f70116023436386cd0e4a1ccc39783f1262a0f14516867913320f9449f53398d2e1a5411485e0a63b1a5c074458b92ca284c2c5931d0bb908a6114821901d14cd60a18550a63319cc98c458b8116023c2d985c1140227bc297858aa65b04dc0de53218f9e0bb298fc87f112d0f2e1e58998a63b022c04785a50b56280498989da92cb25944d5c67714592596516870f263e022c047808d12ca4cb498e8717116222ac3ca884b10f219b433786870d761cc42c49335140226ac2d49320a63b022c047808d0dba1aa435589db0cde169c4408a01109616224b2c965145a1c3c994931f0116023c046871711561e543fb88790cda19bc99186870d7a288c39883c70dc64cd44cc8725263a26aa990d32111c54cde455836323aa0f1a4b2c6df12c94cd6045808d07e20f142048998a667022c04683e7078a2662998c82310914cbe1ab86a2a65b022c04787f50fee212c38b86dd0d56276c2c485a714014cae1b183c6a65319cc98c868110f2288c51686db0e1e22aa993c333264b090c1665323811e023498b53218116022498d531f93de1bd42b78a32a63b022c04483e711c64c6e10581baa62b023c046868726294c66047808d0d02288c51693178bd619ba98ac66d14594c4e2968588a623019c40b91cf2332204c0068280a61f023c286885ea61b024408180e8a6170074135530980ae46e2983c3bd08014c1602c8270a607114425c93018922493403c52ff8a3607cc97585970452173297ec0650aca22a489f81548eb3010c03280ef25f622843ba8758a5f706d405243ff862e) (q (ReplayFast.packedGroup 6 0x24e448e8149026e08c4497cfad1f3e06c4790491f812e02440498f41204213c4811443d9dce15d449c43b7923e02749db80d9012200b40498fe312660a34477843d076e247c04b80950126061c8069021200209ec4a0868f204a199c4a2443d9fc624cc1b286d90e26024c2d788c9030e3f5c7ec90010e2e0dfc9d343b791920fac79a409da76e0edc7ea809d1ec625c448f836501b2006c0168093051a23bc7cb8f5f11923f6c497842f087a09ac48e8f37025a05c49d483751fc61f6c49991d5030e0f0c7e98eab1ffe0a8c75a492f91de025c00d802d012624bc49686e51fc61c9449981870d02251413784e3200e3fec14b901a9fb723bc37687130db21c7c7eb8885113a1c1432a86a10d1e2502497c56b125d3d7e1f58f5e9f2f25c47cb8fd78cee25127cbc97101b24e0421d8435005a0a3448f83650e263d7c4648f37025a1b64448916306ea24727afcee71ebe24e42ba892c9e87024400d8095005a09c41864f379e9e3d0c1de8f369f2b024404a830b060a1a149d54f7d8c123dde43387e09ec70274491897187d2024404a8357276122ee1b08374813b0edc7ea93b701b200b404e8971051a22ec773894a9ebf024404985af1e6b050c0ec4ee787d6024404993ba9d9704b40ec48bb9176252e4a58992933b1c3c4ce494b8ade263245dc8d111764ea44c58ecb1296263c760c5a51f39252e77388f905aa006c0168ec10e4a028c135894b04b2025c04880931e723d8478c857f035e3d8c2ed8f4a9dcf006c01686e325f2252c9e481371bd93b2e47c82d5003600b4217843d04d6252c7a18259026e3e5c1bf8fb4917723e416a8091003600b43728fe30b56263c7608725085e10ec135894b04b222ec7af80a31e6a0dfc7ac4ec191f20b5404b8091003600b4340899d132e09bc12d80a309c63d82757c50d0ed53a7642b91ec921b458c8f342779f4e06c478c409d876e3f549db8091012a024c9cb809d04ee3a74463890d1e9e4ea47f18909030e028c79e490d918e110421b81731d96061c48485a70b4a240c2ba890c9d3b00b416a801b04d63a7406c802d051a0b5404a90491d5e416414f90649d5f024c04a8ff701b200b4146843527024f3a74ec0d9005a0a3416a809504b23ddc7be8e9d1daa0a9c8464e9d81b2024404a82991dce3abc74e843527023ba4760837f0362233a7bec17302e23d3c4664f77812a024c7fe829b203122ee04a80931fee4f1c21b905c84ef02749db83b71faa4e5c06c802d051a0b5415b8277086a4e0445d4a25944a244c3268916944b195432d8a2491771c4c36c898311ce22ec79b812d0cfe028c79fd3410e2d3cde04880931f2a3d0a13bc2b7013a1c7c1db8fd5272e0364016828d05aa09dc79b8f3f1ff222344c1891911ce3fa413d8a2f0d1e1a8279bd39712930adc45dcfef0b4e16949ce427785aa024400d802d086e09dc1de894904d63d7a13bc2d5003600b49e5409da76e0edc7ea82d5003600b404e8441086e05cc13b8ecb1e7e3fe497c88ba9d970364016828d012a024c7eb8ffd2016403c75b837f1d9509de9cb823104ed3b9e14c82971dcd3b2e14e88f692930b6c16b8f7c917710f4392801b005a1a041374277886e110406c802d051a41a445d93cd04ed22ee38986d911ee4e944a4825909bb44d48f34277812202540518f671e6e0dfc7bb409da76e0edc7ea939705aa006c01685e504d64f4476593bd279a0364016828d012e02440438095278a1a049e193c920b24f1c82f8f5b209240b47ed8315119e22ec46384dd09c2027405081e1022a09dc8d753d19d964ef49e680d9005a0a3404a8435278a1a049e493cfa0ba4f1c46753cd856e4f0e7f78fe327394ef676593bd056e4f0a9e5cf3f04d63fe29e1c2d50122006c0168093278a1a04473891904de4f0c51453bd812e024404a80931e7a405427890169d97024404a809308764f3476593bd1e7f024404982db05ae3cfa765c42f087641a40c38ecb27963d3a9e6c42f087641a416a801b005a09ac7fc8187278e3b2c9e5c3bd1e8541a616a801b005a09ac06c828d0122025446788c7119a09647fc905d077a3d7e7af82d920d13b2e16a801b005a09ac21d842f01b20a349d481711fc625e44848ecb12b54f269e4825904c2244a9e4c8f304b6258a7d5c5eb0c113e7604b80930b82167a7a7c0951f3a3d3c0d881b31f553d3e7ce8091012a3c740d78f4ea78f024404a8f5b036240b29e2c0970036025401680930e4a1b1c9d092f90b424f249e2895b140e4f1c48453c9803600b497c8095119a231c47393c784b20adc72253c58122024c0c38dc91bd206d470d53c38146096c79c4fef9fde239a9ddc5ad0456075a9cbc3eb0122024c111939703a204b40a1895f23d61f9438986d92771257e4af857512a5413e27186689d97025412c8ff920ba0ef48278ecb053a41a282ed05d1fb60dfc82453b98cfe1c5a7fac4e30b053f8e04b80930b4e4eea7ead3b7133e3f547f188eb030e28247fa85a50b4e482651089e3217f159c4fc4ff5933e4edc7ea8fe311d6061c50480970126167c2d089f90a6a278c2b385c114413f8e4c280d9005a3fd414693b91fc648244a34fe38b52282404b8091012a00b404982d5111a074421b8a3b056e138c7f190be9feb3fd44a3891b277216a45048097012a25bc51d8259056e138c82f4fe39fc6) (ReplayFast.packedGroup 6 0x502e33d9112a4e318ac93854098e9a01d29d2c23927490f262cc81a485eb0f2417a53f784d61862480c37b26ad23c6044808f1ee1231648088c5026e23c2445d3f71115501e0f793fb8aca053a445d3fb11155016046823f0e75222e035807111163c22a01d243090550063688554a53f4a7c03a4ead80da01ac0f281ef1d594ffe0e191b8a7fb1f941bc53fb80e24fa28c0c70523020dd29fcc0f7053a0c5442f91c50e9a001403a53f7896e01c4035914ca7eb08fc8a047a786361e9a966c29925994fce8ef8280a74b0a5c9d253f19f4222ea9f7c19b06ce0f6a829c6fd20a54fb63598374a7d71f7445d53e9898e132c87a53e78b3247a29f2c20902ed4f8e40a91cf227a204c005814ea7c317ac33a8608a7bf17cc30a4ef79dee3b8a9eec32124714f6e3ee83788c93192436586449fe301b4035817c9eab4f6c7f881b31ea94f6e0da81af1e894f663ba814ca6531b8c99453b58df64ed29ebc0e10052139a9bec1e726f94f563ee8372a7a709748f35301802a001c98053c387ce4f0a37cc6810c250ece37c83b30e154f463428724a79f487c3a6827d10bd4a4e1b09292a5e7113497953cda4be0dca9e5cf7706e54f1e4bd8a1104f6242a9e2c287234e055277bc2971ded4f0e2d4819b03a93b1e14f8ec6a78310241f18446a77b173439953bb8b521c92829c06f00da105c1b383ae9d9f414c1508ecea7730a7414c9066a76b01c4037868f0c914ece14c8f0ea76301c403785f30c8d4ea6037806d081e0e929d3c71d276548ae3a98815096648ac24743ff83c60ffa9d2c31522811ce639c8280a73b1b4436a8252a7330b4c166939786ce4d461f283daa6831134255848ea6772a942b78ab0a57b08e4938c32305014976938882ca40b147424f51e988ae13b28cac6fd0e61165e2cb9186a17746141464761877a0b6485d818d000a00443b050bb8f121e1c3e0875f057a001c052508d8afe0642837c1f1064a10023b0c3130ec141a623286d6a0b3033c066845700b600da824c599229d410618d8286a04b016c26a84849d3b092416647c3824a057a1a1c10101090afe0478667047e0afc1408e9d0f610afe1a182bf0f863a763ff868886870d0c74e8688a047406c36b502187da075c97a811b230d406e28c846509cd406644b900f90fe19a2806d1151fff21fc4244ff990f21f6a7f7c3e326a13f8644e88630c0d3f6e42585848f1b16143c681ba9fb3028c4224fd58dea1c1a7e9c3e30e493eb63478f9f8df61cba7cec839107a219c3f2933a9f2f17ac3034f758b5a17827b1c6fd081e1cca7afc6b30e093cde39091e89e6b07dc9b24f338e421c7c0eb8eaba57a0752710c5f30c2525de412886892bf19fc0518897104613f24a5c47508fa00da422c1bf108a151a4a4c01d24b924e602b80b4925b1b7c26e4923a10e426c33390a2923f09ec85048d192e2026a098c89122c60dca04ed20500f1026e04d8131133e252c04d8131133e23e404e892301223b9c46880a31f12195432d899b132e239e34088df8d1e1a7a16fc4ef212d026e04d809d012e0254098894705be3f8c504892d1475233e37885ed223122f61f887eb8df61faa16fc09d013604c44a3867f13c61c4c04a82df123622f43408a3b0d4e0adc19e88cf217a0ba414d9086919f1b7488748bd9236278c4a3802f003600b4515848904de11bc12d906e87fb19dc9e043b78bd21b6c88c430388a246ba16fc0d9026b00b41464131813a449a04dc09d276e0edc04d893905be233c4be83fd02623b044bc413192ea4e9445e86d90e26024404380950126061c38b88ab0f2a45ac98980a309be3cf479981bd03760ad409a8131060622821fecfe312f2061c048809301463d0216fd3b7013a0edc04d893907fa3f8c46f82df13fa19fc7f1895b0db21c4c38b87e523d604b4118817885bf1b6406c8091012a00b4049818706ca1c4c8068f411fb20b7c38b87f707860dfc146900091bf3f8c46d809d012e025449688e687fb0edc04d809d12720ff446f891f1292275c15b867906ca38840c38f9d139d252615b867906ca024404a8e2112923dd40d88231208125262b589e8923f026c50c83b70136027449c83fd11be024404980a31e823e747f748df91be23544af83650db21c4c455887911ce0adc7a983f11f3a236c296911f222a16cc48ec6870e690ff604e83b7013624e404b80951292169448f82b707fa247446d43fd86ca1b6415b86790e263d4c38b83f10f9e0ff248fc3b70136027449c89490b4a3fbc48f4949813a237c0518091012a024c7ba89491e8124e6773897d12723b9c04b80951fc627f450c892d856e247627190ba81370edc0488093013624b44bb83eb123925de1db809b125a3f8c46d86d90e26257c455916b11ce2364271910092bf19e4473492d925a173c49c857511a924e61b286d90e260244049822303a204b44af83750fca4ee2496c5cf119e4e641f58091012624762d793b481370edc36c87130aea026c9d2897511563f8c8b58979030e480c4bb485d8ade279204dd3b7013a026c1db45d98b9a1cd21fed19501460cf4175409b8db21c4c04b8091010e0254049867f116221742b789f506ca0adc7a9900d1fc23dd485d83fd07f6026c0d8937d0a02142c2ec48c981460bb221ec68707e21cc21dbc09d076e24b421e88c9012200ac00d80930aea)))) (q (q (ReplayFast.packedGroup 6 0x19c9bb4fb981ea083a7c8c1ef25f93dfe18e93069ef307fc9774855864221527adc29f22953d2636994349e8b042ca184ef58cea50a2776c09122593b360339404944f07ac8464a178a224dfa502c32b26e527ce08a921293bf010c97d42bd863a0af245ac0fd116922ce07d88b2915301a445448a78076229a4cec5a7288925ae125943292c307fc1e449518cea4da2450c065114124de1f191508b2f07fc2cb42f586620bd2478c67f1fad23b6389899c8687012c1a1488383fe4baa17fc68305fe220c06a80b3016224ec01084ea91071a0c17f91d309ce24ec01080b485ff19143e280b0814f029c17f8089011e1a0c3408951110609b47b048838d021a0c478481fa3a6139c29a84570aa919c68e984e7006a118c33882d085ff0bfc0538089011a2544341868104da23c47ad47c5803e008416680e709cd0bfe4a882ff0d0645643e2888301ce0ccc273845d103d220e8ac82cd006a139c28c8515103f1c3c339808f011a19241e2931f103d220638f872f0e6a1b341ea859c903f17b433747cd8c561ce2053c95105fe1f34440871f02061784080810501a61f143418673011e02240468681103e029c47690c7218a410c2ea89371106283a476c0d30f8a456416682cf048623b24a1c6bb0b11207e05b8003011e023449c80b5003e015416690c720be430477690c52086207c25e925d116922063e286830ce61a040588055009602cc0d6870f0dbe02dc00180bf0116023c044808d1102431c80a905f1dda070c40f904300ea1d4c3ce820f0baa25aa440c0b100a60154025801f016645641668331064e23c40d6808b011e3fec8358ecd1f72414483e81c3053a4ba481847cd92a20bfc38f888101aa474c27380350042115c231859d0d06191405a81c50aaa254405a868104e61f32440c71f0d064b7c05980b1003e008402a888109d6139c07382cd0f9924ee390871f1263066c490c59d0daa0f7a3e6c71f0ce6022c04686810f9a23c47fb906320c2070c2f0902d0baa283c23789d491e33bd440fc25d04b224ea3e6c08b011e022404684fb2022207c413819b23aa1f3c47889208f8b1c7c339808f011202344a18681144e098417687c50f9a45ac41284fb08ce11bc4ef864b142e153c29a89f291e3022c046932a910300840298a3309d5192e38f85dc8c8b034c06a82cd006a139a17fc9510e3e19cc045808f011202342d982ff12861a04513826105da1f243e287cd22c645ac412858709f62814233846f13be14d4a2542ff92a216cc36f8673011e0224046870f0d06192c3228f7905fe095402a80b50e2e4c8444042ff811e02340448f790d021a0c82f88f105fe43240258eed054e3bd2478c08d011e417c0448f790d021a0c85a8931020223c2498c089011a023c7bc80b1009623c677682a31de9191632589510d021a0c047808922b2191406982cd059e007c12188ed020a3e3c4788f6105363bd2476c681011e022447688f11e8a3d82476c6810ce6022c0478101016a24c40e283d511d919164a8868322b2192c34089610c8a09b47a44645811602240478f4703fe4564478869d064e3e3c7c882cd0c4a009c12883c5248a146c3224f498112023c7b088f10d023d167bf82971de93cf628f833301d125868ac86810ce6022c04780b30162007c025805500a60b34198832711da24c68038ffb1d6e3bd2476c1ad011e022404681c312623adc48888ed12c23bd6488826111d93ade75b8ecd053a41aa75bc29705323bd2498d051214e3f0c848903b1dba0a8c974464b92a21a0436f86830e1e1c8433980b7001e000c061808b011e0224046851709ce474c01a802108ae119422e859904e6192c79e8ff72022404c05882ff0202405c8058eb709520a8c03c874d101e12442f68a008c97022c044915905a20b340698331066602c41ed8f491e8a3cec367862b0c960f12440c71f0ce6022c04780890d061a0449d93231102209442584fb0b0e119c2378931125614d4a28c1430aa9250e341894283771c5c3ca81ba93e7023c4f991011409513e36f8713112d265636783d89243022404689951242513613082eca8971554a24c12d06f1511e44f87049eeb08ac7ba544583365072a21c24105194c7e36f931e92d7225c41184f891074c8c13093211105258617689db264525661b383a692a31c7c339808f01121a044b5896126462204412884b09f6022c047846708de25442a785290a6a16244ac5441881e4652a1fc3f1232950f6328825b0cfa4d3aa1dc329052550e643187b2a86f00c400e8270a86b0f6c1f083e522bd50ce1c48290a863110411a542f84820a42a16c6d30c8d4ba601e92e8a6034aac0bf4739a6021ce2820c23f208150ae02c8148a85311bc9b454278b561542a12c10b0bc54fa637f85f30c8145369f4914ca2ab0f7c1789154a847303c6818137151d4fa625b93e8a84311bc6ab45978252165a896c06b020244b2a0fc4c70bae149a918c1012461507629a859ca8371b5c22d94198bf600da8acc24922b14b5696a842094a35064a0d8a5104ba2962a0dc25904b629a2a0cca3d1492098451f54178d060d72245c5ad09155056a0a8cd70ad633c2a0ac5670ade337aa09c22307d61112a08c329051d503e18b80ff22453f8633d860693cf1ba42f48fe10e09274e4f389d30ade272a4f3c5750ad6279aa06c3612231) (q (ReplayFast.packedGroup 6 0x1d24543857515051d261f282c525fa514c4ca841b2296336c1f894b51f5a13643a486e3267a164c1ef86cf0da64b44a3684e68e931c3c36e867714d61c5c44b88090fca1d244338a75157a2b0453d85eb08de40647f086f106c22aca53ac427067a0c1c12a837306c215d453a4a6b94de29a49748a6aa297025c2d2932b09ce00a4471830b261a178266dc2c50e1e0f9499b94b50dba136466d86e3267a164c1ef835f0d9e1b4c1b6836f25a2139c01484572976186412a914b026e0ddc909c7e50cee1c5a8a5d14b211a30f28a5c5750aee303266dc70f0dba0f9466d813727d619dc8a5921319214fae2ba940499b74fac2ba8cda99c35054670545f8ad63092a29c0d301ce0d44273830b004246e2215c7951012082c1f2914907b206041f8931b0856026419e830aa86b1afc2a354058cee1c3c36e83e519b61c5c09b87e506f20dd412a835f061a452404c81811e7d336e38786dd186e19d466d514b8cee1c3c36e83e52296336c67b514b8cee1c3c36e83e504164fac38b813710121e5486481bf030202641ee830b07e2452a9f5c70f0dba310c81d8cdb9162225c237882510ce13ec66d8950a74f0954186514b867a10aa811c6870d3d336e12a80990619164612a8306858b0ac497e83e509b2452c37194531f5a408c99b933d0b22164c9d383f1058a4beca5f86df280a336c9f594451539336ea228cdaa7d74fac8bc5405a88a35229f5c6df0e1e528c4014ab38c4a0e0a162d3a7058a2acc6248ac31b2604dca2e4ab3858a2acc2ba8ab4956752d49d383f1058a28b4a02833d286a04dc2ba8427191e4fac4014a2d8aea30ea162c6dd1f5a0b1c16282b1295613645598a2d28be52daa62c4290d0e0fc439a4ab385621364a6286dd1f5a51142ba8ab2a98b0ac426c94c528bf19dca2f54c5858e0b1415894ab09b228b2a02c6e32646139c23294050d9e4d4439486a2a987139ca60c5190d3d52fe92e9445183952f61f88426a977025c4a586130c3611941348036a97309541b954b7a88a2b02a2fc6dd026e280435d945ea8a7169499e4a2d8cee1b74a228a2d297252dc3439452a97319dc36e9445145a1a1c9f494b7988e15d461c54ad8a7a06842ce54a784ba4d3a99bc409266e1ccc2c994a18d9e24daa05c64d0e09452e15892fd07ca1364a5a902322954ba623789e6a2973eb48a592e9225a52846ac8d550bd21ba4326940b04ba2ce2a50d12d0dbe11bc33d94a11586327409b88bb0d6f1f8c3f2883b0e2e1adc2a354a18dbe529a974cfad22964ba4a568d50a5d31b7c97494451a9d4ba638786df288a19dc55c92e91925452e8a594a129631b74a58912d188a11bc33d89e6a0471b8437a90c1250a1cbc1e88591204552d620b94b38dfa1ccaa58cc41187e511633b9444a94f529ca57c5a50bb951dea3b8d8ca95b36642b58d6ea9571174a54c51509cd529e2ba856b1ad2410c6b254a58e1e528e33b8884a943310c8968c48a5fb16a40cd92fc932b2654399549f8ad62a8aa4ec6872031526e1dc8174a9331c3c2f58675292f44dc304549586721a8a80cc70f0bd619d480c54938cbe194c5ac54919af615bc6b0548f812e441c2a7855108ae04fc01b548d8dca4cf2a2ecac319f6082ca2e5251827a49429bbd48926ed496e04b854f0aa2115c92d548b88ae153aa44c6d90db6310aa43c5790ae235a2a42c88b138d268644589a0a907222c4e1516da2da0f1aa2fc70f0dba22445009163106e179ca2f5481a20235d2a3fc52b11114e8e01493a2a8fb0cf4216547b8ade34e2a3cc2b120854c5e33a9316a8ef159c6b85475842a03a29d1c0e109d9250e38986df27451aae41d88688d53250c35486ab0cde51ce7ff8588928722ac500916b128551c6276946f88ca51b622b861284a309441218614a87f1a1ca1f546b8ad615dc68954698aea519e2b58d68a8cb0d8492f88baa8c70ea4a30c1fb02420692a2fc6bd06ee151c12a84670c3151761f88417193a1f7c45d545b913a1c129f6c885112222748b193ed0e09516635d8a00a8af04dca2ac20b037d514e1468648a8971f6c1b954458bda280267ec56f0af233f2a1accef0aea33eaa19c6f525a145468a88546a6574cac968543184ba2d8aa14c8bb283f4d4c21654058dae0f4439953a78e661b3c9a852598cb649628fbc42d23ee1c129bfd163108d4dde8218c3718864dce2b78c26a6d3008413853378e664cae3618724a64714643515301a60205f2990c355061d4c7e995917323cd4c1e444887d0cdd4bf62ce86c726794bee6a58d5925df15bc69e52e9826e484a953c2690c314a7e444887ca4bb1b6436e8c20a45707cc07452139122458c45d51fd8ace35da500c70f14012536445894ca36311b44a85165a2ca0de28cbc3330d4945469df8378a297306c60f912d8db6410a864c20b0371431e19986a0a18b092419782d2a1831bd4399509182360522846c5730aea159c68a507d83e608d2831c5d10bae3902821c70f0cea410a830c713266d410e2f58a009e7f1b7409b8f3ea077310c33a8c488377082c0dd4bf78e261c3c5fb50318aea159c6164a2d8e1e28b2816c0f5253d40862d690208ec30c5c3b0501781de4a9a80ac1e523f9404e0f491b08f7707a43dd501181f2465a805c0f9283d279e32689e69ff71c649d34ff781f248aa48fc655123d3f5e07f834c9f87) (ReplayFast.packedGroup 6 0x4792322cfad0e1e19143d294c91aa51e9636f870f1f5a501480c86870e5e1b9ca5b8bb725fa2dfa322cc1b183a2f8c97e8c208a87096459a40a7816a1a04341871f0e3219cc26c8fad05fe19c405385430c8a2aec56192e9157d1916a578d99104e2f7a2a1c82114d9029e05a86830ce21c7c38c82ff014e19143e2868109b2150ca668abc8a874f5c04b84d9299a150a338c71f127619c428c88808a8752d47d686810ce61e942a147c59f5a1b7434184d90f8a297c5ee893b056251123e2d3d7012e1f147d686dd0d0619cc26c846f2086279c158893114b51f16340868314b21e963e293ea8c8b1c7c38c82ff1f5a1a04341867309b21e9432247c58e3e24ec99c88808f4b1c3c3d2941518851e96387941514d224ec15894b08c8b52e45bc44f9a7ae1a0c39080970e6a265428c86970c8a03a217fc6f5218250cc39784e72036118c2ce83d30dad029e0d6870f016a1b74a55868105fe029c34187210e3e19cc26c87a5116222443c9916309f204dca5a8fad0dba4d7c821901905621a1c49089950e5e060420486f503722dec10490c91176178c5c147a58e1e3eb434086830ce61f14a0a86dd07761e94a6347c59f5a1b7434086830ce61f145bc86f50e5e1a1c99b47c58d061a047d68673297113e605181370e1e1b74a5684d9112e22c479f87cb10461e4c0c084f9037e167449081df01fa118c15891590f8a139ca2282eb05da052427f93a51e35534609b886912a1533e00f91f4a99b1c3ca0a54cb8bf647d294ac6dd112d2e6606a835d0d492e5612c8b3896f704dc38786dd173a2e645bd8b9511761bb42f68361252952fe2f486f128c9478e33e82610bd21ba48f1549d86c21bc43a15337a032531a995c6750cf22dca98ad47b1a8d483e7bb8378a297483c3534cd98ad615dc6864c559922514c5ea4b93a2b22562162c37906ea1afc35985470c0a1c1205ac2c509b23eb4a5a9337262a4bec05a8b9314aa2a7c54e8a731536298c33b82610bda50d43f0886710fe1824334864d0d0e2a8437a872e97270b1499b92fb016a52d49958b93177231cc66d8d5104c2028ca1a87e10f96452a5c9d337296a136433b949d19b22e4c62a826106c2532c3f08372a93b19dc36f94b529561364a4e94c9297d532e2f5887f2999532638786df2032224434391630e5e1bd463a9453177552fe33b870f1f5a13646a794bf1aa5527633b870f0dbe3eb4a0290190d0e1cd41f89121067a1a82a36c6f123c5501633b870f0dbe2ed46a78c6f01461bc4458882528da13ea995c2c5266e4bec05a94b51f5a13645b68c1f183630745f186790e1e1b6c97e949d18414bf637886db0c9a47ca97dc42b27ed02d61629315296a3eb405a92fb25fa297455f8a7919b62aec23782610bd20d849e5860ca5fb1364a5a93151f5a19dc97e85438e1e1b7455c8a770bda1bc41b08891281a458c2a18374a5f71b7498a84d914da4bec53453158b520f9c498932b0ce102d699b94b5058a532498a80b48e9313ec4bb860c816b336c09b86dd09b202d423786b711762e1c0519404816b336c0d68bd9192a028c45d87490fca139c38b8033004202d40a48dc4904f11bc0518826a95f52bca345315858a5324a5a84d9262a532aa66d0230cd1532e33b870f0dba1c5c3f292fd026e22ec7ea8c96a6bf22ec5c253158cee1c3c09b86dd0e2e1f9445d931526be15ac63d54c99f5a1364a648820a66f0f8c99b482196ee336c6208c4508de028c2f484fb104221947f0864d1faa3122a64cfad29560eec26c87a50cee1b747d692fd298f1c3c61f8c43297f17b444b86f510fe52ee39786870cd1527637a949d0e5d1e9633b870f0dba52e445888250f4a028c27d846708d2133c607540b8dd2502aa5ccb7325d22dd28a5d14b05dd52de38786d91162209438b87cf014613eca36826120320bbca51c68728b951b623386d9110a227438284bf099e340aa2ec33d0d49514e130943586c20dcaa0ac46f0cee1b7445888912086209443284fb05b63bd2498c5a907ce24c2a02c6dd04c211bc35b84fb06ee208c35c8896a0d3118c834532da7fa1c5a413c13709f6208441388370f2a151c9968529030216729fbc74909cd4c5636e9314a7d715ac2ba8d64a6bf09841bc5315a5f62e12215c035004210aa3a4c0e701aa1d2297ec6dd25f7408c80c47a58dba410c23785eb0e1e1b74458889120322094432831f09f63bd47f080a3013e08ec9af865b0f494a1698a8716a2970cf435350c787c60d9c20183da99b719ec33f8bd897fb08c42ef4a75859a0c9c863474986ba4c8a2c8c0a3221e0bb2215c46508ae4fda162c3e5012e4bf4162842b250a164c1ef86d306da1644a1984e70052238c353459181a20394273802108ae46e4186861304e110ae3a483e525fa0b14a298995296a4cdc1f8841b22964bec387859118422a8466f8d4d0dbe19dc21587168b2329d42c88bfd15322a5e2b78a9697fb1b6438783e50cee1c5c89087e508560cf4636830715670d84a5c4a758db21c3c5fe8a63183219dc535c20b240d1646a0a8cd488571f9440483e5041610ac216835f067a16441b94a2d9eee0dda434c86910d61f9441d943506ed1d261f292fd058a514c4ca93370836452c3a48a2d14d604dca348ac294d751a4a2e8d92945b28b4624474987ca0b1497e9453132a106c8a5933719b6))) (q (ReplayFast.packedGroup 6 0x52de1b3841707b152be12c9434a8672214a18c80308594e8e10592fba95a06fa8f1c5f30c2d43261708378973b444c44e86bd27a92a0e35993ca94db4bf45f5478fa86250d20dec1bd23a61464413878e93cf336c36f8d7b17a6362c647871104c24a123c7c1bd09d600d48e980e7059a00cc28c80e5014e1e3c0d294328f1f13ac010803527462a0a27cc3f10e8d0bfe0a18556837b029c2d385dd014e1b942d382ff014e169c29a859d033e1b9427c80a70b4e14d42ce8181133a06ec0de8c49180629b461d8b9d188219ec7d68c452816279c44e84670f1e155409690c8837b029c4ce81bb0b4e1b94a5a92fb037a40ee341933c837b3eb42d385350b3a060466d81bd1b322b0c67d8d9317be366c64e8261207617a41b0931b0f2106f67d694af037a2aec52e91e3157d06f666d85a70a6a16740c081bd296304b492154af9b162f4c8f18d8ea5f71a0497d41bda95a43240de80a3173552b636f87910f2a458c38b86b906e9522e7bb934ea65715bc2bc8d1297c719f4a3c41bb8376474c5f1871f29814c8e297858297c706ec05384eb08c6522a440c261265506ee05385350b4e06eca55948b09ce146497488812486449c0b884d49503098412e8ad288570ca435041bb814e506c54081bb014e13648e984eb01ca3eb496886cf17c630d461e8c47185a19dc2f685b50a5e4404424887f0cde0ac42159489223d10ae01986e50d0210ac8a4933d0b5e06925f1c1bb09d6474ca5a92d10d9e3eb45408463006a029c37284d9264616bc1f387250ce61a0c340940503021b7c38788911156458c8b58be30bd63154a57858922021afca568bc6a95f2f34a298c8897c7360c5f18d8ca6471b7c27591d308ae1194019851901ca13640d293230d06452435182b105e2186433b94aea64700d499154afa25a28042f68d96a95b098498d547984c24cda9bbc6ff0bf61b5a9afc26104ba2b6a5f1d1011ae12a060dd80a71502474c28c92d10e6a1b3c1f88409283613ac22b8463006600d48e98be328a2146407286d909b20694a3c9323a5b650125f1c45708c6514422b84650066146407284d9034a2f8c341914926460ac4178861926ed2f8e36c870f0cee4d7c5f18c00a8a316bca28548fa2b20f62a02c3df07b60cc41664a818376029c54084eb006a00849d18a8323a6146479f84eb006a039c166845708c600cc07283e3034a0f7c1af851922f619dc3878555025a1b648b84a8183764e8c053940523a613ac01a80212836146439a83f115022a0e2d7948e950352b4541856f150152b628c86d90e1e53043398be2a91b09845685479a8f24522a36c2b1140150ce96886cf25b60f7aa02c1bb23a614644139404a83716ac2ee51f7841647daa02c4eb006606b48e980e5034a115c231803501ce029c16692d10d9e0f7c391854ea677131425f84b521d54cae448931ba2c621941bb94330c1906ee05385350b4e16740cf81bb0dca13e627c8fd29103169c29a854f2486115c02d848489f3102427c41bb814e169c44081baa5f74cf434092faa077028c98d4b9d8d024bec340940491031a0497d8681291906ee0dd8675014e2674a0d85350b4e1674440903b0dbe1c3c5ce8a5f04c2224443288c112a12e7605385350b4e26742ce81bb0bd619d4a0d888120761364995933b17394cae05385350b4e26742ce85dd037617ac33a941b110240ec26c932b17aa4cee13080a311821d22995c6750dbe1c3c10588852032200ca6241bb814e2674a0d85350b4e1674440903b0dbe1c3c5ed867919ee2af40c085dd0376363281dc70f291240ec5bc8a6f180a06042ee8c3d0377028c0dd525b8ae235925ccc25916a5232e12d8aea9103029c4ce941b1196169c2ee88810db219dc387889110ca169c29a933b0a9e4cac233856f12a2098452b4881a836232c26c80a70e1e14d42d3859d030219dc2ee8b9924b61b6444888650a9e119c4408950a4b71b645cb88b101461e4c412946c973319dc36c80a70e1e136444888b1110a21943c9882510062e6480c868724b64cae33b85a70a6a153c2338f9712a2196c1308ad2a4b7082ca2e842c973314d42d3859d030213645cc94ad179d2e6629a85a70b3a06048bc90c907e204b440f8b698a321cd2465d41b014e26745b48a6909b21b6480c8687014e267446585350b4e16745cc84e7006a496a5ccc0e717312da6a0d80a70a6a169c2ce932b0db2060438784d90bba22c43c98825295e2da4864812d0aa12da6a568b68a4b7008492d54af96e252b6051946d89f606f4a19c467025a1552a0dc683280b029c2d3948ca7af1bfca0d535f8d0210aa99bc6df25094cbe33c834122414ba6340869ea3cb458ca1a50c18d02474c2758519265e10aa821c6cf0c8d24861d88958814f2484053454384c2150a79fc683265d2f8ea2e91208e8f1d1c38240a7814e474c07380d50a322ede34f94170d492dee8808d3e95970d9c1f04a738a5e34fa531d1011829296e1a09292927714b4498c52b1ac52486053840909d21cd2440c26104ba2b2a413c6830d3d208689b8f968c8b1f9432247c590ca20123d2c679116119c612d91128c8b1acc1b940b58d861b1432040a789b202d433987190e3e1a0c34094ab014e3eb4a5a82ff0ce21e943228a5514c62a6c54e8a73154209842f5946c8f4b2ee460f8d511aaa31cc6ac82610de2) (q (ReplayFast.packedGroup 6 0x1c3c942554d8db60f9c69f8bbb1ab2308433e870f04c25534a5c928518e955360c0819b2a6a3512a8fcc9d17123204a8f8c88a77f4efc2a3554b96ee1f6a998c69722c2535407446ab8d563bd227bd33109ed48869108860a82b1c3ca0a48cb84c2232aaa4c261279b0d849e6525f8de6497ca1a554791122242aa2c6f306c2497a98dc3610db62224294931aa91b0974a4642ed84c20d84176488986c21bcc444547f86c21bcca3f55438302075237bc6f70e1150562719414aa83119c306553f84c20bb2933c26124cd54f62f5866a9f5709747d55389a7125012410c70f104154ee3e7886a9f5750d47bb8faaaa731c443878bcaa7974f2c7d55439a8720abaa9bc7110e1e36029d7c8970bd64ebaa9ad11b240554ae13d8630aa3f480c42587a4aa1b145c2e655058a3241a42765313a62653f67ff8668861301c4184413184c204c2a76c5c90b42050c40f54eb89c613daa6cd43504b22c9aa63c5d109ed305e1308c16a97714bca76523586c214bc91a4cdb8cee336aa4cc45f09494a5e36d949898d71c3c36e8c17a26e3bd25d8d29710912e56309805d04d51e9638787a4870f3f541c34b7f81ce0ccc2ec4b7b8a2e474a408d19d10212dde8b5858494c7015c0ec4a1f9296184a50dc031006a14fa4eac5290b411dce2b78c14870f1dcc1c349d1881253aa3b9c5a929ad157628b84e6870f0e1c2ae8c3529b2305c2b58c228abb53641c3855d184230f492e852d1892541488f455d870e536492e855d186653643b9857516ee138c458884b14c524ae2d994ba92531a1c3974773a9b215d460f455da9b2517c60c44718d2a1a7a1c3c38729b611c436f94f1179a22448b19525191250d412c8b5088e353c4a6d86df07ce22c4412884b08e214b42f8855d0ee6138c88f85d109ee1514a7e480d86c245c23b9d4c729711576a6c94f108e217c429686df29b622448b188b110960f9c0d683bb143e286c5ea952b223e0604a5c8c91286a0d8412f825722e235ac2ae85ee8be347f46c94471a9b253c436f94db1162212c6a68d5909c62dea1c3c38708e215d4a6c94d30dbe545c5d8889122c65494635836106e609645984471a9b235042b58d5a870f54d4238857528ce546c29687110dbe0f9c458884b221a0604a5c856b29ce2efc36f87110ad622c4425852d221a022c448916311561f9c0d683bb13e631e41b0911906e645c41c385f104be019c2f746a98b661cca298c68127bd11c638894d907ce06b4a9784710d5214c440645338d9e1cc2298c4e30dbe1c44448916307762744495892916fe0d84376943522e201144ea86bb0a6214cc500813904761dca4eac6df0e2222448b19435008a0d84458884b281a17c42f749d189c61b7c388889122c622ac43c88b1109620944e8836106e60954a2c84670c2e179c365950d0cd2060434385870b661cba4e8c4e30dbe1c44458884b220231a2406d52f10191aa623894d92a5e1c4436f83e7297252dc0c082b11162212c90186a91a79203636f8bb918e60d844489163172a0dca238d4d92a5e1c4436f84a707ce06b42ff83bb13aa27445d98d4b09c622c444888251096458ca8f8c6d06c21bb41ba837304be095c2f786bb0a6214cc500873705b6203423884fa8bdf1c4488f8889221a07ac2f7873f82261cfaa8fd4b9296e0604158951ea9ff160ca7f8588aa6b536466c5533a23e16cc7d655318d02186aa2cc4e309ee13ec2e882db28b2160a39fc18d0f0e1cfaa97c67f0cee2ee2a96d11b2a592dde33b867f16ed54b62968584aa5733f46be910d1b2554a6296910caa4f007c01a848292433fbc8ac86fd124154961f39523a9720654a914d7b8e221c3c6bd5523882e52d48ca95218d2a1732a8fd5171a82352ca8e86a989c61aa2a69c67729a5546e33b867f17a55466a8d9518aa3b19dc6a5551b8ca6195458f4f5f9ebe0dca933d26706e55466682865f166d545e388870f1a85545637686e918e1544e12c8130aa230d843768382aa1b1b4c2fb9404a11b0d042134cfd9afa14b46a64cd999b2423467e950caa1f53e41ec4d01804e094c16480e899b3340466c950e9a0334dc6a685711a01543e69385691ad5543669f856d1a1145de2d7814322ee4b7c0ec550b8ade3022a84cc350ade308aa7fc18129fd30ce388870f1865541e37686eb17c954162da8c2caa0730bc8868c3aaa030f6c1ee809529f153fe2d994a0a9fb53c436f948f22e153ee049809507b953be28f9128a91f1afc1b094ee9727105c37e948f07b205a45c954f986da0dbc01b54f7812602440ec54eb87ba0f6c04a86cf29d545c636f9170a9435284a7154f588121112a79c1430b5e0f9c0ec940522ee007c05854f18e221c3c6c354ef9912320464e94ed8b6a447a674c7110e1e33a2643c7110e1e321aa75c40922cf459c1ee94e986661cc2a73c6eb0dda31e2a47c367082e1bf4a4783aea9cb0f648af86d6a9c7102439954e1915645ac88654df88ae139aa6ec6e306da17dc36b54db8cee19fc5ef54d98b5e535e1f3932885ff16bc17f54d5844e111aa69c67f179553360c083da9243100c49054c984b20dcaa63c1812219531614494c18c8e190c28e849ca3a309548e84ecb848e09aa175c3e70f922014213842d07e208241ec81db0562026417542ed8dbe224444b91630f960ddc17680991d9552e61b3841707b5) (ReplayFast.packedGroup 6 0x311a6adc5dd0bca17141144d41a0b641ec3339072982f17ac3344a7394e61c924ccc6d513312dde20b87ea94e71024223869d0e61207e297881e933317044cc4a0f899236a2505cb771155207e2f582ec832b0f9c20d819507b50bb636d82ec8ee7106434b87308bdf171439a43878a5a29ca175c41929d20f6212fc2eb070e207c6c5870f179e19e47ea8d8d04be1b541af8c3722e204b49f58d470b5e154212fc2eb103e0e1c3b995511af2362c5e78fd51b1a0eec61b825f2a4a322a12fc6d90e1e19e438b87e5115645ac44885af141e282c0d686ed06c2279c8b883730a52095c12f85ee97273ffc886481f85d63f541c3881f1b3223062b78d6e903f207c17583870ee619dc46083670daa16bc38793730ade279c63d48c1a8fe19dc46049e786c2279a460cb93103e0e1c17588c10ee616bc36c870f0e2e1f9460b856f18f60d841ba812d0aa253cc29481811905305e2b78d5c9727207c175838726e523063b985af0a6a230240fc38705d63f545ed8c430dbe19e438783e72a8e0e1c1758fd51ae22e4c1c382eb1faa2f6c62186790e1e207c36786df115645ac6c18a2b240635040c0916697270bac7ea83870e1e2f6c33c881f1b06310c1f3870f0dbe19e4455916b1a82499c6b8481f870e0bac7ea8c430ee616bc29a819b2aa226642d0835f103d0bae17586d50ee6296e2d79334945b0984516895093cf305c2a8499d8a5e2b3a440c6db110104c636d81308b0f19a47ff8586903f172460b85af103d23064ce819b29d90bae52d82eb11822f4c33e87732aa20e1c5c989e699071c3ca704c17825a45c2541ca830c11230660b8a5b05d619d42f588c1177e1bac92c8ad29183305c2f586750e1e1dccaa88c8314b6098460b85eb0cea1c3c3b982eb0b5e1b6c5c994e7222623043268c79191a14bca994c838ee616bc52d82eb1ab62e4c37588c1190531562fc9418982f0bac7ea87732aa235f452d8bd50bd619d43878d6b0a5e2e4c62a4bc58cea1c3c36d8c1694b70bac61d82eb0db61c3c33a87732aa23094617852f29e6060488d950285d745dc175856f23ca296c3888773178a19f4a3c867d172631fa8bbc67514b61b6c3b985af0e220f9c17f814322ee15440c0852929c1499ea669202924319f4490525f90661e7a91ac64d269d19c62f586750ce14796175856f16de30ac52d91e50bd619d438886db05fe119c3d28891104a212c43294590c1947961758fd50ade40c460a4bbd8ade15d45d74b9384c216bc1f394b702862e4c15881db0132155ca26926708ce1f2435e954894b7296c3b995512a492306130867d0db64f34294826106c20dcc3f088671182183252dca5b0ee60bacaa894d323ca15bc5de51e58ade524463b870f28f1296e3b98fd52aa25422490c6db04c2248444849298b6624a2490c86522c60de41b9812d0d7a55042aa42ed84c20d8492f42eb85d60bb42be952485db0bac7ea892114b606041764a5b8e2215f498b86db23ca296c1308bc70a5e55128f2d3170d7617aca9a8d7694b71c442be93170db622448f2951e85db3f5417589210e221dcc2d793170db60f9c1ef82b105da17ac52d8261171248d45e342eda62e2f7c1768c9c94b72484388857d0ee616bc7ea93170db622448b18a5b286a2e2252dc6db07ce523ca9f49219faa1b6c62494bb18590bae1758fd50ee655445e6931707ce296c1308937081224841ec8c8906c2088c96542ebaa9e0baa52dc7731faa554461a42eba8fe1dcc2d78fd5262e296c0cd8c3529e22f346c38ceb16a232246b1948d0bd60d0498d82ea94b71dcc7ea83e707b64e241f88c35179a33ac5a88c89291a296aaa8c19b27115236a468c34aa9f050c3b9538987ce0f6c3728535133a1cac9c4554990ca1832a3dc3f1240d19c632d8670a5970ac41ea8447067a4b2c1b953178cfa19d45ef51e19ffe4c5a3b9d1e10ee651ec1c38d470ad63592a3dd1e1070e1dcc2ba947aa3c31dcc7ea838723c2354aaa3c9d10302066c6c1911b240635c28f0c3871faa51da8b3c3e722cd350667b86790e1e0fc4890834116b92bde32d8af699fb03fc18c919299af193432d8b548ee735041f38cd713a2066c3b98d7b12421b6c67e94e72a8e35a46128c791ab619d42f5836123c1551e66b89210ee60f9c4e8819b1a8215ac67ecd7b0db63f541c38d931ad630f467e8c9119b617acaa34d4187ce335c4e8819b0ee635ec49086db1faa352c6a68bb31a6e350463685eb29ce14bcaa48c18aa9b0ac4343866aaa6b53c436d95450bd654d46c35545912222c4444884b24063222a3fc3e72a99315636d8c912a8a315266bc7731faa0f9c66b947f2a9e5534a33870f0cea1b6c448856b22c62efca298c78aa9f1dcc7ea8cd728be51fe7ea83e71b2635ac61e947f19225536a5c819b2a4951fe29585eb0cea1c3c36d954699af352c6a68cd71766306469b954f0bd6098437591130c9a35243f5868f07e2105c636945d25251dce1c38cdb0ee615d43b986db1faa51fca78954d1122458c43285671aee2f1c13089510a8a0de2aa6cb79186a5054624547f8ee63f548fe8fd50ee640c41f3819b29721b6c38785eb11222194aa68261178e51fc5c4554d9dea1dce7ea954d2a9e5544a928772aaa3553c1f3819b29721dcaaa7c67d0cea2ee23b9c6db0ee6553c130856f175d553e2b78d3d18d2))))) (q (q (q (ReplayFast.packedGroup 6 0x242c40149a58b4e50724c8c68322851aa61f886a892f703dc03c40e1853203824aeca5b13a5066e0cd83e707b524d644589b492171fbc43d48dd830e480a45fd03b04bd228e09b88ba90f70d8c1e148718b4e3f4a317c0f5041a477403b45bd8b5e45721a2c4790df10c0638983630e85038601f938325c100664858019143a1c1c00c86f51439037e1b283f30705018633a886310f64d3ca44825505620c1a00cd3b514221ba498d945b276a28440678019004e21ec03080df0d060d5c1f48f3f0d0e28542f686770cd619a415884e3060e0c2c4fd92f9060216a48dc40df80c2218c9da931b14220384067806f0052006449a943d141a1b8c34080b127524f1c7b980a311ba0fac39285a913f613b485584e3142901869da931b0db2037c06789a500c20d7449a83411ce255b2030d3b5263628443748705114a20244518871134a1f7445f807100de01b403580610d0625ec3438a150bda18c431793c704f2414c37e899112ba0ebc1f8872d084e10a41a2829d04123c447568eb30a1e16f4065495d8da625748f3825504ba1854506497b8d064ed498d8a110dd21c0438288a51012269403786a1067a52f41dc897aa97b52f48ca559d856252229d4c3b127515006a008618ab3711e49a255838d02388623c8e20aa7b0ccc9c59398a92b18f4a5d4fd786323f5a7bfc1e91efd305e33a8c16a91319d4a9e4f978cea3e5a776c2051dd9277e07789dea8631a14ac153458b4e4d12a06c6df29114f8e36f940ca79f019c9e748cf8e1e233a2c0c7110b0116e603285b8a37f0c948df47ed8db21fb2757c08f1d5d1d060328740a5e301949f14ff7897a010403b48999fee12cc89e889900260014978537d81164df2a0fc04f22f9432617290c885cf507c8f542e58e2a0b941739430a1932214448880322c64324216434f86aa0d3c0744c998b4a5672643c5f90939315e37d869b0e6131460c3858497d704dc8f54b8780b6120a4c0c9810bca16acacd8fd5193929e6398833305d60f7409381a4930719cc903498194f2260c4c08b870e5e1ccc96883392b4d2e1e53c8b870e0e32725c3c5c1190e171453c82091306260436c8b870e620fc450286a30ce62fac9038c5697d708ccad04b878b8e260c4c08b8694f31bd464e8a792b352e1e117931c94f308c462b94950d9a1b0c37d8c990dea327453c8b8718fe08245f588a5101247fc5804beba81615c464a854f08f2319253ccc7f20761a0c628872507da2fac53c95a923d61f94acd8571114a153c632940b08f23252ad4c12d026e509c639531d8d2a4c72a4ac5db0e3e5254ad492d10e521a7aa4ac71f0bb652544c189810e6a0874117869501d156a638f85db292a260c4c095a783ee08bc0745495ab4e0caca4a55a78d2e1cd2ad2c5c525a1568e1969370ab43104c20880e8ab3f08cc223559d8b821782a7ac3e329e9566e639856b18fd4c860549320843317742f28219225d566604980970b41565e34986a4ab2b1b34367812aab27040405855918bea11dc309476181e21d82a48d4910c35563e3c1874eab1b07449ac8174ab1718ec36b558987d608ac97a55878a5a151aac2c5350a72461a3efc3f30fbd560e2fb82670c29094612882d2ab031a4c169557f83e6461aabec5f72acd55ee186830f06a20b4aabcc2b705d155de32a8d10a17b41e47c482db217955d615b95031ff219aaab9c3e724cd55c60ff81d092630964498556f85ae109aab6c67f110955ae33f8890aad30ac494c506b812602541ef505f9ec241ac16c905eaacf1a0430a5555812e5552ab2c20507b5558e06680d906b92e560738b94aac30adc1e0555f80ba184aaaecd230caa2c928d4c0e323512e5606a835c848b1b4c1228b94a2230adc888555b83fa461aaacc2b7263d4c2e018930aaaaf358c2718d76aaab115c01b55538222053aaa8c357061d553e1ab8307088e0cc416954e9a9d22de2aa4c2010f85551e1a08b508fbf1f7c1b9554587ce499c12f42b5856a46ba92ec6df24b9550612c905aaa7f0ebc1dc55358aca4df2498d08d26a6479a0ccc5a90a7a066449893358aba1682498c5a9266a1674273819922750e1e1c389311a89065e0cb859caa671bfc78586d6a77319fc1774eef9dde3b249dc904caa4b0d8c7a9551f85aa0b3aa81c25923cd53ce09286d6a9db3c2c1d354e997f20adc6244ef98962132477c54e7974a15d45cf4f0b86d23c2aa70cbad17aa15cc5dd54d3840605f2a47c3b902b205da777d48f1ddd3c2e1b580369d673acc2b28f0aa99b222c47e54bb866e0a3a15fc323057d484e90991e6a7f3019c9fc5491890617d430a548f85460a5c76c548d9dfa51fe865829d214151d62d79107006e04fc2a8546b8ca62b8a0ecc1db03b208548c350618dbe4182a2cc2250bc53bbe84793b91ddd50662b58ae6823f047408f86d684430884a3a53cda596423c1508eeea713437c7c484f121c14cd62d4859aa637242c32a8a1092f72874485897b123e2842810cb5704f63642114c22901d202a481052cb853e0aa476c45c38b86178a933c5ad0e49101e054830a880b10142035259803200a40358071091213428f2c53b09cd45de28d84d4975f2ebc2bb856b17412ebe5d78571173d459ea358d070ae234f269acd350aee342e2b58d0a9a6b34d42b88cfe83772dec0dd4fff8cb62b8a6bccbdd04c2) (ReplayFast.packedGroup 6 0x12cc747421589fa086410a8e7e89fb34e437086c711ae25744fb421589fa39bc220833d1a72082410c86e10dca2f3c10a8d3f2c5633542168803100a1f7444f8f5e842b34e45e784fd1cde110419e820904321b8c3708545042a15d46b88ce7168e0974216880310c64f5435e860a842b34e427e8e6f021605ccb188d9d12aa27a410a96152a7d2f3e37086e5179e3052b11c5992251486e90d834c9cdf13f40b9962f1b3a08643708dbf1c3239bc01e811101ee588ab18cd392c31588e03b874d0eea588c0a88e8106f610dc1dc553f8d861b243708a05088248fca9f562f9a721b84372962e850708e414c8282ac5f129c66c56198dc21b9466c51399aa6097459d4d39a27213f411288d71a7204dc46c960e9a7344e427e82252c32086437186e51a7158a63768fa12869584e1dc8e7ea27313f411288d712ae583a6cec4fd043205a473f4bcfa06230925cccaeb186e096c5b844fd89fa58a438d86e1206217946124a8195022e645e7497784ba293a27ed629026e086427e8a472c32584c12e962e89fb04b4b14854504321c6c371871d0dc2076c04c89770aea2d1c6b8825d0cf613f489c85d71b3925de38d82190dc625dc2f2877b8ef62cfa4bbd6310c1f1c6c2f244fd8cf613f44bb860eac631b8c3708d651ad658be33d8a82ac5b1af41b95629843258a437186e10dca34fc69ccd392c5658b2b14c6e51829150e2a186e30dca58a456645438dc61b942a1562d950619d469e562b8dc61b945978d3904ba3052b14c25d1769589e37186e51a8e2ccc12e8c18abeb3cfc12f524da49a28728f8d1f12815466e33e95f4a0c7466c3034e97a0c63a5c71f56258e361b1c8a293592b52168274bc5d30bae3a5a558c6e30dc22ac455e562383da554ab10c5e91fd5587e07c8ff6ac331b84b0c56138dc6584c613561d8dc21b946848c132c3704dc54a48218cea2082b0ccc2d0dc21b9469f81371555121e37186e5090d585e11080e903fe579a558c6e30dca2a6c2ba8ab0ac2b1c6434f851d09a9584e09b8aa4ac1f1c6c38c8a12ac1b4f5c34f42198e361b8438c960f2c1a24145738b47120e04dc2ba8a4704322cfab06c6e30dc21c644f58d710ca2237c6ba4219ac1a08624f5c71b0dc61c642ba865b1aca27b44f58a138d4e284c2f2560f8dc21b94b078d3eac232b8c09b8a44ac1f1b8c3728d390cb62cbab06c71b2c1708bc2f24aa3ab3217324aac6e51546309409b8d3691af1b944e588d7026e2552746c5610abe3a32b04c6ff075d51ce2c384e3222a1aeca3954879a4a521c6c945878cee138c2c3560786c60adc1e3552b8de254aab02d45b28761a82b01c1f903e65282b00c3d711065392318c3610de209eca64863110da1f6a187c0a9061d57fe38785eb27c557f63899120abf71b941f692d6abf30cd485d55f788c6165427655f584c22a0aaf9c187111d57c619a838d2175568e12e8a82aacb1a1430a53d78a3e568a849c1ff2ac93bde78593d683971b8c0e5868525bd3b4e8498ef71da5424e849829d053241b2849d0570546424a771c2a5052e3b8a108c5d5042157be03180f70626032aaf6c24126090d1eae282a3068d494629a8367034249429dad3b5081e4654224822d263957ae37285a70e49579638f872306154f1e2d793c6ab27012cac94b67971a2d9c12e8ac8a44314b42f5846f1fc2138c9104ff580b6153a7f6c52f1fe93d06af28fed1e8157a62d78554abcf1c7438d81d4abcb06d47a050cda19a189c84a55e386420a12af0c6272b4d1f3628887cca1f703b403c50f383c603f43b650f186660b4a06fc6f104f6037a865d0ad20f2432c14b90a0a15b42b4152829b211d42b6833829f209942aead08732a15311ac7f04fb18dba22127d4cfa9215643c431590fa9f533ea4854862321593ea6313862521e53e8e7d18e1b036a37227d1c1b3035e372a7cdcf9b1e4d3d467a88f1a9f373ec40d88fa29ea33e6c0d88fa89e833d440d78f409fdb06cc7f655df96ba2bc41308adaabbb096412d8c42abb7576c5f482591709576e12e825b16c957660278ecaabaf28ac4a3826112dd04d609a80e8ab8b00fcae255d5855201f2ae9c03f00ed0bf617e826caba30a4c14783932309029601d80a4ab9f04540a755cd822a063aae5c3eb03ad57269c582caa7cf145c9f355c78a2e47a21a3d21b068d46ae18b91aaab8b0a8c03a55c38ac215eaae0c03b00ed316e37686eb18b556fe10187c2ab7b16ac2f255b7803a56daaddc365078556e63eb88b2ab6f00cc24255b586260d32ad9c04f04e209acad8c6850c254a3e07e928eab5f50dc0af55ad84920cbc14655ab9b12353c2ba8d96ab53145422e84a4ab4f4c44248958f801e00548a054bd88ae15720e9c68303a551fe2d285c10b39516e19b8292973b16fc2ee4a83973a1abc5414b9d973a1c12a0ec68f0c81472e8e5943488cb1b442ce85a108ca1572428c5bb031e1e0c42853c7a20e153a9dac21b081a112290ec3e924394ebe02e9554a7531b6c9d7538380e64f34a3f53418afe400298dc62b0c4a436297cc67b1b314b860f981a2a45b018c9165281812a024418288eea40700f408981af01ea3ace0c7958f00ed3ab628793409ce3140c2b09340943b1424228848e942b044c0ef818e9423174c0f28fb8941b04844b04771807a1dc24fdc1e7029d274e0f792809217)) (q (ReplayFast.packedGroup 6 0x3b1c34089f9130a207c5154dd19476267c15b8ec11412138c7d688df0b661a044fc8fed23c228aa6d5c3e320d510c63478276860709dc15dc68311bd0ae636d901884ef008c06d802f0949060e36786d30c8104d638986df01220254afe84dd067a095418240239faa008a078c2771f31027e7a58fe703663e9a043c2a105520a9c82540238306008c7738087133e25c412f4087804625c404f891b14760a9c1548dd08047246c51d809f0542018c06d80d901ae008c06680970122021c04a8093135e10c409a898501e2267c9db842107e642248018f6d214e3f7c85282bb057203b401d81e7022a142418140f1813e246c2188dab0046035c06d80cd01b204d404a809322920ee48219383282e03c26d5c02301ae036c06680d9026a246c1ae83b9270510c604f8095012610c4565899f123628ec153870f1d6110c60c1891b1476027c15482a10122025401683f11d8e267c21883ed1b565794182830b29ee1a149824dab935e036406694172bf6278c36e86772bf910c606c80cd012a0d744a382b7210a0e348594183813e246c15382a905420364066801b012a00b40498183133e10c46d58acb1d720d74135904b071a419a6d5c09f12360a841538183133e10c406d80d901ae008c066801b005a04d41dc9383209a505c1ae827127aa03c2218c4092495060e475891b1476027c15382a9054203640168183051e0a3437f8dab08623a7a6e8c9470cf255e43e491631ba13a7e4d7896f23ce1f6c3ee916b23aa200c74f8eb510f60fc4760873313f2282476dc5b30a5e161275ac3bd084d3a7e98f81871d8228226d5c8eb144236ac4d7820b085a200c3ee8dd1a3ce25ba6d5ca3b08634a2c218867912e2251a218ca3b0e2625c4888894687071c4c0c2c20b2865060e475809f070606142188183012202540498ffd1ece06c40d9903502de3eea218c0970122024c7b89263200d061604880931ede40140d881b3207205bc7e041838cca027c1c180910126060c7b48f3b1ba20ef47b684352bfa26ba0c1c4510a120aec15c8063010e03b401d8183012613c48044183830606148d7438380c6025c0488087012a024c84d8f6b2002426484380ed0076060c0c2850908a20ae415d91ae813f0364016809f070610c41478ec711da45fc51a891b133e36ac74f90cb04aa28ec758c96f0dbe484a6d5c09f070610c48bf8a3512363b1c4cf8a3b005a03641478097012202540498eb11b560adc14f89471dba3ad427195e51dca3b6c504872d0b3d3b561b3906a8863027c8bf84309d7302540498ed48863027c06c80cd012a024c218835d1d72267c76ac36722913ae676a891b067a0e0c21889af01b225bc75c8a35005a0a3c0498eeb2132407c14d83bd2522479a775c0970122189c7b5909b1dd313c484e4ed592360e0c06c8a350cae2724016828f1d3e135275dc25509b93a7e048809302e605c40e888eb1d3e189c7f48f51035e06cc7a64eb9870628d401680d9051e024404a80931d623ae40b981711e9e07444754eb9a10e189c85c44319476027c04990c712e2267c4a382b70762251c48d801b012a00b4135954112dd0e0e953809f0d1e4fa204fd2a72c66027c953838308613ac677586271da910c606c80cd00360254016809306ba1a04a9d88d108620f7c461c26b0da618521c1c38311a210249084383a54e1a147ea80f1812202544c28a3512360ee44b786f104f603c41b0921107ca0fc4186838304aa472a078c0d901ae10840168295130a26bc4cf8a3507e6433204fd2a7013e03c44614e9f9eaa3e6a461c8c31b6a03640168295003609ac2048fd512360ee48654db58122025434296309b573bcc3138ed69187036406b88d1084103c6b1992a6813f4a9c04b8091010e025404996372c6a3f544618985147626bc6d58db5276e267c75d83f31d723ba474f8f011de23ac415c82bb01e2142422881e7022a032c8d784e30f0e027c0c74db581b2025404983dd1e921c84b1c4daba54e28ec38789af130a036404a802d012628d414a8dab1b6a267c1f083dd242225bc3698721128e185433c8255250936d675d83f30c4e3b6a6d5cdb50c4e36aa75dc09501263bac77f8ebaac73510c9ef56359faa58dcb1a89aeac6f024404a924b01361a141f4830aac6b246c4c286e3084658dc4cf83f32c6958de01180d701b6033406c8135012a024c1f0921107721b5436795d9219558d6211802301ae036c06680d9026a58cc51a83b9219958ce066802301ae036c06c813527ab17cc37d8646a54f4f54953563187ca0c2aa16c0d901ae58c2953cfd514564a9ca16563181361082a16ca3501b6036406b8023019a04d43478648a0871b3ca164f498c92025404983e11e92410ab17cf190c0a3c92b15c2b720b54f567ea8a2b27aa246c32887eb14694f567ea93d5146a103c34780d9019a2eda763c0950126105c5654eb5812a024c76a83bd1d693b167638ec49dcb3b543338ee4ac2b06c410755a3a39e1242a9dc8d124970254049924aa42302540499210a4970f8c1ee48a99152492c5134eff877a3bfa9eaca2b254f194448d4fab806a00cc1b84f5f8b5e39be1f593289b3b19d47d54d3f8cb6568a69cc68508fe4a9a66ac30d020a46e24fbd17b0bb908666df82191d31257633e82ef2a7618324aac46f1841235e2598e4e89fb102420788d08433) (q (ReplayFast.packedGroup 6 0x123a40fc81f20f2428414c8efc903f207c150829b1d91207e82682a71db1177e10e85e289bb08742ef42e7a79a523213bd02b05423af2139c2a705363afa137c1270345021e769826f010e3b12137ced3054a0a9c14d8ed6826b042406cc0510109008e016801b019a0364011870104e609dc09a82d506ba0b9c1378917051e266c763826b077242b2137c13504de0b5400d802d103d0b9e13b813505aa09bc139801b005a0b9c40f89ac85cf033406c8277026a0b541ae826f04e60b9c46d834109ba025c04a82b709c642d209ac26f04e604d446dc8e7122d04d6137827304ee04d446d88ef11ce26b2477c6810122025447983e5274e23ba479c8e7133523be75c92111b6a0fc419e88e712ce4a4c4bf48db803600b41358e94826b09cc13781350cee13764738a2e826b09bc173802304e61c4436c8135145e14c475d896c826b09dc139826f11ce26b401182e704e61c4436c80d9012e02540168093051e25044b384dd026a138c14d908b077a401a46ac1870a5a230e33b8c8284ef25c4137868104ee026c1d8827300360254016826b0a623a5448b8a2f12ce266c12c962a84ef006c01688c31b5509ce011865512320b9c27186770bda00b406c861d051e1c4436c80db012e00bc45588790cd21a1c2528fa884df008c46a865b04ee23bc13782e70046235413b88db0cb61c4400d8095005a3bac130827311f6246447b88f31fde58ac47c48f7876223cea3c88f684df008c46a865b11e6008c46a865b012a246406680d904ee108c1ae802d003609bc47782e7012e024413084e320bd24262d68903844a179246dc6750cfa251213bc8db04ed238636c912091b7008c34182d511aa196c36c809100360254016827125020c3419e83e5123223e433a88da91ab258c17387110046006c04a802d04e2244c51488d512e224f49e488e1132e026c15b83b120b523865148971127a19e436c8dab06be544a46ac0951452008c48982e70e221b6404989a9120623544cb8eb9159624f41f8932e91ab258c489801b005a09c41738091012a2354498893d144a0c14470833d030e242c21349038046244c00d802d04e20b9c38080d901ae0334048809501260a341dc90cb06ba505c512830d11c20f944cb842111aa4072162c1370589236eafe88d5917a2882173c2e711b623544818023003600ac0a485a90bca231a481c01b00560b9c46a814911b6273c011857513fa23962d685e491ab008c7f189031fc60b9c096895b00461b64503870f0cee235412a932c91ab1a047f180230a62186c501847911a9236e173802311b608940a188c691b70b9c09680d7019a00ac00d814927423f8c4ad88db12e21a0c11a85ab267a23b44c78363121245c246dc8db041224cc47880a325f50b9e1738ec11fc6231c01148d98cf619dc51448c7918e15ac2ba89e8918f27342b789d690bb1b44366941c85cf231c01182e711b6089442e89fc85cf0b9c37288c712b6008c36c80d7019a06b446c89710d0608d4a1385ab0a524cf44f288ed131e1bac50383630cee44642f588e513fd2366173893311e2028c46c89fd10ba008a46cc933118e256c10480230db2024400d802d0462268c4f288e513fe09cc32682611406373ca3d87ea85cf231c4ad820900461b6404889cf12a6236c09b82e7126623c405188d91b8a2592173c8db026e08244b8868313461a9c19e942905ce25e475c898e92a7231c0118225273d242633b8a0691b3028c09b81be918f231c01188d9120727fc32d890891b3231c4ad802311b22794472c5710ade26dc75889fc91b3008c36c80910126074446d8a0711b2273a46ac653136d231e0118fe313b2231c4a9856b12ad231e048809303a2008c46a88c71fc6008c36c88e512ea240c4f048e592e2006c0168137103e239246cc13712e9231e46c88c691ab3f8c46a48c78046024404981d11fc61b6446388e5026e25d4481c56b13e9239601189030caa2772463c023118e195447248d98046024404981d11fc61c0436c801b005a14c412a8a1904d6262c46ac8d911a9262e387809101263d3c76e89750cca04dc7a084dd07723ae44c54a1980463f8c4f085751932286246cc56b11b12766048809303a2008c7728fe300463bcc775813713b13bae77580229de7008c7798eeb9dd6258a779cef31dba3d3c7f180230cca3c044ecc9d90cb6240a780c70f0db23ec44588891113a20ec8b1856b058a27b277fc13722e13bce0118a290cb62462778c4e3225909de011897104ed23364ad88cd12da138c76e4eeb8cb623ca76ec0970122024c7ab8edd1fe606d47a34ee591c2196c46349759dba3d3c340870f0cca22c48b8889110761afc1b1836122c60de412a861b08ce151c4c58ec712e93b7604b809101263d5c7d24eb588f24d1c9a54eb18b56288a74fc7110e26263a74ac02311de196c32a893d0a622502512c091012a4ac2510ca250045207e135853084ef26a432d88fa804709dc0118a2101b6035c04b881f1fc628243888a3b0cee138c4fc85cd0b6a440474a911a9ba3138c33b94fd0b05207e01189e304ee42fc5104303856e4ea2011c02301b600bc1814431812200ac00d8093029205bc0eb42778046036c0178277060749ac252427784ee0c0c4a384311ba2207c50485a52b321b5496d906a903f09dc18189471ba225bc51d870f11be) (ReplayFast.packedGroup 6 0x1dc809874f1c963b340fb8e430d2a48fa014c4b305f6024437186e500ae27847288489261200a40d681c303924f5c70e8ded1caa044c01e857f03d63aca4f0c0570dc61b944f048f785f6394a46bc2fb01f2394a256d233102d055e1a8835702ae03d40768e2f23f6372a0abc4ad02ae129c47982fb1c9a394c24388d691e7129c47b8e87096623ca0abc4ad0dc61b941a8835702ae394c74391fb05e20174489848882af12b407086e505aa055c4fe8a071c72376445381ad036a50ac6fb4a0785e2244c501c6e30dca27fe02e848893fb1b947178e4d1b9a229c0d681b51bda27ae02d814882af12b437186e505f6393402b815713c3115c2444157895a0bec726805705e639140468e2f00c6038437186e506a2394428089e100ee001401e8ded029207140d68e1d2026054424481df1c9611540ab878b0eda063c18f857f1cb21cb472a41579c9e2064419922f116a187472a828f0e5a055a4f0c50113af1d5c419900a895b0d441ab804113ae12b417d8e53097a01dc3ab89e113d313bc72849e185f6394c0708833116a395428b91d30afa16644f08e1c93cb189c72149e183be1b9403b92030ea637b43ce8053029206b494744ad86ae0d444eb8041095a377c6e684bd05e2244c03b8757106622d46f089dd8aba13bc6ee44ad81c20b544ee84bd095a3a2ca5584f31d2527764ee84f51ca5277637288a7035a06d4a1584f51bf9275e7178e3f23f613d46e549498abe054a39dcde713be371a0abce571cb2393c721832305421f320a8c6e30dca007c92a41198dc61c741ac868311c6491404893ac81c31b8c370835906ae0074a1b815701c2046408d873b077205bc09d837b02a2381c70e8e2f236e03d489e875311f657048dc8dcc82a31b8c372894902ae00fc1ab86e10e760ee41bd80e1027605bc08d8119003a0d644ee815113ae0a9c74449dd81ea03b48dc8dca82a30d5c370873b07720dec070816f0232055c087871b0dc61b9426095d30e9a1dd42f2895b02a238641538605166a2d742ba8b5293b338648db8e2c93af38a48eb8e108e77038408c815706ae0d6437194371c8e00fc39d80250056238c4eb807302f9275e27f813b10ab08d42e789971cf51cee07280e10232383408d8e250dc650dc7238157004a00ac018871b0d8e0d4442a8205140a39f42ce8e3501ea276473a873b13ae1d3411c87751cb646dc1bd91f493b31b8c372894893af055c012802b06a200c407081190dc650dc723811b1c4a21545028e3501ea3834045803f00c6043c39d874d0eea1cdca03844f1cee453c73c48559c1a1b0c36483a91ce60a3472d8299047221524e7d13d0ea626de47d80768e7723ecae940e182ae0d641a883570dc650dc012802b0e360b5439d85cf0bca17749b8851b0a2e13fc0708169135237b46fe803f132d26a601e8215132e3a2c2b08e14932f03e496140e180e61b8ca1b810f006205ec0ac8121051a389473d8e471cee39e472d808b01f2131c22880e08e7701cc37086e519b2129c39d86e3286e1b243638997025605a44d1ce4712fe37ca4cbd07d035a070c4538dc31b9a25fe4ad82148e771b8ca1b86e10e76256ca478e4692c71cec4ad8e070ac2393a4adc6e10dca256c4b185670ade30824b1c95b0dc2258cb13495b8dc61b844ad96270ad6363412e8b5692b71b8c37086e50ace15bc89c473b8dc608545e78ded1bfa37ac2eb877a82af0d6400e873b010a0d5c3719437004a00ac36286c30dc21b941a886830d3e25fc34880e902ae26a44ad8647134613341dc8e471cea396c302829b166a2d742b58b4092b70074042869f02ae26a43488025005600c436186c90c7a47d4b0789b7075205c40b9895b132e273674b89ad0ac2156c70b49b7806247d4012802b255a0e345028e97135a383473b85651cf926b637086e51a6e2cfc4f58d6a9353077430e84a7021e3a6448b8e1906f605343bf8819134618f474785030ac2124a4d1c6c30d921b1cb0483ab03fa05c409549979c2637e47468214931f1b841dc8e770c4e396a4bfc6830d3e00cc4bf898b8a3a12924bfc359003a1cec04286e30dca252426749759aea196c5a1496592ca18943138e9092cb398c3118e5c8e771cec6dd48f98ad6343a39dc6e50dc6252447c835712f205646d1806506f61b8ca1b8da9021e009401580310d060b546d980491b7e1a7c30293d71b7a07bc0a687770f4613d46cf82f31b5e023411d873b04ca113414d8db7292a36b247cc8f906b225d44b249798dc20ee46d84975827600cc00e86e30dca12248dc8db309ea367a4b2c6e306ae0d6400e8033004a00ac372835112ca12246d984ef09ea36e46cf85172c2e46e24b2cda11b4e03f438d85e11b7a22d42ea882d105e471c3ce81e5041e06bc4b28e25024205e24b2c6e3286e1b841dc837b02b222847039627026e08544b1c56b1879256e012802b0d921b1c897820303fe04aa4a9c4f1036a38f24a2c15b075d2506b088b1e927b4e4c9c7830c91f723ec47c84a70dc61b942408e869267120474448fb898223ea498c513116d23ee25f88fb1b7d24662558e8e922f1b84b094913806a00847fd48fb91f2129c1ac808500a23a1c47c84bf1d3123e625d88f8890f015c24348f9894e1b8c3728481098a3a2247bc6e30dca1202479cdd91d0652ac2788e8491df471497888db8026)))) (q (q (ReplayFast.packedGroup 6 0xeac48b8e470536179457d85d71cf5029e36486c30dc20d5c34183b9075e1a7c341835900520bec053807105e6147408c81fd022e368c6d78dbf1b4a0a6c1d6411782e2579c91840a780e202446d48e0702e237b434f82150abe4ab472a407b91f61b2417d82f3041200a438d86c30dc20d5c41380a707720ebc03d8117053636a47278eed0bca273208bc209022e368c6d78dbb1b6e078418d80fd0a06578208bc71b02e217944b1407b9b7e39ac70c8e991d1e05c4046831b03c203f4281807b1c01029e36186c50c8e1b241d58917131e391c14d8afe80f704443a0402980f603d408b83570dc20ee4275838f071a0dec05382f3005200fc07082d511f6574c3a6874f0eea46d43d18263259a0a0c19182990c3a08e492482651cd6189c3028e6d1cd2399c28e927a84c71b9470488a1236e37bc70f81c513f901ee08b83570dc20ee4275838d04c60dec05382f3005200fc7198e31053249248da874d00f513ae13183570dc2045c1dc837b014e0bcc014803f00e6038437288c511ae05dc4fe81c50d8e13ac1538e6a8d8f029c03986e106ae045c131802905e60ee446288d702ee1b9407089fd038a0dec16a823b0d8e03d43de46c79c6e38143638e1a8f7b029c03986e106ae045c131802905e60ee446288d702ee1b9407089fd038a0dec01f87bd1c1e389c8eb82a71d011b1e36391b68f7b00a411d80a700e6098c0bb86e501c227f40e2803f05aa23cc70182bd0f7a476c4db48f383c6029c03986e106ae045c13181770dca03844fe81c5035a0ee41bd8029007e23cc7dc902d0f360a9c8e389d891e7078c01483570dc2045c1dc837b007e173c4ad89cf02a5235e1bd8165072237ac6f88df51bde03d418e92cc918b098c014871b10ab17944bf426386ae1b8408b83b9014e0bcc048802901c21c6c36186c906b20b540b7816904c6173c10e822510aa23141d7923f09fe177428d89a8918b1b0c372838d11ae2314ad28a0490ab1c6c364871d1be2379c42a8de925c206941ec8b9d071a54fc6f78071053237e42b0890490ab08ec1bd91b70eee1df48e19199057a23ca131c1170dc20d5c0b4816f07720dec05382f300520d6416a82631be2379c4ad823b10aa06b40e18de9236e27cc3be83bd233223ce6fa838d25b237ba42acf4520fa07740fb8de902a637d4363c7770b6f470c15e426392fe00a208bc6e501c2029c08b8263005237cc2db822512fd16de08b80a7012200a401f835906a20d5c2db925703ea13fc42a45b78dca0384053811704c601cc0bd4263839227f208bc029022e0a9c73f41179c6a03d401480a705e6399411d803f06b20cf416a80750e9a1d3c3dc87810f46099413185b7035a1b1c09681c51c4a0af40ef920b084e200c3ee91eb06ea045c0c646c780e605fa2dbd3091cea181473f407b91f601ea275ce231c1638cc07a91d6814f00a401f825501c21c741ac83570d060c3447d85b701f201dc3a68775014e375c3638dc30e3608544ad85e5044a1b841dc837b02d213ac6e391b71b911b1e37083b906f61c6c0b2816f1b8e17943638dca814f16dc47d80e105aa229c27a84f111e60d5c1ac88fb05aa229c0d685b701f200a401f807709ea1d343ba86830e3a095418680e10e361b8437283b906f623dc053814902ca05bc02d85e51c723844363c95b03c2054a053c8fb05aa229c0d685b709e213d4070871b0dca1b1c6fb80a71bf523de0d6871b0dca1b1c0da81b311ee254c0538e3891ef025437186e509d638a4240821512b64964b0744eb812a4dd40f9907d09d60692479c1ad0e361b943638e751cf2029e22b80a68b6f23ec07086e505aa16dc47981490042016c6ef871b0dca1b1c05388f691e706b44538dde8b6f37f447d86830e3a00a412a830d01c20d641ab82d50b6d235e15382991cc116de04a8ddf114e06b40da81b31c7e38ac9ba81f3034a41f473d84eb8e361b0c36486e1077205a41d78b9d247d055e8da874d243d00a601488d702ae12f4479415791ae00a40ab82f1122613ac37186e513fe03e40318dd909de3fdc6ee874d0eae20cc4a0880f1baa02346f289dd2956141c18f8de11bb6149c42f844d0b6e123a4a0c51909cd13ae46b802902ae0bc448980e10e361b9436382d5140613c427a84eb1d09235e014815705e2244c37186e513fe23ec0148ddf0052055c178891301c20b5446b88f79d2613cc74348d78e361b9436384eb814e06b445340a789ce157427580e5014e068c2ce41579ca600a46e6803b11f603b41ab80770eae20cc16a88a7035a055c37186e506b213c427a8e511c9a115c46b84891c9e016c2818ded0a4e06cc2e7907d1c39235e03880291b9a00ec341871d061a02540ab869f27ae39541fdc5050ba2265a014c2fb11ee00a41fd84a7097a121c72643fb805223dc46b82fb05e63914046815706b20d443418941035a070c0e48e1d1bda00f408980710122018c34f851d27ae01dc9869257140a39543a681dd1c0e392c28287750f02217c0c683fb0299250601488f705f6250402b8e4d295627a24a0c359237100a647b88d705f6055c03980e10dca0d6472784b3104e395c01484d313c225046f689fd80a605224a0c6e30dca5874a11865b1281278617d8e4f06b2055c46b88f7104e00a4726844d008212cc28182f31c8a024403181ad0386072470e8ded0226) (q (ReplayFast.packedGroup 6 0x124c22584510ab61ef200ac62b0a22473c8ef8491002a49c248bc0ff06460a7425987cc922707e4796490581f6079446248fb80463cba47bc5031e550e861d08f1d0f4e1ec43ff86890cce23ce8248f288743146c102806b1b860cc49b283d5020e165c78b81e11e2606ac97693590b1e0e8430795c891af3c4c0b38f169197189414f831500ce08dc0068015000e08fc78e8331059a0b4c16a83d506923c543ea91cf23b64d7403c8f271d36232c796851303d62282465c0710a3608149b28f2b020e141c67e81df1e2d2316312829f11420234045800d1e3a3c547ad83d50662547a450c31500ce45049d29193046e08fc78c82d51e3a0bd49aa915b07a2501242acf17021a078c9568f22813b000c006809c8f8718740fc851b00e218f478d8f2f062a0a7c011869301d23cac0838e9b0992209c3e18f28904f023c28087628f873cbc79581071d36132431e8f1b053e18740fc8dc30e5a3c8c3e18f13104e0dfc79295e323424bda3e1c29f0c3a1f0c1bd95e3236a1d34aea482b80fa3a6a413c4550ab91f0e0af87c3024618ca405d2391e251e8e1a58f2e889b4e4c78e434b8a0601a4258880b089a3f5c154829f054a3a6c7908f1b1e3205cc8dd8f171e46078c1a5935d0896003c228940f1e5217543d1434b901611347eb82a51e320aa474d8f2102e63c5c14f8f1b23763c8c0f180ff06320d2c16a850300d2473c409808d104d113622682a9053e0a9474d8f211e363c640b991bb1e2e12b62128f22889b188c25883190a0611342568490889b0c643118503089a221c346444d889a3c9400a8009063203fc405834905aa188c25891db23be21d403c82810cc23a6c78d85ff00a2489478c82d7104f456478e480b8c460c6428187d110161a323decf290f471574796477b9e421d7e0b584b71d351d760b48f1703be1d669ac8f148e7705ac79046c7935621ea323d2ad0bb9183e1f680a903b513ae846935329910eb62a88a5b26910a0e98e86a282a31c3c0a842639e8224ba10ac8cb16a5083607a820c83af337c54381371809065e2d4819682cb14bc6e841518e221c4c65d4119a6ce3f2a070c07b1f9e13cc795407b89ea13bc7944029805201ec0708da702a205bc0b48da11b4608542b0855f1b6e36f4038811882a300a46d880e186ae1b840a883b900f638d40b38e0d01c237cc03582150ac2157c73b8e7d023307e408c415181c201ac03d86c30d9205440b9816b1bd6381414182150ac2157c1d78e3b1c82081408c415181c237cc03d8e3500d608540b3807b1c6a1b0c3648e0d075215842af81f71cee39f408cc51b0231038603d817102da38d203dc02901c21b84372835906ae01ec1bd83b912f205440268163010a052470684a7035a078473d80fd0bae4a3c3cf8833022e149c73b8501295639e20a8c3570dc201ec1bd83b91be60b540a88dd713be1d7c3ce81b504121c6c3718e7b02ca38342f289a3251e0774ad7416593be1d7c3ce81b503c24a3a0a8c3570dc201ec1bd83b91be6082438d82fb10aa391a03dc2090e3617941d6816500f605440b196190102098c4d1415184121c6c2f283ad02ca01ec07086c30d921b941ac83510d0605e4026814904c628940eb82f3038a45240a883a91cf639947128e730bae0ef46264151841205e4026808509d60a3c0a8869f014e133a275c71b0bca01bc34f863d255a3a5c7068e7f1d1a26b20ebc2630e361b0c364871d0d0624f418681d7049256b434f83a907aa56020b2c20902ca05f21d6c07b041200a438d86e30dc20d5c1dc8391075a05dcaf68da90bca36ec4ad85d70ef62f3a1d6c07b04120a0e0b883570dc20ee41c886830e361b8437285e519b2020413189630d3e029e28e80a684c71b8c92940a7a92a18f401a84a480f700a436186c90dc20d5c34182d500f636b472d83b902e205ac1d78def1c1208543ac855f1ba6397c776869e80f701ec053816580da0d5c014897902b6046427f82090dc21b9416a860f19b2129c6dd80fd0bae149c6d8882b02ca1d6c6d089df12fe367c17d8da8814f01ec0b1816b1be6082403d835702c6183c0b5802906a2082438d871d067a0b544bf8e4723f60bc40ed8dd71cca03bc0da89df0086485c558875d23be4924820865128724f8203dc263014e01ec07082d5075a0a0c2758ddb1c261d646fc44eb81fa045c416882b238e1d6c39d843183c215840a943ad8dca05c40268149035a375c7068e771cf607842eb8001202d098e053807b0052368c6db8d9f03c203bc2b081530efe20cc6dd81178a06175c2578526814f01ec10480290e361b0c364871d0dc21b941ac83570d060b5403880a707720ebc1318da31b3e1d646d084310bca36ec2eb869f1b7e4ab408b8dbc84c71b2436183570dc201ec05383b9075e05c413143ab8042127a131c2d504121c6c38e81db0dc21b942f282830bae098c6e38de7036a085454c856b156d098e2eb80fd04121c6c2f283ab04121c6c2f2807106b21a0c16a869f1c0214740118119255a07f413143ab80e21b8c1ac868305aa25fc3ac82151b9a157c9d58de1040a44ba141cddf1bfa1d6470a42638412098c08887591f4640546f042639c0237fc08bc55f1359029e01486c30d920d641ab82d5075625e46eb8e0d0eb237cc0268085099a39ec27a8e7480f7082438d86c30d920d5c17d807b014e) (ReplayFast.packedGroup 6 0x3c6401f945b051a56b403a861d0c7618f478e91db230a3c9c4ff93030a1e3ca4afb8f2c92933a6c07a81dd1bee3c6401f91d700ea3c543a681ff0eea25247964df781763cc474d80f51be23c9c25c8ded00fa3cb43a681ff123b1dd44bc43479d3603d479181dd01c63c7c18b842505520d1c1bd927923910d1e74d8f23084a0c5c07a94431e320d1c16a82d71d3a3c7205dce9b01ea02ec78a81ff123937d645b8df3ab5a023478e4df181c618f49c24ded81ea159428788991e5502ee05d81dd1d36022c6f88f270c46144425c873d1bda0a9c1208f189be308240a58181040e022c05d80e51d36370c6f8803504823c6425282a70c7e22dc8c2850d2bee3ca26f8c0bb1d362a1c6f6c1150116077407187668177038c74d80bb063e0c9418c8f1d1e463c7c124820103fa3c4c78a8ded1e3200fc15391d71bdf0dec1464deda31a10549b54deba282217c00394089b9301c401180e926ca0c4419a832b1e3a3c6c78f823f1b920a043d887ff2542199c6f4d4ab1e51379e19184ff0d1937861448dc30c7a18fc79882651e5e461474d8de12a923c4a6f0c2411e3200fc15382491e3a0c7c0468335005a009c49880e909fe146c7968f2b03de13244e7c0f9245924c60fb82051e2e24c479642658492090419a85fb005a007c49780851bc23c9c24c84cd1e5e4b1c30b962f02f2099496289ce9bc3007c04284a704923c74798831f051200c430e85111bc2124c6f38dd91e25379e4978f1703c24bc46f2c0fd1e5537860188dd91bbf15847894ddd84923c741208f19006a00b4013831f1e62367c9568f2d0aca3c9c6edc63d1315367e18f8f3106263c7c3ec8d9e9bb308040af4dd7ab5a3c726eac5171e59372e1948dcb051d374e07e84311b9f045c419877e9b9704241948f210762505c46f44c38216495a24fc4a70986127c22a8f249b93008c31386251e4e48a47984dc78c3a0cbc78e83291e3e0cdc7988065062248cc9c34dbd884a084a6ddc32f1e3a02341948f1f066e3cc4032831101fe141c3b54db98ffe1a326dbc3bd032136d60f6806506fe36cc40991d923be00441434db3801600349e24db1866a112c78d42bf8a1a0afa6d7c1e103c6275e789839d1e451f6631e8f271e5e03ac06a80d101a603344eb8e9b020e28847958f171e3e0c4c16b82a506921f64419811693af18f47938f2f01d600fc25c82a700f21d544eb87d71e3e36b61898dab85ae0d224ebcf2b13ae140c2838f270c7a3cc26d3c5651b4b1cb47964da3873a057c09194f293af042c78b8f2b007e3cbc26489d71359367e7958da301d6042474d8f2b02163c5c6cf8f1b01a6369c7938da5051d369e0858f1702123a6c0f0808d00c63cac07584b311321594ae98f2d0e9a476c42f89ff063e35ac7914da5806a03542524da38a02140c6d0cf292b523c9a6cfc08d03c20c6c14c88b727ba14142838f231e5a35ae3968f3099fb0c4c16b83472432480265dc56511ad1d660f781e51e263c5c0b387591d35320e407897f2216440c793861d092612e47974bcf867a0824041810c973b14149114ab1abaa3cba543c5071e5528be1ea90c494533c848dd8f18944301ac08480e8943328342cc92f507ce06aa503c1e3062e217a4ffc08d063a204a040c08113fe27ce0b48f2081033cac0b5806d0a0614042838f271e523cc404b845d2b5244cc4f986ff0c7a0204a7649ff9d3605fc1c88f1b13fe280e1508f2e93ff3a6c1bd80bd09fe370c0bf839507160e3c7918f2b0a06131c793807d29321d3430e91b52bc527ce27f80970a0614142838f271e5a3cc422e849d01064ab24f4cf2107223c6a22dc45b26c1278679083911e25277e41488b493bb1cec78949d989221e8e3138f2e8eb312bc0348f1f01fe0a8c01f80790e9a46d43d18f1b062a08e448b827f1e620dec28f85191e5a3ca49bd81ef03d61d6478947a3895e3c7c07f82a3007e01e43aa87d70e9a203c3d1861d13b23cc428f85191e5a3ca42ad8a1c93b33c7c15180ff06324e4c1a482d71e391e8e9178f290a321e8c79847a1820e49fc74d84af054600fc4d645b7849209041828f2b0a0601a416a892f1e2e03f43d083e9061a1c7c0ed85b7086a3c8246bc15f1e2516de1248f1d011a092c11b80311e460f6446b831d03461d942db8f148f4309241208305005a042491f8329282e11c2132c24904820c147908173042a10d490e424d8a0e3cc210ac24904820c140848329282e029c96d830c809300b41208f19139a092400f80851e5e093426686172c5e273c91f8f2500923c7411b821505aa09943d087b913b207dc0f98f23057a3c524eccf2b1e2e175c5a985c70bc508561208249003e3c644e680851e5e093426686172c5e273c1948f2b06ba2b54053821b1e2e1a7c2eb871f0bca08524e7cf1d1e323c7c18282d7139d273612682491e3a095406a81091e3e0c1416b89cd099a3cbc30b962f139f0a9456a49cd806a12724dbc49d01aa02124d6c0f900f126ae07f85268b270ccc28c84e723a600d42c982d320760b324d4c2d724c9235e0f181ed11ad268e1c88f20931f533c042497f871a3c824bcd1b71e29113e228844f1e4e3c944b1c4cd01b10bd61e882f522a9256e04693f492a73c7449ed3571e2924be0b98f208f7b0a7c797444b8c56144407f89171d363c840b98f17022e12bc41691cf0922))) (q (ReplayFast.packedGroup 6 0x1dae19180650a0e054c3b54027805a009c0f781e103da3cb478b8f230a36281247dc31d1e3922560f691db00ca054c4ff8f1d0e9a203c005801310be0c8418b8f1b1e3e23ec74d93930c3a18f444a8f2691f709246e595ac889b07b40328153001223ec3a691db101e1dd40a6800b0026215479880a71e4e140c44a89ff0c3a113247dc15311df01dc43ac4c91e5d00260f6806502a6000c0048005007e053478c877f238e4e3c40c861d112a3c9c31e8f3110ab141c19288128c7305a478b4595853a25ea25ac491239e20b445a44ad82a612b408b8f26895b129c13e88b51e5909f622e84a70bae370c26b89ab0a0e3cc480d914f04fa165478c898b0c72091cad9427d841201c419e8f2f004612b442a827c895b3cbc152802304aa129c03884cd1e4a58bc2568f23179e4ab2256c8b30faa21d4330861d11dd09f6104833d1d36043415192ad095a40420fbc51d00220cb447d8a2083bb03d403b40dd811a0b5c8c940c1a536117422a80e11e4902ee13285e480930044188831914423c7a008c0491d3600442538f2b01a2036425d8f24809312d4008cf2b0022037479385011bd1004679581dd03ee3c5c0088f23040207f41028f1326c63cb42af814f04fa1dfa008cf2b02a602ec06081f71e2e012478d806703ba0c840088f1304062e74796401180923c6c0338f2b02a603040ee83211026477c1bf828700221d02060cf2b02a6012478d808b01823c540fd81fd03fe3c4c7918f2d0abe36d2456c75704fb20cc45a41f79e56054c0248f1b03ba07d40f981f7115a3c4a0a9c0f901fa054a05dc61d01ba3c9c05d8e9b04fa133479280dd1e4e23bead480e084fb037479380e5094502ee05d88ee84f34d9c79440bb80923c6c190827d04f23c8c4fd80ba91df012478d8f2f054224c4001891281bb23bc79580dd1e2607d478b82031e5a17542f184af0ab63432477cf2b01ba3c4c0fd8f15011607740248f1b00ce07d478b80fd04023c8c19082031e5a129c5ce48ad9e463c549b1832106fe37b2218c82d0a4d0376795850300923c6c2b080dd1e2e24bc0f981f71d363c5479180f91159037679580fd1b9e012478d843101ba23ba521c73b1d3527ee8d1807c9263012478d82a112623cb4265807d0e9a476c3ba8fc31e4608040fe8f131e2a157c9b189fa9227012478d806703ba46f40458f1503f607f44894979a7160b4a498c0491e36077410182051e264f74791491390163c8a477c37f1e450b7616984ed07764ada132c71f0d4d085607d80f702a73c5c4978e9a81bb077410081fd040a3c4c9b193fb1e5902ee10081fd12f23c4a024c04901763a6c4d182148177037402481f51e2e03d403182031e5a080479180bb03ba01d48ed81532b5a3c744ff824b8a0a3caa0a9c9a30091037602480e301ba035c6e1803f00823c647928241051e0a3437f839b02ba116a024c0bb1e260b74798804902a60994125479592fe3c8a0a9cf130176077474d824b01ea23bc0a9913d0ea601f425ac4cb1e5d0b7625a80491d364f9478b891304823c6401f82491e3a023405d81dd1e2e07dc791831d1e5e3cac26480f90a0a48b2125cf1703ee3c8c0fc8f2d03e63c54071824b051e0a3425a861d06f63cc48db877d10ae46fa125cf1703ee3c8c0f98f150176039407180dd01ae37046e2824b0482092478c8f1d07c20ef4110821b14862c140df87950f261c5c40382dd159251f418248ef8abe3cb44988f2e8093085405d80e511de012425a8dcb0d4923be49781791e263c5c05d8f270ac223bc79685d30bbe2cfa477c21507120e3405d80e303fe23bc124939891df07fc78a8f231ba63c7210ac0bb01ca038c14695ad0496012478e8f27042a3c4c2b088ef040a07fc7918f151ba70f841de8b0891df02ecad680e3051a092c07280491e4e08547898561125e3c5c79685d30bc62cfa10acf1d040207ec1018f231e2a0f8479683bd0ab62c2205dc2151e261cec05d421591de085405d48efab5a3c7404680e3051a007c149806501a202ec49780851e2e129c477863d1bc23cc47958f23063e141c07e85d7257e43ca477c0e3051a007c06880bb010a129c4978f172b5a3c7404682930c3a077479385611e5603f4281849311de205418e913d1e46053c0fe9362842b0854068828906f624bc78b8f2f1b963c7c1528f19009e1da413885f32b6613346e94215925e3c5c06880e3270a0a3c1498f1906f63cbc1528f211e3e0ec41ae82151ba73c9c6e98f2a81773cbc74d81dd01c6370c49882a705523cb478c8f211e3e510c1c8838d07120dec1c98f131e4602ec78b81f327023c549b182f1236e3c743bb877d077a1e0c3fe8a27032241bc794857d2a0a3cc2498c203040a07e478980bb1e2d12d6071828f1e5e5254793828d06f618740ee84b502b63c4c2b081530efe206447b8492868f159424942658d0e0dec06880e3051a56b414982411e3a3c64046831f068e24c41328e9a868f0decad68f1d063e0234071828d003e077407280d1068e021402484a71e4e14442b08de511dd37b604587409293003c78e84950c3a4e4a1a3cf2f01773a6c07a80e301763cc41a38949054e3c64a21938f1be20dec30e8f27097237b479681ff1e2a46dc3bf913d10321d4c03b8009112a3caa4a4c34701763cc474d80f51e46077407280e300c6370c4a4837b231a) (q (ReplayFast.packedGroup 6 0xc9c1948f1d1e360b043d484e50c3a1efc3d344e585820b7400a8f1f06523c6c03381211e2a139404583a313f61d9439d8f211d3603d431c43bd80661292160c1211e2a0b7400a8f1f06563c8c1938f1d077a0ca478d823f09ca039c1d1810f0066470c3c182c10322199c2c0401585ba039c09281230066370c00a8f1b0e7a3c9c31f84a48e7b005478d82150e763a6c288875d1e42048478a84e501160e8c0188391052218743af873c8ebb0aa479740158f7a00521bec07d094e127200aca8700ce085427282dd02423c5404583a323da1f5c8cc837d1e46005474d892f11663c5a00ac4e500ce048478a808b0746204c16e80e700661d74793877b00291d76252849d0c3a129c3b1437d81ce034c1988f1d047e49c41be8f2689cb0b7407380d302423c541d18025005602e406381eb03be07a47968f171e464ab44978a05066a3cc474d8f1f1e360a741be8f27096e1f321bec0111b923cba16ec02b09ca207479882dd1e2e130ca518f1e85bb20747988a8702423c540ef88cb06fa3ca43ae802b004a004427280e901d61e5478d806701160e8c08780330062032c3c3895b05ba3c72465c8cb1e4e0df4489cf290c3a56a2465c81d1e621d7401580250022139407480eb0f2a3c6c0908f15074618ac28888ca86fb2074798875d0056009400884e501d203ac3ca8f1b02423c541d1850d06fa3c9c31588cb91963c5c0ef8912919703ac497927f110f12bc3e68e9a86fb2074798850d0eba00ac012801109ca03a4075837d1e461e5478d806702423c541d18033094a127430e84a71e5e3abc34681df110e3c5c8ef84c30502232c78f49138ef6569a40ec75d0056009400884e501d203ac1be8f230f2a3c6c03381211e2a022c1d1810f006600c43968f2d03d6139c794850b26f6032c8f687d10f0e466451383bb05a63c74924837b0842108c8b0834d1e3d1d7601584e50f2a199678d862d87023cba314c57d09d9158e1c78f2089cb0df479187951e36048409180d5179e1d7427287bd1e3e3c8495d843522920d72272cbcf0eba3c740908f15024a1394793851b0a2a147479685a31e523cc42bf8667169d139679587951e362f3c3ae8f1d047e13fc03381211e2a022c1d1810f1b8237144898f310a3e14647968f2903d615fc25784510196204c3b691410f0e473c40e86290c5a289c50e84e5077e158c3329118922708fc27f81211e2a0e8c938862b0f62256c40c81eb12263cb422885171e511efe5018a428ebb0df479187bf1e420e3c3ae47bf8f7e145c01881bd05a5244e27f84af09211efe0908f1501160e8c27f87951e36019c06587870f7e3cc440991cf021e00c479482d30776289c796851b1e4e18ac228877b092123ee150807c8f7f043c018851f0a323cb479488fb144d0df60908f150246043c01883f10f7e34343c3837d0a3e14646e98f2c86fb34343c387bf179e048478a83f10f2a3c6c0928123005600c46e1837d0c3a18cc7938f2f07022c143ddc1e90746043c01983bd12b6064428485818afa13b4794438180220a7c1508f1f14423a6a1becd0d0f0e048478a81e907e2048c0878033006237841be8f29122644c478e857d1b6d0df601987bf1bc22f3c0908f1501160e8c0f487951e36019c09181251b4247b43e08d0d0ff61e1c1f8810f006237046e189131e3a1c9c11f83bd1efe0af436b87bb03220e041be85e70cf216026f0c1211e2a00cc0918d0d0f0e0fc408780311e5a139c6e9cf29144e0ef45824da19b423cb42878dcf93163c9a6d0c98b1e4e15742848f289a1b1efc5e781211e2a07a43ca8f1b00ce022c09281230746370c0658f2b0a0614047938f290c6656a23dfc7bf179f054c7954b0592263c723dfcf310f2a3c6c3df8acb8c4a3cba4fdc5110a1a36823dfc1211e2a07a41f887951e36019c09183a30062244c78e823f077a1efc15e82c11e420b54333816b1e523a6c4fd895b05324c2c78c49fb806613fc27347bf81160e8c08787bf23861e1c3b281910a2214342be8f2713b3453c794491385a64d44166479593461e5231fc6370c7e1b5a47dc3bb05a51f660198dda8f2b00c414643a392260c44018828d12260e8c79883250f29055647d81548747244c188810f00621f6428e851f0a323cac7938f2d1e52276414a837b095e0e8c789856513a623ee89f8a1c874700c4489831113b20a546e18121024a0e8c1ce8f232a7a23ea4ecc6990fb122a67c88f128fb3244c1888025005600c400880e911520b4c78e831d1e460a3c3ec8a28915300ac1888025122600cc00e80311b8653e4454828f126318d4ac548a9806600ac012801d29f20eec4898311021e00c4092853d02523c4c2768f151e5224c430e863d1e4e25ec4548da492f74d448ac83e092630a5420b93991595244e1888025005600c40088f1b062a0c6c78f8f1d1226238c16649139e360c6c78e831100620b4c1918f310a323ca428e8f2708a2147c7968f2b06363c741908f230192043c1dd83d51e2a289c3c291cf095e276246bc1ef03ca3c4c4f98f168fff07945ce476b8c4a0c8c15082810f621ffc6f341578cce3c72013c0310022235c28381530c3a00d4032802702ae3c6c1248f1d011a0c7c8f688570d12199ca548f2882af009c0a98237005a0044191876b011a023c78e8f29064e090c28a8f1914423a6c14c81570501) (ReplayFast.packedGroup 6 0x3c6c0c880151e2607bc05e8f270aca032c78a83a3021e2f3c8ec808d05eb28bc78e42c18c3a0a3a0c8cf23017a3c9c08780151e2606444e9877f1032471c05b8f1b03de159403283a3179e47644ff8948832302dc78d81911e3e08541bd80151e2607bc01882911b8e0a3205bc2f51e3e02f4793834d1e6218ac1be80151e2607bc2b280cb1e2a0e8c00882c1011a02dc6d98f1d1b6a0dec7918f21086a0f54210437d817a3c9c00a8f13021e0c9c1958f1d1e460dfc1de89d285832f3c160434d85ea3c7c00a8f1303de02f479385650746043c1968bcf238a0b760658f15006600c4046808f1e3a0b7479442f5802a3c4c0f780bd1e4e15941d1810f042a0bd474d892f1e2e0df479891c50062023478e834d21e10df610a80151e2607bc05e8f270aca0e8c31587bd02410d360658f15017a3c9c00a8f13021e0eec1ea8f2306fe274c93083fe85eb085400a8f1303de02f4793856501963c541d1803300620a74090862b1e620b04046808f1e3a3ca419982dd8a320b4c0d084ec8583005478983a303de02f47938565021e4712090d3112b1e1252065c1211e62032c78d80151e26079c04580bd1e4e0e8c0878bcf1e56140ca9a8741095a3cb2090cbcf002a3c4c0658f1b017a3c9c28881e70746022c03291ed10ae18ac34640cb8062032c090821528223c7a090c0cb058200c416e8120858302f447b8f26819700c4065833502d325fc1464121802a3c4c04581e7021e0e8c3a040cb9e4602f479388f7002a02f40c080cb066e2f3c78981e7011601941d191ed0ffa05a47bf84011e3a0eec86240cbab2a060c32086d1025502f62ca8e9b0242187405e837b002a3c4c1d18033004a00ac0658f1b06fe3c8c79082c1017207bc0f081e71e5a3c5c78a851b086e4d5c5028f1d1e3e08fc14e8281236a1d341be42c181963c6c2ca8e9b1406005478980bd06fe3c8c1d181210c3a0b042ca8e9b0c720dec0088f21069a3c7c21a84211e56054c4ad8f1d26ae3c54045914104720bd478c434d8746085416081210c3a165474d829d12b63c7400a8f13017a0dfc791837b11420d34045842312790d3610a88a1069a00349f987d48c730cac1988f1f1e3a085414e895a8197165474d82c1017a0dec00a8f1300ca00c48fa95ad051a3cbc78f8f1d066a08541548f2303da032c9c383f30fae56d22cac1210c3a02f41bd80151e2600c44978f1703c218e42ca8f228c7318e400a8f13125e3c5c0f082c10242009401580110932020c7958f2f01d2054c19c832b066a3cc478f88c51e3518e6019801d136d18ce06a849c8b2b0dfc78d828d1b763caa160c0bd002a3c4c79585070a0a3cc479682c11e3612b61bf82bf8e5a3c8a090c03302421292126c4ef11e5048600a8f130746043c27f851b0a2a3cb47948f2b03de023c0a991c5002a3c4c28d855f1e5902f605e851b1e5a005478984ff03de3cac0a9810f07461454794808f0e8102f6019849d094e048489e8753049a3a6c05e8f1b057e3c7c10a8ab08583141c3ec8f30857f00c41608329057d02f61268e9b024244f43a9877d2332129c1d185950c663c7c05e82c0849b04843bf8833125e133478b8f2b1e4a01ec2568f1f058207dc1264633894e0e8c501863300f1165614e85950c67001c13f4121802a3c4c31c8f230cce031c0f081e705823c5c78a8f1f125e049c0948e9b02423c6c14e83a30066370c252861d0c660a147988db90f61048619a81208ccf0054789810f029918e600a8f13021e07b40a645b98c7a1a922c0c2a1013a22e2160c0151e26043c160832d06520cac1938f311e363c8c78e8f2f0c4a41048cc877d25cd0ef68d390408583005478983a3021e0094015801101d22884075810b1e563a6c78b81e1029a1d0489e80030ea623ba090c02b004a004407480151e2600c46e181ef03c2079c7968f171e2a4bfc093863f051d032e04680151e260e8c087803103da048478f80cb1e360ca40c88741057f2a1c798863d051d06461948169806237ba065c0151e2607b4046806507460dfc0c884ff0a3614740658f2d1e621fec8374121802a3c4c0f68065074600cc0908f1b06fe05a427f851b0a3a4e1c79682c11e6104860908f150252049c00a8f1303da01940188dc30c7e0afc07384ff0a36147414a93871e5a3cc41bd82c18ffa41ba15fcdc302423c5409381290c7e0ef20c8c0151e2607b41d1803306fe05a60b487f9080105a68ef92752081048600a8f1303da043c09081910afa276408780151e2607b40908191074602342be82c102d23c6c1bf85b91e5a019401984a50c3a0afc8208f310f5a1f0c3fd83ff1e2d0b0628d85151e5a15fc79441698746005478981ed00ca05a49c3885700660b0479883bd0c3a453c79486670d1113968ec82dd86f60a420b4c03309fe05a4160c63d094905a6798850d13b1048600a8f1303da023403283a30f0e032c09081691e350af697b8f2e82d313fc01984a50c7a2a1c79841218f121ff43e0878523be08fc1bf82bd04fe0d0493640158066005479881211b9e0b7400a8f31065a3c7c19b8f1b05820ce4791821507463c840b58e9b0ebe05a403e87511e2d0b0614e8a4282430b7400a8f31066e3c6c1998f1d047e0cb478f821506723c8c07381211e2a049409183a31b8618743198f271e5e0a7c3dd87af0501005616e80151e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c03d80e9021e3caa03dcf2f053e019c793862700923cc44978f1706660ce478e8f2300f61e9a060c0671e4e01247988f2f004624bc78b806b00220cdca2d939329764e146d78f1d003e3c6406080e9010a129c2db892f1e2e01247988f2b0a3e3cb42ea815309fe02340338f2700d2149c5ce882f06261e7478f821308462e52060c08d00ce3c9c0348f2f01d6042478f8f2b06260b5c15285032325019e06080491e62019c28e8083094503060248f3103ee3c7c797863d1e360a7c795892f1e2e1cec78985d70181019e0248f3103ee3c7c28e8f2f004624bc78b806b002203a4188833706660ce478d8f1d1e460a7c11f80670c3a0a0403dd1df0faa22ca033c92f1e2e012479883391e46078c1998f1d011a07dc78f8f2f066e3c6c14f80670622085479588b30fa2217c2808f2908ba262a024cf2f004601ac00a80490c4a188c78d8f271e5601ec78c804f048205a401b407b9e5e01243118f270c4a3c6c30e807b01a62734147407b9e5e012430e86231e4e3cac28381530c4a3c6c9c98f1d063e008c4978f17002209f425384cd1e4a175c293807b106214543eb923f1e3e0a946d5427d810a4d6c1d540499e560a1c1e2827d1e4e3cbc25881530a2201a4011892f1e2e045c4168833239e124424984510ab615847948f2d1e26112c28b80490ed90a1e13e8f271e5e0d2c78f81090962054c2888687004624bc78b80110c9248fc08b882d239e124424984510ab63754794427d84fa035428a8f2b1e520a1c343827d1e56528c1d0892f1e2e146c79685d50a2a100481186830d022f446c48d8f04b617ac070895c874324bc78b851b1e5a3cac2ea83a116aa10068bd85e0874314547948f2b01aa0a1e24c80d926cd09f6797802300d6005413e82871e3e0a7c1528f1b1e32013c120803708aa1184ad942879e5e008c024892f1e2e01ac0088109248a288491f8f1d06563c6c046823f0e763c8c0338f1303c60dfc795828702a6477c42a427d9e5e008c008827d1e36528c78f8109247d09f67978023009224bc78b827d1e5a07941d08f23089e3c7c10a84011165113e13e8f2d125e3c5c0f285131e5e008c024806b002204249228f1d179e256a1d0c5131e5e008c4978f170022241478f832b144109f67978023009224bc78b827d018e078c0ef8f2307423c5213ecf2f004601244978f1704fa3c7c10a840111663c8c54388c48803019c797802300d600543ea87d123be4c3c14092bd1e5208dc78c845d009e00da13ecf2f004601240358011021249145108f1d06563c8c13e837f13b909f63d387ad0ff61ea440d8109002a00443d584011e2a0eec8c3857d0b323ca4286844f115d030e18a85030962189c4d5882d239e477c95240c1818624bc78b81e1062a019c7978215004601ac2628b9d1e5a030404184cd092a141c2808f311e524ab413e8f232b7220c224ac31500ce448a061c3151e5e023c061800d1e52117428a84c5135620b48ef92750501113628c832d1441112e78b801103ca077c7968f150a2e28642cc85cc887324bc2eb8f1687ff140c2549236874724bc78b85030a3e3cb425785d51355043e7938f1b062a054c27f844b1e62146428f8f291e5a12bc08787a32b4d043e0f28f17125e156c74d810f1439037619e8f310a3e3cb4034815309fe09041248f191e3a0c4c3ac80dc87233c7c10a851d0a2a3cc4794828f0482092478c8f1d054a1f4a1bec1ef03e2275a197c0790eae20cc2e8852685bb146c0c8c4a502d3115422e827882af50ec79581299e4204861bd8391071a3c4c2268f2281970a7410a91db00f902f678981ed101502de9ba8f14804b0ca40b44015806602f479380cb1e2a005427f850f0a12064479640159e56009400a8f16804b00945e780bd1e4e24bc2578e9b016e043e40c875700f902de05e8f27095e048479880b71e5a0cbc28f80cb1e2a00cc50e8190804b048479881291e3602dc79680250056005478b892f27ae3a6c14e8f1e802b0df40908f3105ba2f3c19780151e260e8c08781e12389048605b8f2d06fa2f3c19780bd1e4e005478983a3021e00ac00883ff1e3e3cac0908f1703c2226474d8a210a2e3ca404791c4824304841be80b71e5a00941ff8f1f1e560cbc00a8f1302523c6c5e783a3017a3c9c3158db51e4600ac4979371087212bc74d8517172a285c14c8f29102e3c6442b82f102ae1a22090cf2b017a3c9c0948f1b0c562f3c19780151e260e8c09081e11e2e24bc44343ff817a3c9c0948f1b0c562f3c19780151e260e8c3de812103c23c5c4978e9b122e3caa1bec32f02523c6c05e8f27002a3c4c1d18bcf06fa3cc43158db51e460cac78f8db11e550df619781291e36005478983a3021e0ce41998f231e3a07b41bf924e865f02f479380151bbd06460c88f28825304a419783291e3e085400a8f13066a3c8c0f68dc6865f005478980bd1e4e158409483291e3e085400a8f13066a3c8c0f6832f1e3a02341d1810f00621392094cf2b179e032c78a8129024e005478983a3021e00c46e1837d1d3624bc78b81e107fe3cc449882dd052a0dec3a043ff817a3c9c018828d1e5e372c1a58f1e86fb00547898bcf0746043c018837d0ece07b4791803102d10ef628b962286fb02dc79680cb1e2a00cc0478f29069b145c0c8c59909d902de01880b71e36064419a8def016e) (ReplayFast.packedGroup 6 0x27478f814d23465712065c0c30016000c1bd804f1e2607b401380eb001e3a6c79584bd272201da061c04f1e2607b401380eb001e3a6c031885f0e9a3cac04e80c31e3e0af479240c3809e3c4c0f6800f1d36009c07580cf019a00546e1809d1e3e3c841c48393017a3c6401f82a310ea48b205ec24108b5027600781291d3502060278f131e4607b401380eb001e3a6c03dca0327b9019e263807c809f0054008815f13d2013c79387a300ce3c7c18a800f1d360a740278f27002a00440af8081004e03ac3bd873880cf0054008815f00ce158c7914067809e3c9c00a801102be02041bd807b1e361e8c01380eb001e3a6c190810b1e2e078c79584b300cd01ee00a80111346057a027cf2b002a00440af808106f6009c07580d5001e3a6c6e184c7009e3c7c0858f1702fe04841c7839507163c6c79194990642078c30e80678b023cba027c00f004e0cf44f9810c804f019c793807b004e146c46b8f2c804f019c793800f1d36009c0278f1b053a01ec05e8f1303da3c8c008807126ca3c7418a8215013a1d343aa91b50fae1e9c1a489a90c3a0b5478c9189094902f679580671e4e009c0278f1b062a003c74d829d002a00440af837b013a1d348da82850c3a064204ecf2b00ce3c9c0078e9b004e013c78d829d042a030c03e8f25094e4a2203dcf2b00f6019c7938027009e3c6c18a800f1d360a7410a80bd1e4a010425e922d013a023c48940bd81ba3c7404a807b00ce3c9c0388027009e3c6c18a800f1d360a7410a80630022115405e8813011e3ca428a80e906663cc4065861d013a043e25391328197013c78d8acb078902f60338f270196127406580671e4e1454794808f0942187405e40dd9e5601ec0338f27004e013c78d8315001e3a6c14e821500c602344ad93871026187442b91db01863c9422a80cb26864814794868b1e61032e0078e9b004e013c78d84a70195030e02084bd135903060f08f16817b01ec013804f1e360c540078e9b053a08540318dea80f73cac1258f2d004e013c78d8315042a003c74d829d00f602f479180671e4e01c428385011e623ca404b92ac80f70054008808102bd019e7958027009e3c6c18a800f1d360a7410a84b30a061e8c39c404f809e0cdca2e8026809f3cac0378027067a003c74d80111e5e008c15484c901d2013c1c88f2706963cc406e851f0a320a547968f2906f60df44f0856502aa287400288190eae0122027cf2f004e0cf402785b91e4d013e30e800f1d361324013821506963cc428c8f29245e20643ab95d4804f3c7c0138f2e809312cc4d64027801e3a6c013861d0182009c01180110c4a189c7988f27065a0c22013c00f1d36009c0378f1b05422454013804900e201bc324872d1f5901260078e9b00de3c6c150806d179e3c8c19080bc804f008c0078e9b002a00446e1802705420a9c78d8f191e4248fc8c68241072613fc1c48bcf08b63c9402492f31e4d0126792851501c1009e0248f31001e3a6c00880271e36019c9228f1d179e1e9c8da874d00fa003c2658e9a804f013c0248f310046004491f80271e4e060c795800f1d3612e401180151b86054c03d8f19231a090437f845b1e4a0ffc02088190eae26b2013c4ff002a146c24d8f2b1e5a030c01c913b0512009a061c00f1d363cac2648153065d013e0078e9b009e03060ab8f1a80f7003c74d84b9007e13fc00a8011260601e4794874d0a2e203c7968493068e278465d404f80923cc40078e9b00220c8c03392451e3a2f3c3d391b50e9a01ec7938511009d01ee0078e9b093e003c41540678646003c74d84ff179e013c793851b0a2a3cac7968f290992209c3b581eb03e208fc78a8f231e3a0f549b582391e31013e25c87388093008c0078e9b00220cb479580e902a6132428e85191e4e3ca491788190eae013c0339303007e3c649c780491e35019e0078e9b05420a9c78d938f1e31013e0118f2b001e3a6c28c8f290a3a3c9c91788190eae147c79684c902a6012478d863b00ee003c74d80151b860014020803f1e4a3c648c6824108b60dec1cd88a88093003c47d8e9a801f00440358f2f0046012479880c1001e013c78f832d0d2203a2027cf2b001e030430e80671e4e01247988f2f004601ac0088503096201ec19b80e90a320e8c794882d08a2568a007c0c100923cc4797802300d600546e180d302123c7c79580c31e3618ec00782a51e323c84027944304820e2401b893108b6118c13c400f8182012479880c31e3618ec31a8f2f02123c7c79580671e4e12c4281892f1e2e00446e1800f1e2610e44d588310fae22cc6d18f22801f030c78d8f2f02123c7c79580671e4e12c428180eb01821874034892f1e2e01ac00a81e1021e26ac41688311052473c3eb849107fe124c459800f08a23c94791885f1e5201446ee9554821f03040248f311e56042478f80eb0c3a019c7938f2f125e3c5c2ea8f2d021e0c5c15f410f83c212c42818069021e203c42f800f0921043e0f084b10a0621cc331856f25e2124a061c0671e4e3cbc79581091e3e035406980230702030a060c0671e4e3cbc01180c11e36043c06980d502120e0478f8f2b018710e4061410f80ce3c9c79780c11e36189c0248f31004624bc78b806b002201ec78f832d089a3cac0748f290a0612c428f8451096a3cb203dcf1b00ce3cbc011806b0022)) (q (ReplayFast.packedGroup 6 0xa7e8b0800c8537078410742878da60dac1b4894b0df10a1637d85c50d321cba140c44508864f5c398427f834606a40ff859a84fb117c24e4279866a4ad213bc4f509e643a2139c3b12735093637d8732849748f4399424984020cd4210423f898208e650891dd03b9089e947919f008d085606680d70469083644886b50c0d009e1f4802683ef046c0d241f3823607cc0d241ed8cfe2f320c8c51923d1037612e80dd06f1060e3418f3282d308143f541578dbe44820a9c15302ae09dc0b485d51d9d05a682a82a11da1055e13982a705363b842ea8ede82a7054c81990830baa42020a9c15302ae0a6481f85d52161055e76185d51e21054e9d990ae829b1a0c1ab86a6825311bc7f041218d6a444a064c6eb0dd2357c06488e71ab9032637580c9184634fc33a8d6081bb3ddc30540cf845e178a065c6830d4d03263758b3c8017002c7c08f6505ae3dea063c721088503161f1844481871c8c22240c183fe543205fc6cd0daa0ea205ec357088502de33b84e309ee3fb204ed5a52c1603a2040c06f017901ee1b1867504c2581c15b944d03660dda03ac67f0b21019e23c85530da21be2027d135295d00e632d8b3e804f1a0caf5402587ce1b9496b40158e221b74a9640118da61b2c1d3400f8a0a07c442f400d87d6111a005c00b216e0b6c836400b85c20b64832400981fa4b22003c00906f6020478d804f1e26001c013800b231a3c646cf8dd68017003c03d800a8013020478d804f1e26003c74d807b000e009c07580150022002478f8313062e003478e8f231e4e3cbc12484b92baa027448e874c8013020478d8007009e3c4c01380091e4600e478e8d9f1e320904012403980123c8c0408f1b00ce013c789800f1d3601ec01380eb002a0044124809d1e2a475c01c803f1e320bc41354009804e3cac0408f1b00ce013c789800f1d36001c06480c501d60c940048f3100ea1d3444a93d8813b0f549ba9355230e16a43074081801e3a6c03d8f17004e03ac0408f19243e1d5c419800706423c8c1918f311e563cbc26488b51b49020600383151e3e0c6c78e802701a60bc49924067804e035406980cd0cca001c0078e9b00ce3c8c18b8f1f1e5604a4061407b800e009c0858f1f062e3c8c1898f1d06323cc418a8f1b0192013c789800f1d360034793807b0e9a369c641407b804e042c78f800d1e4e001c18b8f23062a3c6c3d08a28801b001c18b8f2306263c7418c8f31062a3c6c4bf910a801704340134007800e031c0278f13004e03ac06a80d3019a003c74d8a871e563cc4282800b1e5a3c6c3968f230c5a4f72005c8f71e4e14142838f2d1e6218f416e40078016001c78d800d00cf25fc0078e9b231e0272006c04f1e260204060808100ce1d543eb874d101e013c78981e71e2a002c0038f1b001a01ec78f80b7072e0e7c05f8f2701963c6417a802701d636b2065c02724fe034c06780cd002a370c12080bd1e4a0b041ff40bf804e49fc0278f1303de3cb40f38f151b860b7497f863e816f009c04080670e9a1ee40278f1303ce3c5400580071e36003403d8f1f01d6034c0078e9b002a004405f8f1d016e28a205fd375044e4d5a05bc23b19f9020600580071e3600340278f13004e03ac0078e9b00c646f4002803f0e823c641bd8080801b02340458f1d145e3c52003c00b009e3c4c01380eb01a6003c74d80150022003406e8f190472001c3a687530f7246d43ce827f06f63c840658f1f19fa3c7405f8423086e3c5c0f0820d116e06b404580b6817f003c74d801101ba3c6411c802701d6034c005800d000e1d348da827f06f61ee40658f1f19fa3c74140804f1e2602fc9ab93cf03ce3c5206ec00d004e03ac0658f1f01ba108c90d8007801a009c075800f1d3601d40338003000d03760658f1f001a002c0278f13004e003c74d80bf000e07bc0f08f2d1e2e49fc033874d236a037479389171ad50376013804f1e26078478b927f03de3cb40f38f15001a035406780cd002a03741268f2481bb017422a8037046e0a0430e927a80cf009c0278f1303c23c5c93f80eb001e019c74d400781963c7c006804f1e26009c07580d5001e3a6c031885f102646f49fc874d23be001c03e8281094e123430e84a31e4d02fe0278f13004e03ac0078e9b011a022c05f8f1d1e2a24048d240cb801a002c0278f13004e03ac0078e9b02163c5c0f091a51e420dec21a807b011a022c4a9407b809e3c4c013810b1e2e078479580eb001e3a6c031885f0e9a019a006c02701aa034c066862c8017013c789802701d6003c74d8f2303da002c03d8f1a8017013c789800f1d36009c0068f1f02163c5c005918d1e3237d4061c00f1d36463404ecf19054e3cba006c00b001e3a6c00682a3053a030c78c82411e35003601380eb001e3a6c0278f131e4607b400693dd1e350036005800f1d36003401f8f190103090401380d3051900360278f131e4607b40078e9b00c6009c07591bd00163c8c0278f13004e034c0468003001a3c740408f190486030c04e874d236a032ca218f1a81970dfc13f40c3804e034c0078e9b053a0a3478d409d804e03ac00780751d350206005804f1e263c8c0078e9b0546020478d837f11e902066f9800b9e46020478d80c301963c947958015011a3c74124808f1e52009c06793af1e32002c1bd804f1e2607b4075800f1d36) (q (ReplayFast.packedGroup 6 0x1c449a80190b5647e403540198ade0062477c677209d23a6a52832e91af0f8c53948cfa05e41dc2ea907491971c4416042999f7a3a9c14c8fb6916f122c058488b8b4e28ca3acc3e727dd1d46281848e8c970fccab7910489f319ec69f406f87da0c1a036c677058101ae03888b70eb20ed4445948511fa2534465888b04ba26ec12c89250d0a09543a8806f00da01ac325956527be1b4c36589bf075e195437484f8919722dc3ac894d076a521444588fd119626fc3b3889d0fba479c82989869197222c37f93b11376520c32d92968eb3222c03887591faa271a462c71111210a861508a5a917f19e446747598eb222da45cc1e5041d22de0389127116e3fc4036806f074a0fc4a4286d90412222c3a88429100652944e148b780da01ac0be888b12e60824036806b02f604b489394850dda1d44037806b129a0d848c0942925965332457c8af0aee15c44e548af936a15ac4d8462ba0e218ac83d407180e201ac26a475180d61d42454c05b14c5228636b83d72b91195e45086571b2e197469846578cae194469648a1965a2d743278b6091331ba43768afe912b34ac7a98ba68d6f0cc435b48898b5e155a443c10701b2155a440c6e5023e152c02c48758bee090430a487386c61f748f3889304aa179cab34819977a2efc2b58bb28def3e5c99f8c16809b0134042462d8c7a127428d89f7093a035431e86a5010a013440c862d0dee1a7c38f887281e32a045cc409f813e03c2439c55719b1215638c869e9057024c915409f813e06d40d78f38904f1f3c331481da08e175c87e481b899a462a40cc051099a0214319c455099a18ca40bc3e507b105562b28154901716ac2ab453d828a154a29dc6d70a7a14ec01b47fd8ad615d459f47fb8a0e149a3fcc5e503f217723ecc54b22551f56a1589eb0c311f4e3908673082e52dcaa68730821b08bc08647d1a5aa1cd23e6c6df026e4cb23e2c0951e790f4e2af82d884df07f41e9826e8f8710243e0c3e307b11efe0de81fa8f7b1ef4527864d14951ef6328865b15811eee2bb85751749174e2e985d120891ee6130892c8f63439c98d90a08f5f1cc49eb87328f5b0234189881289cb13941ba475f8d0a1d7ca18894a8f571b3c36986428f534c5c5ed86791b311e9e12e93d30ca2522a3d1c2f90d4d15b6390872307da2aac2b68aa111d223ac2b38a13156d15b61f6856d11d223ac3d0c7230e42284a3cad4b123d51e2637e85c10e651e1e20e8c568adb15b439088de8adb0fb4560856d07da29bc1f28a7f06c61c4c8b88677158515b61f683e514fe29bc5558723025a52c43778ab706c61c4c557852f0ada2a545118abd0cf60eda3c2c1870e791dfe36d88208efb07fc0d3477b917645cc39e474b87e61d2c39e476b8db24fb23b4c1070ed11d8e3b18c110cbe2bba3b3c6e90caa1c123b2c90b08511d8e32a946a860b0244182475f8ebe184a3b0c033004205223afc58b04d2186a3aec1872a9647aa3acc70107711d4603884d513411d268ab89ea837304dca5681b88e831c4c1f992068e7b0fccadd44f786c6097427b473b8da60dac50f44658e461c842328618864356dc2aa431d86420c748434739a036166a35bc6cf0d921b544bc468d82463762345c27f0b41051609e8145006d199e0ac8ef6889f077c227423f808208fa08bc0fd022d19961f594d48cc719e4abc464b85463b8a31fc08d2bdd03de07b95d4833300c40cc463b87d64c82256c0e3095918e60f487608c6b0a749bc4249873a0922316c109131d113604b844c8c1f0244920460b81da57020e9c35703a516e601d90fa8b6f156c75644a3835e28521e5c683094507ee2d383ca83e707040f941ab83f606aa2cac67d1101164620c8a788b0301aca0f45638d06553a289c36d1a0114462d693388a1b1a0cabd44f78cea4f2a276c67b18d5139636e86b6896b19ec3a44199803a0662258c6df111112b62088b7e89470fa4aa8449f87c6274224dc36926ed125632c94928923040c98444638db21b7c61a446182064ffa060c5990181016602c917c889f03bcb0a42d983ce573a052c2d90149112e22584b7095e12ac782444b8896130425d8f08889743ac2638f028873051c09f8c54886f0cd414942799f5a09e43f544218c9a34ba200cb390cb63542197cfd5189230ac197856f18750ffe35f83c2875716a445f43a98d0657ea1d1c35b26650e863479440873f1724968439b810602a4086439589ae49ec26a439383021682139c3eb04e50e460a2847b0aa50e2ea1e87c523fd0e26239854e8703061c505437d825a550a1bbc5e92a550d2e37193d086930fc4a5943478db6193c2f4867b226e42a2197c32f0c960cbc4b4896d0bc61a9c34f810b043a4c7219cc5ab17f90cce372934c865f0cbc7ea8c490b56307c2b58c2a865f25b44b4832f06121792197c32f0e3e1792197c5c70e3e25a44b6832f0d2e1c9c04e432f846208242e08c33065e0fc4601868118821b6c4c1432f8d02310433987eb1faa46546228a6d189102f61f480bc837304dc0dc4323a8163ebc44e431b8146443c17743158db61b746814309ac1a1a9a17ac33505290b762718b930cd104a62f4812885030a0439942d78dda0b0636c91f2857f159c5e342bd84ba0aa636f88970e2e219c3f2962d0c110a9e0ac83ae854b34fc58342a18b5e076c0e883e72b09) (ReplayFast.packedGroup 6 0x24d449248f78b3630345658c108f2b256c337c315058a19bc3ca88210b561fe447b86fb0fd61dcc20b809d0046298a47bc5ab0ff21b9481d859b1752270449086cd09b920862cd864d12611e562cd8c090dd63ffc160466f858a0c542d589bd10421fe447b8d290df613763b9809c862b0c541ffccd10cf62fec69f8b14862b0c5433d83150cde0ffc152859b160e24b41308ba50ade2e821ffc66f062a0b1436c859b120613743ca8885113a502c1528a91125a09845d183ff17511e562cd8a6114a629f447d892c8cdf0c54162866f0f290c8e36c83228f2b2ac436c859b0e2e22143f2889d28162bfc5828795160f542c6064b058db22ac42cd8885113a502c57f8a911a7e2ca42cd83ff16452a462cd8a9095ff166c6528ca9159722f45354ab187522912337c3150b361b64442889d0e2e1f9416284dd0752502c52282a50cde04b48f58a9198160ffc608466f858a13742d5859b284e14a4366866f07e2481c10485e4948b298469f8a44862b303c41b8315058a240c4ad4315951e256c65383630db20b142cd8d0f09ba1bac68c83ff0a5e34a418a9118951322f4688466f8b361fac3998ca90cde346a543c6551a5129fe15b948894f31bf41d8828094e709745964a6dac1603a2531c59b18b60b02410c59b10420b02521c52f18a113762d5853509b928ce0c3910c945f14d4a3f4155a1c63f1c86c815521bd28667c490e109ea434a453c1b3114d1f4e37e87d283b316bc92185510a7207622cbc5971431289e5138a29945213c42778f829453433c27a8f84944f3e1c86e84f321a1286650c87329387103ca1689c29153171c39941db8b5e490c2a885570a7214dc24288a900ae076a50fc73329de1cc250cc1fb2ab5285e8c395ca942b119c44448a991521212505ca0b1825284e691856f1a21282e1308bac82ab07bc0888154920716bc4814a058b8e17bcacf89be94070f8c204924b14060d6c1ab897f137e1cc439a86cf0b921f0449b81a500624db2501c447045a26fc35249e98b921cd22f7c35b13d1087e1ad8353043e26fc2f780e893f726fc39849f38812492c0068665042e26fcafa49e992fe26fc2f7486f881221bca71496d910606941b794e48b2717042c942c59faa0b12360c5ad12d90b161628d031a12301c33d86c093c31bac16049dd820a02ca162cfd50589220633b84e30bda51b200cc01911011f1600c87c490570064415453b803214ea29ec0190a79016600c80588f5f00643d74145803205123afc0190ebd1e8600c87a08ccf0064333473b80321cea21cc01908710a0600c828086130064184428780320a1a4ecc01918a90a7e00c829e813b006404e445b8032116a4ebc019275d191e00c86468507006414149d3803254ca2c5c0190b15274600c93b4939b006485549cb80324f1a4e3c0192a1d0d3e00c834e93870064ad049bf80324c724ddc01927ad088600c8220880b006420249b7803251d24dac0191e1508a600c82289363006499849ad803253e24d4c0192a01252e00c894a9347006479a49a180324dc24cac01926c9263e00c8a0491c70064471498780324c32288c0190a21260e00c92ac92ff00648b04979803244ba074c01901d100de00c803692a7006488349358b364bf449a492598be2ddc69149058c9a237c54842c5858a3362437d5210e6120de33b8d2a858b3f54162483590de54aa18ac5ed1a550b1648482c51826241418a8d14877f34c4a5f8c66862b0efc48a852b0a8e20d441e916b0fca22ec63394b50b6617046998fed1a3d0b164848953062a166c33d8885112222748b1883712f20b1449249798ad62a224b9c5c1296925b600c8d5a92d3095494b43bf9faa0efa4aec5c128fe47942cf43bf877e3364485c5a51215256e690856f1a1d254e47c8d2c929b4b8c2cf49498d0e305a49ec25d0bd20d84a4e944a926b237c6914917881e09ca152c2a517dd0ffe45591d5030e3eb43f585b307e20ffc505433185a643c41988730904f237c68d46218c424f82410c6eb1a1d1b0669f8b1e8cdf16cc1c04621904e21aa1dfcfd5077d108632d864d16510efe1df8cff1a16347a1dfc821062a24d433d83bf1a0e342427185eb14020adc5cf893d0d06237c68243bf862a0efc7d685b30a5a19ec2cd891709c61c0c2c1884911be21fc34183fd17590efe18a852d0b3619bc2108d331a6217ac271867b14020ae446183bf0c424462210c67b0b361c0c210466f8a5a11bc33d859b1292138c2f592211f2e1bdc2d9886110ce1a1c397916b10f21b9ca94866f077e1b024a4c59b2c4234ba37bc4e30ded24f62cd91f0926b208418a859b1a0634b42968d2b0cee138c461911f0b663eb469486e90bda49dca2248f78caa2c9a410c8f719551c0e2f584e30a5a11bc41088c3225a1c0c93b49318dd20b02497cc07124b15ac604459b9faa166a48ec3e72775166e2cd870f122f459c69949159a1211bc69648fb94c20984547459b9faa166c47d89138b4e242e2e085dc920b586c68449018b821cba47ec4090fd523ee3878d330e1e4cac692459b8e1e1c4468e4593a9c61b0c36684090e6a0f8c4ca94a10b4a164c2cd48f7994215ac64f44dd8b8251fc26e83ac83b755fc0ed48f58e22447200ccfd5003123ce1b0812d230122be118844480e32194462406b8cf6231200cc071290a006403888ae8033)))) (q (q (ReplayFast.packedGroup 6 0x169c345811b0b41050601185a50bba1fe42f285bf046603a44bf959680ff1b9429a86d680bf249403f87eb1f5a1a3c01182050dfe0a2c352805f11be190438f81408517008c14586a50dca1bfc4108643131e288436885fb0bf2135c1c88667028a05da145c6ff00460a2c1958643062a0502307c1871185125e33b8cc280bf0a241458497093218dc0a288e30c1e28844ad826d08f6017a065c02311c6032a4adc6e512a6274a4a4d41712f1249601188df0e3e1e1c01c469380464b6c49286a48737088407488e307351a46349869113ed1de63bc83a6807300e449a865b262924d6597856f1665249e34186a080734fac2b5857500711a4e01180cf13ee177c349492587b2238c8ac4913883a03a2482c7210d4123ee38c86a6873b2b8432d8c00872f008c074923b0d4901fe347807e828317ec489407f80fe1eac1cb87ea80ff241419086ff1f5a209c14588fb0dfe209c144828b0dca008c8bd827d0c821b442fc81450aaa2ddc3f5841f071a0e7427385cd01d256dc242868b00fe050221cc5af0da210e42a849138da217e40a28550920b0c84492868f0dfe24141458641122614dc22a934a924b16ac36885f9112a12149a548278c92190c28d8c868643209c490865b06412486590856b163d244e47d849c920b19243d586430d8a09f407388fb81aa2eda0a0c221028205d247cc029235122567fa8550817710a42138209067a02ea132c2650bb9209e32f86590aee2cd202cc0590aa91a4e34980e890431a4424c86488fe715e432c925a8f0f0a143c3869a8f733d8c28f94408eb30d9c2019463218d0a860a182a0863719fc18d469b8ff229b2062c40301891a6620b87588cdf1a6c34c80e88b0f103c53c44d98ade2d0215ac70f19910ace15982b4881b1034074440586c247421e3c405138d0e4e29693bf23d50c8e33d8716864323e468143158e3e1a82181c13723010b1620494e310de44a40ff921d093d076e1b3820303fe25ec1d74027a8c20eba005cfd5058a1b9418a800b1a5a076c20487eb004e0c0c12f849f1a66304c1528c67165a195c6ce42a588120f8c37e8f6306425102013c00b062a0b146968027112a347c6338c131a660d842718a7306e61f8443f89491e7d076e1ff800b862a0b14372800b07c6102415283030f2a076c37e8f632882431c190d6011fdd076e18a800b0cde10243f582a50642166c36c8891113e502c3dc81da86430c5400582a507c619bc204924b0db2166c5d3889122c6303c53c94d918c10c0e204924b07c61b942d587250b26127c18185ef1e6e44240d281f706410c0e20483e30b8e580c39a92dd088d0a9616283150016102490e96030752280a0edc6d90b3647c4631400b904219ec41086d9062a0b142cd81db054a510444a911700160c0c4558897112247543e5916306460e4c1e38fe312490f1e605807b1a390e4e493892517450c8e4c4892519450c0e18a88d3124a2a2a152c1db10421b6418a82c50b360c0c19188ab23aa161c1b282a517c6302c29a85a7065e17ac15b8a01078e13641c942a59746169c15245878b3631745f08b7d0a6a169c49043238b36328c6258bef0a6a169c4f34303858a009c3418ca30646209a152c59b16d62e8c29a89e683b7208436c83150b360a940ed840f1ec651043f585b30d0e225488b8303030e225c1c088670d761afc2c387f3065e34bc13092348b0f1aec2c38baa86070c5444a94410d0e166c0058a5306062a4a005d4410d2e1a5420782c50dca16bc1f592dd001a085c4c389b104da008c0058926912b103c1fecf630d0625c4184921c83b70a9441086d90b3622540ed818707fa22ac8ea95bb07e21fac97e87b98b3630445f18ba887fb166c5f087b916f9076e15288951042166c1fe81db14a62f8c53041db858a0c541f5814303b50ff636c859b16fa22ac632887907f9225618a82a510420b1434183a9120a061c47d86ed112a166c21082c091f70d5c1f486830db2166c5f088ab20c2475415888fb10f524162cd8a71120a0b5a44ac68f1e7d0a9615288208673170419c4837856e4c1a410c837104116f637285bc9043329c4de86d9062a0b142cd8c0f1042348444a8a8f115645ac4898d190a6a24942d389e718c1249637e8f6307620e7c2e5897f13a1244e46e8d0e912b1b644898ba706c60b142cd85af1a560adc830889503020fc43f58d290dd251142f684d909c644644ea8d1892270d8c162859b004e1a0c1f48357075234645478187115641848ea82b1078623ee0e9830b07e249cc081844690430c5416285898b5647e21dfc4e30a5e061c8b68588862b19bc41083151a5a1b6c66982c50b36304c1df87951a4e2a541058717112e1f9443388fb175a282ca298c67082e52d48ca85b30d0e34cc42d82b909de254247dcc13077e1b6c2cd88ab22d61a0c1f295eb1a3e349c68a85b51fda34ca1dfc6db1392166c2d5891311ee345468f84dd025a14bc37e86fb077d23de2d594270d9a1372410c31507ff34b433d8c1319561b6c2cd87170fca4f4c5964315862a0ffa3cac3a904bd13763fc84dc862b0c54337c67b106d0c5618a866f0f2a1b6416288fb126a208447b8d3f0db2166c4928a6b07e21fac59449258b362e945f18924926b0b1447d825f148923ee36c859b0d060ea438b888510122274a058a4511f615bc544917891f7) (q (ReplayFast.packedGroup 6 0x1d8e5f182611c91050613680110ec6196caed814114ed1d8e5208add15fa09840a0c0a31eb901d603a86d90282196c03d889122c652bc32f858926e630da32fcc1b0ad6309a0a0c1410b12100432984e597c6136626c8b5288032bac2b78ae6828305045ad832f149a10041b0813708de13920a0c6d90e1e22448b1814115ca2f8c59a4141828229244518aec828315d45e28aeb282a050457446538e261c3c47e8b1080f71c4c38788fd199101d6329870f0db21c5c3fb87cf112221948b180110ec6197c03d865b2bb62fa453b807506e60de48f382b10d7e0d7c0968c4f24860f8c64283df02b30604461407b8e1e290456e8afd04c217ac03d807506e618341bc8af305620d7c233812d07c60f7c1ec8553268a05623b1c70f00221d8c32d95db17d21f3453b476395ba2f1457e465f80222bdc63746538022325432d8b008bf70d9441b453d8dd61bb463e42a7854e1d8c29e859b12420a9c4b6895b0cbe19dc32985ab0bf5197e1538b2b0caa34ba329d55d0ade344432a89d08bf71b6444889e722c61b44a1a82552acd14f6490853d120617ea29ec9210046194c34185fb0b5614f44b645fb854e17ea329c2a7098a12fc329865f16be1c3c52549b786ae27ca39cc5a50e7125b6153842092bf4ca400547398d961ce2490c2a71241256e0088af50caa318a153c8e7054e002a49cc28b24851fce33f867717551966104812d037d185e2e0826f0e65164e1f186fb0812127c2c994e30e6215560ff896c8a7b50c4ac88a6114c50a9e15d82a689733be477d84b921a90a9e47382a6864325fc35242a7854e0c8448187f28643196426284bf0cbe1b6456a8b5b14921c3c4af42a791ce0c820acc1fd2211017e4ec864280b3110c222821b12fd00460118011048a017c340959111ce155437e86e300b250c413483a90856254c0a289b5137a1b5c0ac8611054e04ac445841f082e069a122c41d0dfa16ac2df809c80b3017c37e80110aaa1a04985824500b21a7c34a9591083a008c47386e31272103c20b955b0c2e14f430880190dae152499483ef03a247ec35349398dfa24e4399815b0b9901662d3807f0c2201622aac0110dfa017c011855508fe11e423b895b136a1a04ab3869f13821b442fb901b2976056409e83af0256107c20b872d03f626dc0d34a898e261c3c5c747398da2170439c8900950f0fb41a54a7d8dd61ba46144a6d93164a8c39743a78dfa0ec41d34233869e08cc1f4844692971bac60a42878d3617142ee401180be1a0434f8695083a008c473894b002229b4143841f0d4e29e65108394850f1b8c37e861100460a1c36b86810d3e1a5420e88e7127204940408779072924e69c283ae8023252c02f86810d3e1a5420e802311ce1bf437186f90da652645368011083e1a9c51084d280231be4008893902d6135a539c3e90b0d252e02f86fd0046239c20e95670d0217dc215953114da252c23882a70d4e107c074810900be1a0423888e7072929c620e86fd0746103c7b180e904060eba153c6d3054d29b602f88e71241185e8b493328bf3559c2fb86d30dfa103c1d885f8883b107434b91948aab008c30b861b0da217d42fb871f028a1552522c5ad22b924d601a8033004246243428a448ffb1ff449a495b8be61bfc01191e308fe11dca62895a885f10bc3924a6392a60514a134a61803a11fc4e08059ab221b8c01186130da21b2c02c4921aa322984490856b2aed292e36c865f0ca62b5c4af8a4a94c3197c32985711685294e1668327232d2916011894b0b16184a505c47905fd10ae14794bb085516062c0894b09a5280623c853c93ef282c4fb856f1401282e2ba856b1ace195459f40118bee0a3c0084a038cee350a500cd490caa2cca4fbcd3b0caa2cba4ead51b0aea54ba4e9d49f15312746590856f164917ee2bc85fa938f25fc22349398d021b4c49c453dab22008c30986d10bee14f24e0c0230c36185423f858a91ab1b4c46a49bd8dc6008c2c5845b0df117e61d3828f29760d4c2fc49398bee0ebca5d938f0d41235612286148e0717dc0a24329865257422fdc65f0ca62d522dfc6fd083e22a21cbc9392b26135a150c473136d02fe2d2872480bf02fc02f84210046105c37e94b5232a147c0ed89bf01060e5205fc2a1017e1a1c02f86d90046242434a869712161a6c2d583970b7e19546638ab91b2a35fc46a8d4e8b7f2c345ac8a4916b62d2c59a85ed0cee138c0c39312872f054436c864d0cb619ec5af8b37161e1c0c5a640bb901202ea150c05f0542125402f856f0b7d0a8602f85fa817f02fc150869f0d4a1c7c3418b9523524654195839685431a9419e80bf00be1bf439791950d3e08141f8832b0ce61a0c8b49417020a26f41508038937b1b644de89c10caa33ccafe8cc693832c34afe8b16937b1c0436c864d0cb6335c3de8b0f07062c62492c575124a56aa4d8c64d0cb6335c2ba8b3692f733cc32a8b1692eb007405849258caa2cd2345c71f23f10ad638982b48ccf17ec2df856f092917ee66b856f0bf5125624a8b528b7f2d0432a8d6c817f103c1d89441004602fc2df835b137d02fe02f83b101c6086c0ad8445017e0e9438e828f0dfa461231bc9a50a2e0a2a2fdc7010c9a25d224ac6551b11108624a8421092a2a1c59345f9818e1a8202fc3a100bd16fe941844287233aacae5428b8a6a) (ReplayFast.packedGroup 6 0xa4448f8abe8f0b1bb400b8705113a1f7419788bb10c6227c3c288a3106d1e1600b8abb153e151433d820c80d723043768887002e1c1444e87dd11c20cbc45d812d2c520d844e187010dca16ac92194270aae14a4233892d0dda005c382889d0fde218c44f86d900d6274c38a88932076180466487851b01274e00b89d30c0d01ae55d806b15592306443801711c20cbcb1482550dda1c1444e87dd0e0223045008a051146352c8fb957d0a620cf41dc8b390522432a502c8e11386280455a8575153d280646086850dda005c382889d0fba238419788bb025a58a412a89f313ef1c04995948693e711e44f3c6190da2154a4e9c20d2a6d230647089c3138219ec4608d8a93831bb400b8705113a1f7419789d30c6e228c4e049d38dda005c382889d0fba0cbc45d812d24861bb400b870505ae227c36c88c513a335842b78d7a910f27444e986851386238454286ed002e1c041978361230204b409b8cdd07723ad444349d98d76151a4e9c8e119ea238433d89c3150a1bb41978361002e4604160812d026e33a49218cdc93a3238467288e10ade33ba4e1c90913862384a3449c391c20ea44e0d2ef1a9526f604a8091061926c63418f4286070d84181430f944a238c18780e8935b4c9c39a468d8d9e43c43468730933b1c8c3909400925f24bc2bb85711829248623c89211d6125ee380892c92db15e42b88d6692b703e403b492d9d620ee444342a7854e30542b78c188c2f185c36b492589c613ea443c5ab124a221c2f24925a84e05fc0bd8539043a057a490c5ab0bca05b426b49118e0a243e44e86d9294923f62d3903a91c3005c33b874690ef14d499a89a48e8f1bb432cc70f0581192ea1a80170c961d1ca5786588c972b643258b1090a32d6ca578bd8906f354459c87fb84ba50d23a3c6ed286a1d1c14b95108fdb051c09f858a8fb316bc99447cf89c6403c41c4661a8a61982163c2c72739123663d919b1701105624690c283b710540ed43018dbe0c0232bc4091385108621086568f7703fc3fd40a581da0292090c6ad0241084607e82108c2f1b3c30b46b788b21f620ccc03303311a361e886b687330e6434647ab8dbe47c21eac3d52c011d8e36f90c887031c4c1c047438e1e4e52106c6db0419164607185908d2707ac428456387d2158a289c02d0a250b7633b82dc82431c5409040fb81f6281a004c1e500110eb6ac283ac8397040c0e546918dbe5272108c1e50421199e389892c8ca7194ca7046618c96332232cc3f3171d194ea7387bb0af22eca31bc9d30aea2a5a145c28b09ce03949a486368c2f1b5430b947e8c9b005c16046078db2224416088650d5e1bac376860718f5187611585ad2b12046cae546058dda2be2270c40904990e5e270839718d913862ba856f18d10a9e2ba945e842f1bac3768c7a802f085c00b8683054e280410b80170d06138423880cb0cce171ca0d45e188f254c229ec6d50d9e42ec3d544e5935a424a1c4c55107120512100c50d039e1b4436986cb0256080c100873289c30aec00b44958dda1ba4649439d8aea4bba1cbc56b18f1085e00b821701a203540654217842e005c341847086df19dc6c54217802e085c1b780170d06237c4fb436f8b8e177a10bc6830046238c1414183aae21732099c5cb03f500e60688413042e060c00681ff06dd005e1538017007204cc1cb839c8267008ca0d95bd02660e542e3810702da26fc07494270d4a1b3419587ae873b005c33343978d0228021b7c69d0e6900e615380390d020dbc238801709c20e521b7c495072d06761b7841b033a0f821cbc01713ed01d6389870f162100e603a8909007105069f593148177171c39a40758072005c1538133092a05043808011077209b466d86d900461e841cb807501760e741ca808309c21c7c3fc869b09ba26fc20c86cf0d961a9434983d90a264db2270c0230d4e452c8d48a2081771c4c1f980bb0e2d04ce23885c50d2a1c7c39a81330bc1125601191f90f4208c438f85e30d3e10e63968a048073005c01c43c78dd214f21cec39d161a1934587439d8cb61954663414192f6193432d8b1880eb050403a4375991a15d463842578a5a28ca01cc9b10e02249466b8494802f0a9c0088023002e00e437d825704be09e63b986c084af095c34786fb004609e421c86428073005c48488e70071095e01186fb11be1a3c3f584130e321a944bf849910422174afc4133a59e1a92097c3e3078d01ee24c85cc802f239c66d801700ea1b6403d812f0cb62dcc5ec8b97294a0d843f48803113a22f43f6412f80ea1bb451e8ad5158a2b64aff83610e1e3bfc097917080f7005c03a86d90266196c52c8b7300f60d844488eff22c62ed4a1a858922ea2a02099c01700ea1bb436c8a3d15aa194c5628ad9112222ac1b085eb22c60dd477f8743025f04b45669243133a2b4203ac011170a196c56340178e02004403a83b904da0a9c36c83970282005c097832f073a1c3c1a088bd11c104bea5782590fca392438b4017802201d438083b9054e0e5c0a0826d0c3a129c3028a4915da24444878b5b0cc20d84051870f10ee45c477f8f5d025a04bc0998b3504ae005c272924309c21a445bd8f848c0b004403a870107720a9c1cb814104da1b643b1832f147e1e940518793104a3d7430284fb09c62ba4a0c8ae50b4e490c20086590bc9))) (q (ReplayFast.packedGroup 6 0x1a1403583e91576005c3b383cb06ae0d0c438844707e243fc37683610e0a226c3f38385029623cc0bb4871892247044f3476795761d9c5f3856f17c91d9e00b86ed0e0a243c19741f583ea2aec03580170dc61a0429888710af21d9c3f98ab08ecf2264556867f0ecd21c6298806b0d0207d455d80170dc62b2c382889d113e21c4a8d8ab090e31b6444c867f10e12b167b090510e8a3ada558cac515a21ab43748ab095a31c1444e87dd29921ae416047678dd21b643b382c1113a227c2cd857910e12b2e37486ed191921c67d788c517e621c46174ac5958a15e42cd82d716f92b165c186ed27e20b5c096871124862f2244ccb6b0af22dc20fac0170a6222640fa8ac505821c4435c870f230204b49218b4e958b005c29888990e0a227436c8ac50cee2b62562c7152ad907d60fa8abf85821c3c1974abb8b1201aa55ccc23030e299255ac3f125312ac616b8c8d0af2318a556cc110af230e254fca9f0af2542a555c5c701d12a7e61285711819231e12c962883eb19fc562417b82fe05ec0fa815e85a71ab4a2342c9918e4acc06982d2804f009c9a8412f859204ba54cc7f30aee54ba549c67b152516762d2859c952f028c5dd4a938cfe2b520aec6fd02b9112e22584d300152a466b88d831fda366229dc58b0a75296615b8a58951f4b4c0b8839484a7094c36b4a8b82da1352129c25312a52a26347807a9227107c489415d883e05741d74a85a28e17341ae80db05052a0652780a315b529e64bf92dd13d126b68a989ac94ef360c2718d9894c7331465885671971298615b8f53087a1d0a320c683061d01ee37d8f9f0e621904102807a8fd32cbc59c8fed1661037e44287e901bd297633b92f894b3061ca394a4da7160cc2525c41118ad0dd61ba82c08c0b1bac3024a4984b6221a41ac1870a5e0b72030c6510bd6018441a4a41a8ee354a3a5c20b0e951bc63788c810dde326a378c6f10de635d251fd4671a9528f66bb8d930ace3562511cd8d157a082c67b4a078ace31d2502c7fd16ae2d1c2b38b3a8bf719e42fd4a018d021a9c8a58471235229e24f9cab71542159c555493b9276151a48ad17707292306460891493a71b6c91344658e42119430c80930b1524064808d98866f35d46ab85671b210bd630689510bd2366a14ac29505ea0cda4e1c72703f509d6389870f199d069e88b82750e61065e0d381fd03fe1cca024c5cb032d00fe01f8048938316fc4df497b8dd61ba46b6494d8d5e221a1bac6e90dda0dd20fbd40512ba07da1efc3df129a07da4aec0e3059a25361ec81fd07bd24b69b7869e923f534c980490199960adc5ed48e1804200d404b853b23a512ae99d84ab21de12bc87644ab897612ac87a48c799aa0c1a460c46b08d2354a45dc947056e267a449c59d0b461c7ca6148878db6525a43bc7110e2632f2265c8c724111316937914c8983028c9dc44bfa29a4a1c08cc4c1099612fc2628f0481c3038408c8fc8852f3a8c14b8ea4898321dc26084bb1e1d21de78384c721dd214656d865d17b5188e31186250c4e436a311d0990c46428a21ac353086a0b343e0463d8c7a4dba41bc481089520268b38d771ab215a469944b981ea084a259c4b91dfa438425990d88fdf138c5a846618b520d2a0a3c47f028e222a2cbc5390b2d18062df86fd0b4a25cc2e08901129a1464273895d0066068a246c53510ee115c2d0406b891a01ac4c086008c971c4c4484601891a01ac63f856f191d123624680170e1e19dc2abc2c111ce0f1a19bc3370e6112362ab806b0e1e19dc36c8891113e005c24645578cee005c36c870f1122227c38282bb078d123638286eb091a541a035c8e1065e005cb14806b04b21bb41b091810c96155c52681371671155e470832f06c2005c3769181025a18044bd855680d723841978361002e1bb40359181025a192c30085570e02297409b892d1771192e48486018c022384035832f0dda005c382889d0fba2294404889b0fce1fbc3258b9b295e2c6a300c8e100d6155c19786ed002e1c141b09181025a22743ee943504aa180433f867317a615d45dc89f30c0f15e43f9460191c201ac2ab832f0dda005c3828361230204b444e87dd04be0b5c30094af0c0e1984470806b0aae0cbc37680170e0a22743ee8361230204b416b8601295e2932330c8a31671181e37688e1002e1c1444e87dd065e01ac2ab8361230204b416b8601295e1c445a788e1065e0d8400b86ed29624602300cbd32a7215d45dc85a714464caa2abc6ed106e005c382889d0fba227c03588e10db20cbc1b09629230204b433088510aae2aec4518d51248622ec6c0455786c2005c3769181025a1c1444e87dd0db2466c52e88a3177216ac92194270aae54e42948467112618043034851910e0d8400b86ed230204b4382889d0fba227c11293c310a2005c36c919b179622ee66d88c4910f1bb400b8705113a1f743f7889b0fce2294404864a8cc32384035832f106e336c330825f1381198666d80172c521bb438288a5101222743f787dd0cc2005c54482d6906f238441b8cf4841b1c1444e889f10c6083241bc8e100d62e6c00b919b065d1e1638982d680d71bb400b8705113a1f744e188e10e020cbcb14825500d61e1441b88a32afa14c41dc8b390522247c6aa483791c2270c0358785002e0cbcb1482550e0255f42988a4d0772) (q (ReplayFast.packedGroup 6 0x11941d08cdb077e11f403a84d923361eac56b44d992622bba23eccdb074234fc5fb85f912622dd2232c465018e027c26c860709f22a4c23e4607813e031c23284d90c0e2a4c56f878515b9181e232809f018e136433d8249849217e612d812084932d94376824889b3336c26c850d9a7e466c569856f159d13662008409065e1fac1e3867116e215bc5b7447da3362b243c28ac688cb181c04d847d0c0e119224ac7350b8a171c4bf89050bf111f6209823123f2178c38f85c50e5a25fc3514465813608c48fc85e30e4617142e389c684930b04090871304b62d9a063c09f0492031c1df83a109b2336c23282b50db20b0438b86b30dd21f94a648bd688cb2afc3748c3e877f0f8c76a8586818f027c12480c7077e2a4c586878515f90efe04f83bf08ca1bb45c295db189e19fc3334465813e0efc66d82c115a214321dfcb7317d22fd433f8784818f10243f58cdb093e0efc0638140877f1254a9b82c0818f1b94204924b07c6067c2d395eb14f2031c223816f24850d9629783808493162412443398bda0592124c09f0c0e0ce430094410d0e3d8c2d983bf07fa0d941248a5104b22d6c52c8b4a877f2dcc534832f17ea29646184339813e181c19c83bf0b1211f21dfccdb0b12026c1fe846506ca0964a8187e10f96028c11891f90bc60bbc38f8723067a10e43514365978215ac5da4339813e181c5b98a69065e2fa45fa82b706ca186461383bf067230c230cc09f0cbd181e204849f2496181c1a9835b0bde3de4b0185e28c0f10241f185f98462111a286c713171911f65a0856b1669119654d856b15490ff6656856b19690e5e23794d0818b0ec4062425788060ff2090c121129a0b02129c46f183909261d89078844311ac005400d84460032100d25f11690436041810c83273eac834414787d64eea055c3ed0cc1027e2988257028e02ac04f957d2ace1b4c512875f07da1a1420e932908e219040ca81930401051ea98809f01560e5cabe95670d0211f421581472ac64cca0a3c68108e21b4c20e858b02ba03a49998109072901fe23b847f1fc626d40cc858b00fd02ae04f860704ae051c1d4957d07da198434095230a1a02aca48415ba28e1f120a3c681013e1bf43038257002e097c3f387d9028e05440ad8619133a17e409688f10c39056e3f3847f0c0e095c12f809f0dfa1f640a38151083a0b3c1cb8681002e1b8c2b18a5b0da21b5440c8143083a1bf4129815b150a52cc9688249071a08840bc414783323f8c0a3858b08ca01fc23b89b48fcf1c0466c86079212095a1c2c7110e1e274212bc8710fce095c04f80170db2178430389f70516054445582c122d61ac437586e9070a2a9c5198d5e90e3027c2df82570b561f9c37e8017083a027476388ed10330b04404c6eb0dd227c23f3c2570bc21f9c3f6c67713ed1f9e12b85e10fce091404f47e78cee27d42b889c482b70344072815b083e03640bb912929651d9e37186d70e061542303c6fd0dc60d9c7638417296a46540ed851f0b9a14d4928807f29ba14ec2fa847f0c0d18763b582c10dd22ab2164c053059106862d381a08c0f051444541a1834212321c2ccb30af2328212bc2570dc6027c303957d083a0a3c3f38653002e18741c246538e261c3c657461d8db218743b386eb0e0a2274329856f0a5e280c30094a5147d194e3b386eb0e0a227438a86d90ca51d9e33b8d3c8ca719dc439832e84af1b8c04f86072afa107414787e7002e15ac12b83850e261c3c65b42578ad61d9c32986010fda1f6c3f2916b114a1c1437480c91ae6095c55347ed8cee0cbc5f58aa88fcf1bf41b383e5082e52e4a5a903b0b1e009a3b3c5750ad619dc6b446538cee32da318c52b0601187633b8cae870b0b0437586e918522a9c1c28d3a8c0f0e5c30393332ac62802303c0170e022a64404870f05821bac3748d110aee34ea2fcc6d10fda57a21bacfef218e4e4c1ba459788fe00da145c93924864d1422b828a8ac7181ca8d428192ea0a021c8c22b0b5a0fac1c843978a6217e404f4375a8c20e92181c6cb2acd0a0611585ad0c3a285a0e6c40f0dfa0a020a5c6cd0b2d027e181809f00d6052c34286e322860f2cabe81cd0ac50c0e04f8767029626dc035414b813e01ac7af853102961d9c04f825f02a2005c4ea83748297027c2d48e6f00d5027e0a580170a620c0ca8a809f122231ca04fc06b10e20c0c0a5952f0fce14c4abe8291002e0e5c04f8a9d14aa09ec12c9056872f005c3a38b38813f194c3f385310d0201ac0a580170dc6559c1d19531072e18c423886d30d96195c23e953b0e621ccc8af89bf103242f40ff81f904b22a3c04f4653829614c418187e72a5e005ca8a870111362b44329489b8a62052cabe829100d61c044048baf295e096405182310fc232643e58d3521820bbc271833d1589226613d8f588fcf01ac3f38871872e0f2a3f3c14b060614c4a8a801716da19fc55f439787464c24a98430382960c0c0358631072d0c0e181806b0a6255f414887670a62005c2ba8a6715d630e41d1953104f64c241e58f7301462dc23b3c06b0c631a04353956707461a7c0a686cb0fce195ca9d8766860701ac00b856b060614c43409567029a1a7c2f38687148e2a9c3188a568fcf147c11885e28ecf22a42f74303802e1bb41814385826e1daa0fac137277e228a0a5c5e103ea) (ReplayFast.packedGroup 6 0x119c09a926f0bce45341c38c13152a342468f8d33026e151c33b87ce819717742f1822f04621c7c0a485e30bba08bc2ef80cb0e461c7c4de89be82934ae4353410d803600ac475896f13c6052409b80e0819717742d2810d0322177c2f18231021a0994a1285dd0b5a506c2e791cd065a45a406584d502e64e2401189be81970b54253851d099a20ac07480cb005650ac13880071f1e3e4c750850102a909c628582711fa240a44538f0e84e313c487c8f0d04e2265a285c03b00863aa2086c2650bba16b48e6832d0bc6133c26b851d02e608c42ef91690196286202ac0550bba169438f89090192033c2ef8fad2836452c23880e9002e01ac8e9802b06f650ac08642718a0a142c87b4155807a265a086c5df019e177438f914b01d200bc2f184a7072a12940b3817302aa3f9202ac909019209542d985c70b82171402a86e326661a044738921122a452c34f833d271e01cc0418a210e4e1cb400b806b06ba00ac3bc82f928560d7c39285db119a0dcc3f087db0f6a45ac15787e90ad6241a02ac5c50b82171c48480c9275601ac37e841d048a0a1c074871b0bfa09c4136805506b20432314c629031d04ae36886d3025501be341806e8d1b1b6c34647598a5e1d6230bc61716f1226e20183b106e922561368e57110f577c43995dd26be2de2439cb5d2bba2f6a322c7170c8a0b0241ac6792ae901b64398d13106a34442cd86e9002e01b240cc341103121ce7ea8d1490e3005cb14483591ce002a40cc2590cc63ecca81426784d2099c01b46f98cee199a31bc63713e51466340869f20361464a6f86f8848f1b5c123812713ad204e07a807c8a131a04a3784e70aba2da2163c069011e1424409428989360a24163480b80ba015cabd4805942a08323ffc2d300d509de13b8f8b1f191ff66c28c8904f62d422b2d2050d3d0ade15b866313b6522212dc25b1605143e3ba880f0aca143c46d94068ff3010403b961f01ea40f22feca1b048d117e22f8a6c86d70dac2fe47e79f420de23d5d0990a1e427a20ac0db005e12940118095146a27e44e48415117628ea3c2c6df2a491dae54a8bad06820c6a129c6852856094a3b3c6d11a72254a09dc13b04691d662da8dd08e8717b441a473b9a6235d42b48d568e7317b46e847038d020d1403395910e0519ae33c86df06c60adc7a9943f0cd51bfe2f687428d671bac61346ad8dd61ba46b346ab8a6a4d1444a8477136a1d9a346c6dd0dbe306a338c46713a50e968f783a4839b073439191f88cc30f94a5c465f9182120483f4653949e1944560461d958604dc6ac46199aae04dc560437586ea1bfc3ac4617977604dc52f460784ba4a5a302c7b90b9a3d8a301c6ab044118064c3830a8bf330f48188c20892b1bf424a450d92da284a27cd297065d125620b8958860b025418242a18542272a1cec39d147d101628d851d0e690ff63fe8d3f054d0e4601a936886fb47ac1be887a85030e44140918685a717fc0a6826d00190b2633e8a4882b31bb420280c88243005c33d80c904aa0482064c2c90192027c16984950022056437582c10e1e15bc6c54159813e003406482c905a612541fe801102b23594552917907e235bc38782c10fd625ea26cc97b05810ff6671856f19d90b4e24a82d300220b244f083fc85a7032404f871305a654da1fec0110592032404f86d91ade1c3c45582c110f21abc2fc42d38dfa032404f897309b20ff2164c09f01920b2433b8d6f0ade0dba164c09f019219dc24a8d6f11b215ac1228d5084a70b24abd422188de151a0acc6d91006201416988848193088427c8495082e0d9c33d8011041a119c1298465025a222c40580c902b24d440c0856f0cf60044106846708ca04b4445850d0e221c3c6b0450d8cf60044106846708ca04b44458d3f0db20b0445586b122d62d148868b3c82b319ec008850c819319ec008919b1a7e105c1b386d91af6180416093510d621bac0648159168918065df8bc90dd6232a129c67b092a004427c8417065e1c3c16087eb14f908861298495002219ec8cd8d3f09f20834233846f04422b343fe8367082e4d4437e85bf12e606948ca80270066376c267425389f2125420b867b00220834197870f05821ba43f5825289f3180427c867b092a004436c8d3f08ca083409684671116054416086b10dd62d145848a470c1e2cf2300c4f9092a004433d8a831a7e1b64106846f0c06194c16088ab10f22ce43fe85f98d621bf436c86010192138c495911e89f31254008832f17ee13e433d80110db21dfc16084670d621bac9a28bf118462ae446144f98cf61dfc160846f1295136637285350e72185a24ac00d00d5083636c820d0d5e1ab47f5448d8146138c7c7447d8e26221a232c76b0d5a1ae48c042218bfe08821bbc65106ed10e6127868c8803169c246415d86d605721eac6df28c90f3e36d9062813b1fe404e43a7879e0f52119c0cd04650c8652d8cd8856b03f43ff42a5881e0e9a124c2a5218d031e36f893c80eb0da439d400d802e031c48b8017018e01d4341835712e218ec0068413042f26fc79f4075813e005c063832104be336c10b82491a7e181403a424984be336c1248400842f097c66d8217056901d603a82c0856b0ad41604321802e031c1908ee707d610e47ba43219dce12542098f750b8a0c821dfc25d2c51031e0a6809f018e))))) (q (q (q (ReplayFast.packedGroup 6 0x1141ed81811186366a022c0bf015e33e464d83f907e21bc40678d851aea14bc05d8ccd07ce06b451883c50d921b3c93387330ce616cc1b087110dbe4f8c38b88ab22e223d422987e522d60dcc2c2823d008a1cfa067c3f1017633344cc819a817f02fc6c285ad017633341f380af19f200749948bdd0f52365c13081bf0dbe481c38b82090fca51249e140bf815e33e436f8711017e365c33d92070e2e224410487e510ca00746bc83730d7a1834ade9420817f16b405d94d7199902ee06780af19f2311c05d80bf19360fcc062806e819f02bc67c80bf19360fcc6238ac1019e3644105874b0852061c4018d850fba47ac09692430c31033e00e80ba817f366c33b80bf158202ec16a8c4706c61b7c0578cf90e2628c41e28a35003a36441058a6b07061c5c8b883f107ea0fdc3f28619296616cc42d85230a42149469891930e064f4c6cb40bf9b3619dc05d83ed188e1b7c0578cf90e26107433388ab04aa45ac03783f1232a52cc34a85b30c82172c067406f8dbe1c4c38b87f70cce09540ab9299067a0ac403740bb97ba311c0578cf916c220646cd401d837a326c6cd8c4701761a0c1f283331aae00741f881d70e661b3c36183db091602fc0c08ac11b0a54a49bf88a283af35d434180bb07ca0ccc6ab852b1b361b742d985c1223e36120dec1bd1b3602ec1f28687003a0fc44b99397296652dc6c281810b660ac4a3940bb837a00741f880af19f228d466683f319361e2434b86950b7e36146238d9b1aea08a429786df0c1e2b0200ec6830176075c6ab8221158207d400e872d296a311c6cd8c9b026e1c3c33b880c8443007451a872d0a2107d60eb8d570dba333438981f507da16b45438c471b2e089433d88ab0e2e47543f2837c83eb00740eb8d571582311c6668a3517d61f6c8ea887b030e36142d285e5045e191a0ebcc470d061b942d5933d199a122c5608d7503ae0a2c6c241d7830e14bc43d87f5109644346cd401d8d0606f4484801d03ae355c37285ab267a311c6668ac103ea1f6c8f5812d1aea4dbc92194271b0a14a429c8187035221ec81387f50ab63f6a0fad1d510f606040c38a2f1b09075e00e85410e75007600e8d970db602bc67c86830d4e0cf401481d7017e3614388867b2241075e51a87a0803b28d43d08909158224846ab8a350ebe007499983590dc606f434180bf1b0a14b428c91b904ee270462381f5193506f634180bb8d4200a41a880bb199a02bc67c8a350916311c56081bd11c616fc2e38c9b0e6a1cbc0fe86cd0b3a36140c3877b025a509c30c41bd81ca17143e840bb8d0602bc1f283331aae02ec06a86a3005202fc9338d85158214b4ad285c5188e366c37e81bd0c32138c64d83b903ea43747e28467256628a205dca35124e238c20d80ba815f053405741bf8e1e366a0d3c83b13b1038618982b4815f2f740578c9b0cfe311c36f8d9b0e1e22448b194af16c1031633b8d9a815f03146668c470dbe03845ee867f0e2644d40708bdd018a33346238363015d038651a8a72819f36147f68d748197431420e84390f723d8c19881a7075e080c121921d130e0f2a062c3b11fde100c1f19393074a03141f18403115e088c1ba9243066d02bea648b6080e320dc00540078bba169427485e3283617742d68071019202bc0eb81bf000e033c070942b0bbe00ac4df400783ae06fc2f185dd0b5a01c406480af01961da4a0d85cf0e920174241800708aa005c7e68fd11d52142c281899683af178c2ee80cb0b5a01c406487692836075c02e84be83af032c2f185dd0b5a01c40648769023106fe06585dd0b5a506c186894f136604dc46940719faa01c20a4c4c5023101c60eb941b019606fc2ff88c124ba052412a85dd0b4a16b4110807109da1872038c67b1a8a01c4132426994f604dc63a42218cf63e7413482210d7621a43064269a41e09964a88d5883af06fc0a482550bba1694a0d8c351842075c2968603065d06fe0a480cb0bba16942d6941b0bc608240df8c4314de30d46108c130a5a11a40eb8fd904d22de20ebd41b1842032c60984690bba169461a852d0e2216b4537925d065e19dc27188c3116206cc41284fa837f506c0a48255019617742d285ad0bc609940eb81bf0bbe151c09b8469152906fe0a48255019617742d6941b0bc608240df80cb04e22724186c5e30bbe08bc4df427188d2075e0a485dd0b4a16b4a0d81d71a8a2abc09b8271107a24ea0ebc711283649740a480cb0bba16b42f182090d0e0c3411885df03ae151c09b852d0c3a19dc27188851156225c461880310f2208c21684290cda18e427d4547845e278c4df430d84aa16b41048271107a561c0dfcaa11a120de43f18793037e2a5c134c2690ed212fa138c25527f909964608abd1b06354c296813722a1052606585dd0b4a16b4391871f2836178c104868702923f544608265157a310c6c18d530a5a04dc42285471fb2026441c8bdb061a21fc15891151b310996a0d85dd0b5a032c0a48fd504ca23042d2868704e22bc461a865d0dee0cba138c5e3283617742d680cb02923f5413288c10b4a1c8c38f82090d0e09c432e825d0cbd09c659d8a4f16a204dc2968845044202645408839061a21fcace8b6284cb304c6968b2d0b362a54684867b04ba1f320a4c5dd0e3e4c64a0d80cb0bba16942d6871f0a621a1c35395310c2a) (q (ReplayFast.packedGroup 6 0x6b409380d103460f5c843808d04de425418e8041213e07c484e80eb067a031476c8107206e17540548dbc818b4274020909f0a0a002436986cf0daa075c72d80730076273c2788eef213613d41239096801f003c7b580799dd201e2054c041213e42740eb8200801f4274020909f001203ac080810502063b64847903700c617540548399212a1124212831704221e5c00785e3134d02a684e8041213e040c81b85d5020203ac7ee829b0f36476c07b40418012075c84e80eb036240dc13880c5212e08f476c87f900821d343a987810f3a06fc80080a909ea18bc1078f6b0b9e04148a3908f0afa10940c79095022a066a054c0c5212e075c0d8823d1db21fe43ab88330ea61e74004903704e24274075817f1ed6041484780a9228e173c3dd8213214610940ca40a982fe3dac0d89037037e40040d78fbf0012047406280a9268a27f20dfc0c5212e02a4004909d024e25840dc417f818a425c0d89037213a03440bf81b88153031484b909d037e02a480081ad018a425c00481b1206e09c40eb909d01d63b643fc804109ea1d343a9862f1ed61e043ce8105041e423c2e78425228e42542be8399031e04547ee40a9818a425c00481b1206e09c436986cf0daa075c84e80eb01a6396c11e8ed900c61fe427a91db1ed604140fa80a9211e22848249087213614043d6423d818a09dc84b40c5818a3b64080823c84e3078c0f0909503370e647ee40c5836201cc062817c82ff06d40cd40c580e606c40bf800901a2048c0af8369073242540d8903703ae4274066805b20b226d484d808f0a0203140d689eb08e611dc00540c583c6427494780c50f36423c01f81051ed506c60d8909701aa034c0688987047b3dac84e84f1297a426a0d8c0d501a603444c3827081f707cc2cc81b881ef3b640eb860b10263dac08282e6818b018c07d80c4801306c476c823d1ed6040c81b909d0bae0414847800903ae428417380f70eaa1d5c3eb883311661eec84a872d214508f611e80088337066c7df41b1a13a04047b58265036218cc84c41b182023dac08390370012427413b909709e2426c22b95c7069a15f480081b103be0c34251818f1f7e045415a430d8f1620cc08b42eb8ac20ad60b18fdc84ef0404138c0cf1ed5099627a9096847b4274278909b09ea52f484b4221889e13c480093e7213507d60808ed92132119c0819037020a423c84e850300d2075c85084d305ce4bdc47f874d0d4a03ec0ca40cf89ea4272004c00901a2034c06a909d213e175481b89871ed6033c03cc0792135033e84e85d5206e034406980d5130e02262788f6a801342740048f6b045201e684e80d509ea537c84b406582c23f7201fc1d723b6182a004c0092132427c032909f2136023c0819037020a423c034909d03ae00fc0709086807f0414080909d01a601e401f82f7264900fe76c8eef007e413203cc757106601e2032d09d0a0a075c07580650a4d01e60eb909d0a0a03ac2934065820640dc0808ed9213a075c0758003020a423c06a8e5b062e0c6484a90a309ce406c39488e08013427c00480652136117403c8f6b020a022203cd09f0012019484d845d00f23b640848089a11e0c644a090a280f3427428281d701d64b040eb860a80cb427428281d700ca20b48ed8079211e041408480cf1ed501e60eb909d00f23dac2779097011218cc76c40898c6a16e203cc1d702023b6407b90a080cb075c84e84f11ed604144d5908e8013427484f850500ca3dac08081050206423c03c8ed9206e42740eb80eb0007018c416882923b60024001807680f3075c4d5909c80cb427484f850501d6022403c8fdd00ca07bc3b6885909e2426c8a7857d0abe16ea03cd09d213e14140eb80eb01aa034c06681f5206e041c2618ed9211e00ec11080790eae20cc4d542219db218d484741f58112427484f81f500120884114c4f1213508860318ed9010644ca0fac1d7213a03ac3a684f509e2425c84d9133099a570476c41d7a13a035425384bb095e425c9449098837f04040dec4f51ed506e6277909a833706b40d8900102360f220cac72d2129033e3058ed8818b20a480540bf8cc624343e440bb8022466a057c06b19f632741f98cce808b02bc67c80bb199a011456080bf019e355c00e8d910416311c30c80c5037206043308c9b037e203200ec01d017d033e05d8ccd017e0f9462386df019e361438881950b560ccc1a586731aea366c6cb88c5115614bc2f5887909621f4c64d41959b22033c6c28711188e1b7c6cd867709c622ac8b59480819f1b9405f80bb11fa333205fcb61188e1b7c5ee8045158202bc67c834104b202fc8ff82090416364464c8d850e220c6a05fcbdd188e09640578cf90682011456088030f8e1302022c0451b2202ec6668c470f2a1b7c6ab80bf1b2e1b8c340891d1b0a14b46cd911f0b6a35d205fc0bb199a02fc0ca80450f2a355c62386df07ce28d46cd825f0e1e19d4341889710ce033c361802905d60a0c06a839b061e34c412a91b0819f01146cd86751b2202ec66687951aae311c36f870f112e208c1d594211b0a53ac29685d1223d02fe0228d91017633343ca8d57188e1b7c36494210cf6366c1d5870f1b0a4a54296911f09c6208ca634045988e02ec66683e7146a01141b386fd05d61b02022c0bf019e36141f88d750a5e1b7c05d8ccd07ce) (ReplayFast.packedGroup 6 0xec84c816d022e40da029c03f0012014a020c03f00120104029c45721364c2404440418a82426403c8ed9095e014c0208f6a80f3150484c84af0a06000c2e782eb0af620fc42090a1101e20b44d58a1d0926423c84d8623089a06440b685c2807742740298f6b09e200ea029c009256600fe72d8003007e3dac0048053116d01964b18ed8807f000c01f88e480bf03b4305807d0ea6427c3ce88b8809b421c052908e807f00fc0679097035a000c0e0900100ca3b642e7909d2142079c07684c90c1613c43a6875721361e0441995cd0afa47a427f8526807f00fc84e8003019e425c02681ad0b9e08242f1805b213212bc28182b503c20a6c2b080130f2d016e266929c809b03bc1129036807752ac84d4005854e17e2001c00300464282001c003009a427400285d7151640da007c51f01d1000e84e8079212e00142eb90370006427c0fc805b0012146c074927b0df6017a002c079212e4274026800502c23f7401d85030a02426484d84cd012e428400782e7224e005c5ab403b8006427c00281f900f2425c02d80090076158484c84550a364a8c85086fb004603a402fc66f149604ec02f403b800a01e484b805b007602a484c808d03ce40040e090908153000c84f81f900f2425c02d909d009a002422a84cd0a36428476c802301f203a4188937d2002046c0e092e520fa04bc01b408da13a0134253800100261d34046895b1db102360b6800580f2425c84e804d094e40dc00284cd02c642647ee85610a0607840098829022d004e4078775091e004c0a74005a13a40dc001909f00f2425c02684a71db20014070807d1ed5001676c909d206e000c84f8079212e0134253807d1ed600140be407d8c161d4c3ce8220800b06b476c8003213e427402684a7038a40040ef928f0f361e648ed878303ba00140c7857d228a1352001d09d009a000c0d6807d1fba058c76c80a9011a40da054c07d00c902362538201142101f600181ad213a14142e8804d094e07bc2af808d1db201f43ba80c5029e40dc0028238811b000c0d6909d00f2425c02684a7099a4264046803e8007427428285d1009a000c81b81611fba0314054807d894e01f2062c55f03de1dd442783d30b7640042be81f280fb03e428285d1248d000e84e8079212e01340018fdd0412129c0be84cd2132143c4ef4003a13a174402684a702c63b6445a81e501fa20b4417800323b61e74305807d2ba612e47b5833f209a47348474079a13a01e484f80d3206e03dc7ee81631db2031411f40f781fa03dc8008115018a405207bc08b038a06f2069d09d00f2427c28285d102c23f742af80d303de40040f9857d0b7605b44298ed923b6587a069c079213e42740b08fdd07a644f43a9961f015305b476c407981a640dc0b680090076013423380d3206e05847ee909d1db2134403c961f0a361d343ba80fb200246dc1bd912709961d8405492a281a7119c02680d31fba058c26b40d3a13a034c04540e180124aca069c1e1213a175c01d81ad251e1e6c3cc91cf238e1e0c73884f521323dac28d81c5200204548db818d2b9a449c2be85cd040a4254a0983f319c103160d6808a811b03f42ea850f0f2e0a6a045c009011501e60e481bc809b00ec8938cd8807704b42a0909d007601e484c80c51fba034c0268ed901f2023422a80f7028605f46068a8d041203842bd883f10861dd43a982d90c16574c8b281b681c3157c07040f780f242640468455213a00ec2e880e1a536427a026c03b00120132069c0090976131c84b8ed900b60212062d09d018a131c0b18ed8818b427401d80792132034c84f85d1028644cc06240d3a53a4d148a240c5a136427c0fd8d1728c24d0203cd09d095e00ec096806d0ab615842ac909f1fba050c0b08203255640dc2eb89b9181a2a3403c85a700161bf435540799a2e12543ae8ca48083182c3a9879d0082156c2b0909f1fba058481b85d7089e4004278834d21350106305875310861d343ba80410af6426c2eb85d1206e427c0b0834d00f23f7201dc143094e42742a080090076426426784d50a064c240b681631ed640dc7ee80f30bae570c42084308077050c01d84d7268a48c48a78a268077050c850909d0012152c2a69309099a3dac01d95a9045100ee76c803b00460e240048e5b0932126c05483fb213d02a648f81f901d2292c11a408da12e4274004814301174acc0de4041896e010203cc2d920010106926860a807f05b481b400f8a0e141485189bb213d002603c8f6b02023b64082908f0082427c0079037213a075c01f908700120bdc77788ad102500fe031808d01c1002603c8f6b02023b640318105211e010484f800f206e079484e85d50a0a002436986cf0daa03ac0698e5b049e0b2c45083d12002425404584252355003e06880d301aa261c7b5800f213a13d4278909723d2426a007d09d001e00fc80080a91ed606cc7df80c500b60992062c009001e00fc80080a91ed606cc7df811d0082269493e40a98082002401f89a52002003c0d68103206e06bc7df811d13f900fe00781ad213a010484f850500120344093826f034642541eb81f1210e00fc7b58101020a040c76c908f206e18fc2ea84250f3a12e201fc009001e06b41379095024e03440d183d7210e010484f81f1213a141407580a9211e042476c8063007e27fa054c009001e))) (q (ReplayFast.packedGroup 6 0x13c63696291831017e00b865880b70d5c1f4834b243a08b410d89bf0629013e6a5870f1a9a0044a8e804e80af0d5c34183e9081e1ee47b186fd083a48740fc80cb0c01013e16086eb1a6d013636f804e8097005c4f0404791c64cca021c467041901062d680c8807f0aa427c403d96ae33c46c98bd5198a206461e403b96c61c3c5ab825f14d6293a019c023012e0ee403590df1412138c51d40138ba62072004c0d703fe04ac01b4001807e40dc01d90970002010c84e8033213613c47b5849108aa015c0048ed9094e004c7df803d01f201dc3a7919d035a11848008113027215040204043a13a00cc84d82df0002115424e918b0002146c7d640098002029402340018002427401f90370066426c277909709e212447b54001835a00040218f6b213a015c02d90968003002476c803f206e012c1129099096e0134000812500263efc01e81ad007e40dc019909b21321144034808f00863dac04881c32002427408980f900b601dc84b874d08b21cdc11b8036809b449c190404b80121352020c1cb0911002601f903702ce00067ee909d00263efc0888033213642642288069007e40dc047800909e213bc7b5909700ae124496f8461035a40040f3804101fe423c17982fb210e41342b0800104764a32020c1e700263efc0889099007e40dc019909b00821ddc8e38783058e063c188857f213e07e44c3851f21460c6418f908f05e6421a020c1e700263efc84c85612aa500fe004803f03ca427404580fd0baa3dac01d9097261206b4107879b009a42740458f6b0076425c004930900ae02c41f6804b0066426c22a8041090a16bc1a5404da13a42642578033213611448e7909d009a1d4202dc0330371012e84e803321360b7c02d9099094e022c7b5803f213a17540f280131f7e00242668ed900f2012a02dc4a701163dac01f909d03ca00cc84d800908a200ec84b855b0ea220543ce8079251d01362ad803e809700f40ee91dd1f7100fe019909b007e140484e403fa13e017c03e90a3009a42540f1909f0066426c04780131f7e00240258ed9007a03d40ee80630ea60c743ce87c5007e175c84e404b80fa428c0269095213e0824009800900ca016c025831d0f8a080c0bc405ba13e00cc84d80692132427402d82de8097427c03e90a30a3e013484a81e30066426c04780131f7e00248f687d701163dac048804b011206b40d780ad20020b540ff80e9065a4854847408983c600cc84d808f10be1e5c947909c80fb01f40458f6a80c7018c044407da13e01f402fc05f213901f60269095064a078c019909b011e004c7df807d1db2018c01e80f5011346440ee407d8076425c0269095064a427c02d909900d242740f180332136023c00480fd0bae46b403cc1ad2611019607e909c809b004c7df909d0bae01340aa8ed8809b4274004909f01163dac04889832146017c2eb804d213200cc84d845121424d748e7882d022d013600480911306428c10280332136146c02680e906220cac84787bb106213bc42b90970d12115426692a880bf129c25d84af212e4a7484c404d806600247768205132a248a023d097007700ec019c01300663dac03e804b00f2011c84b84cd00c9011e04481ad00f2117428a804d2002017c84f81eb00263efc08980470ede1e04314408980663dac03e804b001246e203cc0331ed601f402580092372017c84f90990ab61eac0098fbf009a400408981ad00f2425c84e85d10d2615f485081910c461924a2c8d6680fb017c03e909e80bf017c010855c80bf52f484b851700263efc0269001022600cc7b58009237206b4023876f0f02017c81b91d30afa063c05c81e70ee23f740b38ed880bf004c7df804d2002044c0ef822721390136026909f0b322dea026d09d00663dac2e8804d0112070c81b81e501fa083c3cf883300be22d2044c0331ed648c403e404d80663dac03e81ad246100ce0098fbf0066022481b403380263efc01990010366010a019c08d00fa427c2cc8ed9009a426425b851701da427402181ad141a44a40198fdc809b023403e909f1db21174087804c811b023405280cf212d02960048962811b426484e84af2132004c7df909d008603cc0d681b32002059c7ee8033077a427c2e8808c8067173c046909f0b3225840199130811b140c28792468117004c7df8089836a010a03ec0131f7e3b6401e83fb2139017602e84d50905019622b9403229d017e257810f2131010e84e8265213a08a403e8455213a004c7df804300be427c2e88505132e3b648a78051099a500a02fc07d021e427403290370bae017c76c84cd2265019603e810f08aa0024032804d812e182c8a7834d0afa0134800407da13a03cc0098fbf00864264278909b08ae01f481b855d213a426428184af213e17444cb85271db220a428781671fb901f6278909b01e6175c08b882f0f3a083c22781e520020d3484f404d80263efc0d981130e9a1d3c3c0875b031e004c7df81b3001207ac0f4909f212a145c4d1898f009901e62db8811008d014e99992692acd0106278848300ae3daa01fc0131f7e080c0fc81ff1fba40dc80081af053500ee0dc909c802700fc009909701164272009d09d0076426401f80090a0612bc020882d1052476c9598f6b0c163b640b1816d1fba40dc2b081e10025010601d804100a601e426a8b8680f3) (q (ReplayFast.packedGroup 6 0x16e00b805b025a050c0338099065e03fc07d807681ff04b400b846513ea19ec3818d6e8133016c0a1801702020264387805b025a005c33b82c108ca1aca04cc70f00ce016c0a1812d002e1b6404f959b04aa01dc33b88970582045c43f86af0d62308c5328a7d1c421f4c3078bf080ef15bc37587e70021019e02d812d002e27dc54f84650cea065404f88e704aa03fc286405b802e01dc033809904aa016c4fb818d0cea2014064409980ce01dc0089243070a005c0cd811680cf01dc0089243070a005c04f8255022e019c3f640778af215bc03680670ade15e40369243070a005c02d82550131016e02d9243070a1b9400b80c904be222475c847b0542068c144880509b1016e9218385002e01dc02d85790ade01b4064825500ce026604c8199022d02661979297184d016e03b9243070a005c008805b0192095408b91e703361f94452870511ce1ab203bd243070a01dc04c8cdb002e012c4028191184e2d0412c8bc0813301dc444846724860e1400b86d907da076404c81a3112e012c40288231ade24946ae41a3833215bc0cdc67b06dd066633b867b1add01de52d85af24860e1400b809f1416095454f81170ac60fb4a7b85390a6e01da0cac00b0af206320aec15d013d064608b86b30581056e37e83e52972105ca5b94b503fe056c398418f9ac215ac6a1418da4b6002a09fc031027e04740fb418b85320a5c151829d1f6906261a886970d4105fe23589d282fb05f47ea8c9082fb25f438187ff191505b60cc83ee82cf227c00b870482c717a43fd825d0ca23df206ec13704ba0de406e81a70fc5055e36f81570cce1c5c19e82550fee55a4183416184c219f4333415d84aa045a0aac935072105461e386f0829f15543be413b8e1e17ea09cc70f260d04be371853a825703441194129826e14b40c3875d0d521b1a093c2e105c64e8a092cfd502372b8c08d8255165619dc59680170b36045a08dcb2d013e002a08bc6d90c89045633f92848227001c0054111a0423242087c2552be503c62f688ee8023004407882bb187103c60788fd5187a195457540f19faa03c2086c75f02ba011a078cc3d0db21ba438288e91139018e328806280bf1c8c49f401180223f5461e401196e219fc0088c390dd2017c197401191ce30dc3ff801111ce30dc5b88aeb01e20e843f58bff082e0d0402d8621065d04064b480c881fb105c1b394e525d652e207cd605000103de8068fec81eb29fc21e956080b7016c5858fd5198a03d44738cbe81eb03d46268bf30cb60efa02dcb0b01ea2fcc6608fd500b503d607a917f198903d65f9801101ea03dc65f919b05762e2a07bc8e701eb004466086e90e0a227443180f7009e03e412a809f01e903e60088705113a1f745f983730d72125c16040f797e645fc66280fd01f232fc07b8bf30022466c5c5940b0576330207cc0f922fe33140088bf32b061784660825501ff1ba43f340fd81f2264c07e8703197d03f68bf8cc5002204b45f9867b1506201407dc255019103e607c8fd5198903e66528571196503de44e80f727b5016e02d806b1989016e6628655189a016c4638b8a80b73314626827b0dda19541698cbf271a54441f8899300b503de12e8b0a81eb04a465f40f3802e011205bcc35016e30b2077cd8304ba2d42075c2610ccd01f603e8b888197035c30288d0818b1a544df85cb139902de7f6832e800f031464c8006814314d44f740559586138c557401daabe1852003c01d000d00ae2f68b62804f0d9c013401d803a00ac34085c70b8a238c353401d9faa032c02a802b01e616cc06286810dc6239c2e3801d01de4ba44df80eb01422d445e68c351b0e206412c8341197a55cc55784c10f92458c1bc81372b7a3512050c8e7003a03d429794db0d021b8c39c832f147228dc5b18bdf04b20d0407b93230b0a136c26f80f90fc21f2c26082e905de2b0c27884f3014255cc05b818903160aca07cc32f04b2031434086e306f2540c66795732b7a187207bc2590d021b8c423884922c61f2ca8184c1199e55cc56140f5a9b6555c6b18b47185a35dc5e387390bda1afc3348ff9299103be67d8ceb0672339a02ac09f00aa1c8c00b8681014a45ec353851f019601ac95c810911ce52dc1ca815102921fcc4f0806c819700ac34080ef0d4d015606285e480574ba406b8fd5005a239c066802b003603cc5bd85b3018a1a0437180cb0e5a0954135921d2422122c99982f90666094c46680f500aa28d450489f91476267c3a188ea81eb0244017801b0906043407a880900463e8207ad1e7131215c44c640f38d0e4ba2077c5c50b8e25fa05bcccf197202dc65e40ed84d22fb2070ccab1a662eb46098b2d01ab17b441a40c5818a1a0437180070bb60c24353869f087e4b7417c9562800f1a0400340d392ce199c4cd40cf8046251c4758a3b091a2822003c0070d3d03163409319043a08bc34080c50b66170434f80cb8a621a1c4df809f003a28ec504833913f1031618180b9800e1cba058d30b2acd02b62ed80068153188c3d8403b80762c72052c24314e9023e5378ac3157a29ec6ce8a4e811b14cc1f0408b910e391a044c88720f101f612d8c9680f3039406a80e701b6252203bc267013d01a613d800080cb0e7451e4063ac0a415a027cfd51666013c6a38d4d0cf634fc60c404f9a9a005c6a6809f04aa) (ReplayFast.packedGroup 6 0x97c08a8aae829f19e41b18a60822b028ca2b40d59faa2822034c007022e1a0403896051faa01145a883b900d23222061d4310d02094487883510d4101c6a18868108e210ac086406380c60534003807101961c0c06180070e0e02ca061c007017b1b2c37a8345016735f46b185671a8901c63408471000e1b8c7e9825f0b620b14365834480c7001c3718d1f1816239c37a92e91a360494343814d1a3a2e8c06a8ca308120f8c12f849f029e538a02ec53f0dc617f42c04027a726009a02cc32f04ba3662024cd871586333c5218d768057012490e86c3088e0d6c37d86fd2a76019c39a92dd0b5226fc34e868706a600ac3668329067a242c37a86cb0d9e0104022805929b6018c4d6825504da46243e086131316017403980710f662814155827b17da2e2464e8c53106a187c15740718f8e1f740388b7929d20ba2038d43501da0de2031c6cb0c2a1cd434a890b0dea1bec36687a9140a018c10385a302d656a4a6f84d700e1018e37a88870df6011437e9359033e0b3c03b905d04f6018c48040678b92172c4bf40598d860d6c37d86cd06521b2c36785a7268a296c99492dd080209b439a828b03fe1724289843480931bf4015953b088208b410d89bf0e6a17240748059062a1b3c1ed87350b921bf437d86c30d9a26442d084e7006a012202cc6fd0dea00ac116821b0df654ec4df87350b9203a40b79243044611040b9890b0d861b34060858f2652264413680b3001a01144438059018628140c580ed04f6185c7ac80a30c6d016613f803100930a44168833a80571bf4a9d86cd088a110c085802b00920d4c28481150e6a168c34a882a809300ac37d86fd00ce0004222844302161bd402c8049017a02cc136800d008a221c13d8a811eb904562e489a08093042c37e953b0d9a01244df89e912fd01de0228c9716062fb43d38c5280b300ac48586fb0dfa019c00084430dea01640228111192e2c0c5f68c810ca2097450395eb05fa41e202cc90b0dfa1bec16980590ade31ea015c6fd08861114a9d821f005501666c48b5304f6322a015c6fd005616cc39a953b0d2a0162027c0450ffa04442da81c280571bec37e806700021bd437386cb017a01dc02781150ffa059c5818af1005606fc59d88a32826293a0dfc6f5022a059c57886fd1606111437d8067017a2b6c36586e7041201dc02780010ffa00aca298b5d0a5e3d7c5408a4f0f1a061c0c0849f162500ae37a8af10dfa2c0c29787110fb600ac34841678df61bf437a8067000204540888445017a1b2c3738077009e09ec5f68b8904b2281c0b3826d20ee44a439384050c55059e37a81150dfa111437d8067017a2e2436586e7041201dc00087fd0a5e3d7c53d80a30f1a06040c3849f18a5045637d86fd017a1b2c37386f500ee15bc22286fb0dfa019c05e86cb0dce1bd403b804f022a000413d82d319161a040df41158dfa1b2c37386fb0dea02f403b856f15f6004437d86fd017a1b9c36586f500ee0b4c2b78b5315a62d2438886d9013e095408a404f8dea1bec02282d30df61bd402286cb0ade15c46918d89068a15ac027407780ce070403b804516862f0c6148c7d04b221c203bc7110002070c36c82d300ee071456781672ad5071613d8c790aea15e4634834500d9070e6408069168d01de03b8c7a8383357c63b8069167906fe00086fb0d96184c0df840501521c9c0de41bfa25249ec0ded0e30c4e435a02fc681074614640de8471137e031402c85cb00bd06f639a85c90b9601644bf89048373538c43783e3212506de1f18586836b242c6c641b3800e2972056c0ad132106c633b846f176254a20d7c651294d069e53780a316f1068e68f8d330eb2349a0cdd4b90b1e52d20ccc6db064502ee8e085e48087010c00b919a8087005c05d81990ade299433e82a700860bfa05dc2d300d602ec0084199835a04820cac40b081901561318055152a2adc29190dc83230ee4513418f963a293c1058b56831b03f4398417d98422eec65880d51ab105765a88b3b16260e4c57840e181c2011208bc5f31511034e74f8023013e095416086e901a5040634786a481ff17a432882c8801f07e400740fbab5a50ec18340dd88da0372061d10312d610dc3e04099a29a462c08c407780d22d02033c4372876110a025c98f0f5d010603380410b1201ac02080671206032400393ab0489010603380410ad6026403b867b009501de03380410ad6026403b8d510cee012a020c07700ce01040618d6f13ea03fc3ff40c38cee019c020823101f601dc00b81010ffe0ec420780c323f104064f680ff05ae31ea020c0fb00ee019c00b806b020219dc0ae89ed184e0b0408b804112f505760ae895705824a5c53e804184aa01043c3415d8efe181c2328545165d040603b80171ade34f4197867b041a151423240ff8762073207dc0670e221c3c485818e8133242ca8b4077800e019e033839d00ee050433b8701000a1c3c00b815c80ef019c1ce867507f9019e02d87ff013215bc0338d8b0e1e1bac03b864c80cf027c12a805b013215bc03388710021026603b805b002e026463c87471ad1026603b805b002e15e403680992b360e142ab409980ee016c3ff801718f61d1c6b7407780b61ffc03b85790ade01b404c867713ea1c0a04cc6771add01de02d80170022019cb148255013e066a033c17d21fd)))) (q (q (ReplayFast.packedGroup 6 0x6148bf8cd8823b50c4342818911ce0a3c238814d021a3f543af8047077204740fc817481c31a14238800701ae034e2e68fe3000e3f5426540cb8ebe0474091817880670f9434280d300661b4c365906b08e2032c070873281970f9400380ca80671a140a6816f00d6034c097847108361a9c4718fd5006504bead886850c2a053400387eb025e1cd4399869524f602a2097c3e529f61a1430a8007228e04441ee82f10d4d04460ff897881c3106c02340d38d0a237c342816f031250c414683e52bd60534003802580d60092052c04504aa50bc1dc8001014a033c0698c530df2327203ac6fd00e9034e13d8361163a1f7c58940cf97da09ec57840cba1261732052c0a5031d03162e594b2816309d46698c131a6632ac33b8156814b0114088827b18b2082c53d40a18af215cc6a2409f87520072040c67f009901fe7ea804119bd01b61b085ed117e053c2968cbc80070154001806b00da239c00e8007004901a61dc8168804b3f541dc8a0500d20002001d183004a1a0423888e700060e52034c045022209ec5038c8080bf11c407489bf0d420cac398405d8e66287c0c140038d02000c30986cb00fd000e02a868122964ccc34f81090d2a0d7432b953b0006017402f843b00550176340914b266604241ae80030d3e1c9c34a80550cae54ec510821b026a129c343801d1faa239c003806900ba05ac1038181008201141c380650bda0b7202ec68111aa452c999810906ba000c3658615014a1f0c00e80b10d3e1a5402a86572a76288410d95931faa001ca0987d50352098c31b4003a6661a048a5869f0d2a04241ae80550cae54ec5108135099a11d4343805108ce3f5446a806d11ce00740038733018a080c0dc805d2ace027cabe8009008a04b40b881c302ba000c0be856702210176985805c80ff1b8c30d86130da2576202ad17f00a901d620f894480ab009437e868108e201b402a841706ce125447383af02d60e5202ac06d000e007426580550d0201d42388a7080ab010400394db003a1bf4473804504ea497401e8a6300ca001402a85ed029e0afa036c68110ea239c2154055a4ba225c43f8041177601146ac8c21196217b43354025803a001c66c401da66600743409591004a388423c8a6d099d009601280550d0200740409563003356440a285f7003100960a180248033559c00c8612804b034c340806d004a0742036d2af020a4b7c30d4025803a032c34084712b22139c8a580d301c2033c02a87d900da00940d5814b02ea04d4a28406d8b5e14d42d081331116071c510807f2b19015604080cb0d02564400e847109ce034c06780550b4e14d4af585a1111602841f783cd08fe537409740558d02001c238869f0d1e032cac884e7093a034c07089dd02da0114067868700da1a04ac8801d08e2139c00389dd02da1a7c8a580550966065c93480531442186c2fb915f033a165a0b6c0172711033e0488fe30082033a069c681000e0074238869f0d1e032c040804b1fc623c410a802501a61052070c6812296020409e916901c104f693481350c35033e04981d1019d038604080cb003a001c921817707722e548d4838f2779032e383801d8df6020437e806b0d960d1400386812b2218542b2801d015101b60368d330bda068a054c6fb0dea011437e83b9285e02a40008727006f013c0de401d8d960d1437d86812b22159430a801d0c261bd404086fd00d601147f195eb014200dc12083b927ee270c05440a1834205b2040c18b08f2020436580530d02020436586150df6062c36780a50f8611e437a80410d3e1a1c04c80e081031a042de86e30102169c7e9828a81031a0400380a10102104c065835b0d4d032e4df869e8103062c00380a1010211dc23f86e30e621ccc34a85cd04063b2cab385f70b1604f400440a181263f8c24f80ca810311e434080070dc61b4436a80a10a72152435b861503724ca40658081054a014c0bd8433143d05ee0bd8177085e56fc399418b8d02186c30986d10bee22342a940e781c6039c20886970bb1010e5898b0d00862b220c2d1572a4e0dc20b9c7210c2a14c42fb842a82df001c1f293290336056a0b4c1c3008903eea1780fa822f0964aac41078cfa09847be943481ab104c90e40bd8dea3eb4347882680c70104031800b00d23f54341871f141230d46c38d83179a098405e80d5022e56f4a0d81690b8a012c352868f137e041c1ca41179a8a0e5c4848aae81ab30d43418bcd04c2361c08b871f1b0e1a0c5e6867302d230d413085eb29e2035434a872f0a3619c42674169986a1b3437e854f0aa23224233812d06c228b206ac6731afa02f461a8683179a09846c385eb29e21c7c2e680d50e5e1b34338854e81ab3eb40228a09137e0e540838b510ca2004a05ec0e502ce011405e86a50d0e03520b3c1691f59045e2768d4480d301040318fd500d2360a06acd870cea30d45a8825d035e2184435886d0fca0ddc8f380d519110456b0193c081ff35f40c28cea817b0114a78833d017a01146c38675186a2d4412e8651035e21ac3db87e5055a479c3fe80d5997a1bf40ed94b4817b28244718bcd01fe2d42034c8df008a361c33a94f1186a118c44b8867035e2d42031c06300d23f5468f4069800e02f400380d500d2045c3838463186a35f40228bcd1b0e33ac2f687031a8a1e943c9814f197a) (q (ReplayFast.packedGroup 6 0x36a2045c109010a008431640738dca003400580730dc6120408c405f8dc60b54136805f05aa0034005808b1d32378c1a182191b7e121c047408b801a002c37186e1002e221c6e68e530686283a02fc2d500be0c9c006871b0dc21b9404593810bca3362045c08b001a002c3728e470aee150c497409180161b8c3728e99095224ca02fc00d0dc61b94240805f001a1b8c37086e50082230202fce4d05b6399a006c05f0e3a1b248358091003602540168ffb2ac6026c1d8801b012a00b40488ffb2ac61b8c9d5800d011501de0a08a4080bf01dc02f810909a9017e02080a90186010403b86e30dc21c64014826d110e393c02f80e5014a237c3708719008a58144f2405f8d861c6402f40c3808201dc37088f9015200a45ca92b9247e02d44b28044815300a405440a58e3a0ec40458355069e065410d844480ef010438d86e30d861b2438e86e10e320294014835b23f209b43d4888708e2161c02f86570d3e237c39996251c96029c8498e071c860dfc03b40a5814a0414a5586e30dc200a413688871ca639442788dcc814b029447c86c301d20cac196873081171b8c370826d011502c602088868157042c11a40a98dc61b8444a40a58a3a2152047c4bd1d11002e7ea80410015020620b94b50b7e1bf40c6400b8152002c040840304e602a40058081014a226a040c11301022eb4669808f18261b7c2cd812504b21daa047c0a904be020604780a88017002c633859b00322eb46098081024902a60548bad0156006400540ab81522eb465580a51a3e304c1ff8007029a349c66980ab152a061c105876507e202b600494b281570ffc0548bad029a1a0c1f68009069202c2054cc130dbe0b5405280a918ce002c473801d008a34cc030806d1a1102a616a80a8814b304c0558c67014a2eb436f859b0cfe44d41b08bad2992046a055c0a50153015400540a5814a16a41f6895e814b004c005408f8066002a03ec06500c21c1a034c68307da101c141406180d21bf402080a90016018437a86fb008a01e4002890b29e20e1c05286e70366230403e864f079e0d842b48c8080fb15a46b8406980c2023c37a86fd00821bec02280a900f2001448594f1070e497437384a700c606cc05680691b32325c6b88a7706c212c409c884729fe2402034c005011e02b437a86fd0082242c0548061070e0294034807d130a260430180ab01d901a605686fb0dea01040228079121653c4348806910c2221c77a8b62815b1b0c1f48f3f06ae1ca4056844680c3023c37a86fd00821bec02280a900f200144858387014a497437386cf17da25bc6218c35065e02ac34580c307d23cfc1ab868700c22bc2061c4e316f2069c09d81b117f2060449b40ab8d8629147ba803904561cac2e2829e811f1bd437e80410df601140548079000a242c0478c43186a255419784e30156242444381a7096902ae02286830772033c07c408f81861bd437e80410152023c64b80ab04ba2c0a047c0050d86122c37a86fd0082242c37d8045015201e4a788387014a1a443ed88a3157a194c04740c38dea010437d8045015201e4002890b29e20e1c44380ab0d221f6ca1a40ab8dea1bf40208005121602a41c380a51302325c301890901d902a60038004814b0014003800512161bd437e86fb008201141c38c2118ea354c0348b3a811300aca7a40798bd217b46cc406ba23e3662034c0c70e2a058a002c0410dea019437a86fd000a017600c8002800b1c3c37a8a050df601140028a4104ba194433a82a880571024b01924b045a27ec204805d07c600aa02ec409249608b411182312c06017436787c3126e12b40d28031042e0b3202ec40924960f8ca7187310b22003a029c26d0111011e399851f0e6100de1428a4b08121384925812b1555009637786308027006400486850dfa52cc009841f00be0d649994013804a00240a68007003600bc06680db004608542528037010a453400989b8806f009401780db094a001c2678479099500960048fac80330024a1880191f5a0a4200cc14d0772000400c806b0012001c3428fad008a009402790e3037a189449690e502aa262a012c033029a00247d68007003202ac0234019829a00cc1dc806b001250c400385312aca011414886d10d9617d40008733049629b40fe8893006d00264738033018600943428009003226f4183847111c500663428053001200cc0618025029a001c342830b00ba006403c85cc803300cc01293290032053400386e30156163436b86fd0dea011a02ec6850066030c012830b06b2002400386cb08e2034c02f4009806650c4342842b004a4ca400c814d01ae03942e5820500ea51c4035800900d201743088fd503210176a18814d000e1b8cad8927b0152116c36b811f0ece01742d840698d0a014e17d86a68013080c06894310d0a559430d957b0bea202c98481cf0011009634280532aca1b2c003814d0e4614c436885f5254605cc00c92db25061a1c1ac80a501ae172c03a8069027a1c0c0124069829a01acab285e70a62001c0658fd50bc20ee403484b30345032e0038531029a0092052c4711546017a029c6850f45011e03580a480331a14070830900a6038400c868508e2080c0234053a8621b4c342818911ce0a3c238814d1faa014c08683b90195006636995b101c21a1436783090066001c08e81770032) (ReplayFast.packedGroup 6 0x9d4007809517be2974037409b97be13ac5b14091808202440478071035a28ec34180cb06ae0354073828300d246cc31d4091808202446ac808f0be1024602094db17be0cbc0388ccf013e03ac007408f800e01040388ccf065e026c5ef800f04c2479c3f28275033101c603885ad011601040388a3b011e1064360408f80e2001c02080a5002e01c46bb852f17be16b4a78832f1476003c3f5804500f20bb464e86fd083a0272038c79500c901ae0388041199e001c03583f1015a0152038c071008229740b7807680e3010434c94f1002e0f9ca5c8181082e0cbc37e80ef22d601043998edb1aed01ae0208d93008228ec0358077075229746ac88e700e202d203bc04100aa1ea2035c041065e01bc3338bdf00aa0984007405f92260314074405b92ee29ba01cc00b240a12aa00ac6f50e1a02f43f58fad0d1e0cd41c6805f018e217428d808e801f503400a8d8d001e032400b8d710a5e16d4035402594ba29aa007cd71004a00546c6940d0072332c389800f1446310c67b8a5d0e82016c64b4039801e33dc00a8d8d004a2af46218d99281a29743878a6b07e2288c066808b00ee2f6c096803880ef154492185290d9a039400b40259aa651dc00ac015157a01dc621890b002e00946658d530a5a04dc03087111b322974072880d01c101de6cc80771996242c00b8d710a5e16ac3888c431456091426e88f7192e1b9c37d812d008a17b41ea4077802a2af448580171ae214bca06860e802b240c5158091002a332a01cc0cf0ec64e8a012cc431aa60184094400f801e1ea40128ccb120201dc01c8abc80ef003c03b403998860d8c5ed8b5d10e653243f087cb119100960078bdb084628ac20481b70fd600ac01c8c97008a4f0455e89dd2876028c5ae887304da2262007c357001e00ac9e0400f80ae325c6218ccb015228ac6cc8d71057601142f680cd1aa60184012800f0fb62aca066cd710b4e16ac00b8d8d0b6a03b2007c1d305620f2c1b1871306620334161852909621fc41e083f1243a1cc43998103001d035610d80d481db36646b8852f281a447a064c1ad01960324052c90b014903260648cca819f0b94a2a87910f26458c4038379024e10b205dc08b0f5102d62b9800a802b354c2e781b5019e33dc05a8673002e3dd42d9822b07d616b400a818103aa02ecae540cf8846033c04d80ec819f026c6218bdb0f0a3662064c7a9188621cc3334077884600e667b83eb145601dc11580c9007203cc0678cca81e710242f793c0819f33dc1f58077019200e44858c431b322f6c1dd828106b619941f8878480ef36646c6825f199624046b880cf0e3e01dc62183eb17b6088c0a18b5d03aa060408b40cf988636642de80cf00c2005c53b85b5264603dc42686870fee2ad439840ef8dbe22aa076c7a919ee0fcc64b86fd07e20eec3988687281a1fac6cc89010dfe0112072c7eb0e661cc402285b30d0e1ce2065c56d0d06032a070c417192d016e02d8ccb128622c4096884b24862a442da801681033f540208ce6801b003404040dd801a064a06dc00d01f9035e006845e81a700341b540cf801a051a066c00d1499032e00693ba8193003493340c7801a14f2061c00d0b2502d60068a448167003412440a9801a2642052c00d0755028600688d681370034245408f801a09f2031c00d074d017e00695f0809b00348c24011802229bc5fc88dd1859005e7ea804100c6013400b805f1afa0ea4050405f801a01342458016809b30d40268d830cf6005c5e6826100be199c12f8cbc80bf2f340478cbd186a013402f408f9412005c047809180c209e2047c903002d01360268033011e32f461a804d002e0534004801919d60d24037404d801a005c340954503da32f402680450a6209543338c34809b005c0488ceb1ebe351436e8bcd00aa018461a804d1911024602a8090812b19f40984091986a32f41b18bcd19120fcc2758b50802f005c003804101223f546c14091808202447ea8c34812301040488fd516a1024604880631faa01045048017048a19740208aaf01ba3512048cfd50db6010464487fb22c6010404894f1112102460208fd5002e19ec0038d828117003481d40179faa005c045804119d5022e04580411af9022e04a8041155e022c65e801708c653c46c38033179a19e40484095808253c46c18d8708c62abc33a8a6b07e21fac031834700890246aa380fe8117542404582550082199c047c6771b0d022e064808f0116199c6c186751b0d023e06480ef011702cc036c0130039005e00b804100d9005e1d9801680db022c0368057002d022e0368257002d01b600b889b197a2f3461a8b5104b207b4333405f82c2360a026c06d1b0d005e026805f01160484642801702b1022e026805f230632246c1846316a2361c3fd91630e1e19d44484085917a0112026c05f008200348c18007029a2f343408c8903da01cc2d88fd310ee0132039c14d003901360268b5080bf460c0208c348053189c079400d801a23ea010d33716050036010805f001a002c37186e10052005c4284021801a0214010863d01150086039800d0d8a1b0c04794c11b7e0084892408f810a00349b7808b81223a3a042c073001a002c37186e1011610846df8109026a0214744802109422462045c073001a1b8c36286c30dc2190c05a808b1b7e005c014826d110e))) (q (ReplayFast.packedGroup 6 0x2c41dc870f1eba207c01080dc8053005406b802d14a61f0c001826d008e005414a8fd501620ee483890790052000201dc031212626fa018c72f0e66106c4df402d805a1dcc0238015000e0a4c00180310e5e538c968873307e2106c04686a71442018c136870b103e5034061803a811b001c001826d008e00543b982930ce61a74031870b21960232031c707077100c600180470ee600b4003825f00c6106c204872d0d4a02ac5ca8a2100610236a06803a80c7001c12f873100c61c840464063806a007c1ec8063135102363538003008e1dcc1f1835d235204240168309006300d4018801501ae057c22590251faa526a023c6fd082e011ca5a81db1d8e4654003825f01b64a0c20e80e902120054043c3950292002a042c0170e220114007807902a2033494f948880f7021c010804880eb1b342a7800480e7003408a80e3264a0b341b6807501620ee486580c720e501be34b84190e6a45bc20e8007064e023413680b1077203046a0406780660f944d8405d80460114006800f010a02d405985ed020d00667ea8018809b013414a402784c2479c3f087db10fe47541b180f48033017400a8045001e503433d801901620534013825d013e028c052871301bd009e0a68007009201b401380370e820fcc03780d48033003c33d8015008a503400c87e122c6219c9a786510c9601b200cc00f0cf6005402285e900320124051865108f9006600780670ff60062033c00f0cf6005402285e900ce1824433944f00d9019e00a80450ca2479c0364019a3ce01ca00ac1010df61c1c19e87eb07e2005405a800d0dbe1c3c33b84fd224202b200ac0150fd63eb4347800705760064207835b00ce195c03d94cb104100663f58fad11be0cac0038019228e505a00cc0150576239c06187eb1f5a0cac0b385c9144202c4006800f016e119c26b401582ce3eb4005809b11ce02742e488e3002a030c00780b1003211ac05bc5eb01c90276473800b002e1c4446f86730d06005400c80b1001e17ac0bf409b8d1e1a7c035c0230d061a047ea800d001e02ec94b402580c21cca003c90b002e3f5400684e300d60334030809d0e5e16cc2c1884710ca0384ad28007001e02dc91093e1004a026a05bc02322f61a94195869a813b3f544858017001a01ac03080cd01c21cb405c402584ba0092035c90b002e3f54003800f0b5601ac34386970d1e011400685e9283616cc3938165015e0272035c5ab1faa001c007867b1216005c388940d0d3e1a0c00685eb283616cc458911f109614a435f852f016e165403540e58e1e274a054c4e3002d0206890803680ff02a403f85670101023e27b808e80b70aa4333865100d90106020805a801f010400740e180820392008c04100210086020802080f3010403c40538082014a06ec041034d013e020804e81ab01040c740b7808202da01ec041007900ee020803a808b010402240d380822a02067c04129d1033602083868197010413a40c980820bd2063c0410fdd030e02087a8817b01042b640bb8082575a05ac04112dd02ce0208984815f01044fc40ad808226ba054c04119e102960208c04814701045fc409f80822fb204dc041184102460208b56811f010448d40858082251a03ec041172101ce0208c5280e301044cf406d80822c4a035c041178d01960208b7880b3010456d404980822bc201bc0411639009e0208b02804b010459d400d808200640068cfb00e6010451e8007003301040078b6300b200946c981b30082003467d832f003228ec0138ccf036e32740b18045006e030a013c0411216005c00c8ac3065e0eec8f381870fc21f6c447886722d601241f881af0b660934022402580822d8c02c800f001a33ec19780191586173c03e8025004e333c8f387e10fb6219c8ea81af008a0e8437d8fad0fd632741f895bb0302061c00b85a70a6a168406e855c804f01040068cfb065e006420487eb0056011490e816301663272012c04114b900360208019158600346c9820b004a019420b87eb008a009c5ef8055001e0e2c5b140278dfa105ca5981db0fd60d9c1f293510066022c441819b01a60692006c02500ca105c1b386fd0032242c3f5800d004e205a006c041004a019437e8773003228ec0068723050d0196020832f00322b0c64e80651ab2187445187e3107601ac6c9890b002e561c020800708de003a035c0650b9e01f2032c041065e32741b0802500ca364c0358d770de6022c0208d7700322b0c19786df0b4e005ca78852f0026003c52e8a6b076e0212035c041065e2f7c00e804106c2003c3d4809504c2514c35a94f10fc2219c30684672689019602085ab004a001c05d8041193a001c007890b29e20cbc36f87170fca1e3a012c041004a01940038d9280cb010403291fd1ab10196012801900d9009602080251b26010448580171aee14bc0d9804100322b0c4858017199e061c197836304ea1b7c077838123aa16cc39e83c306923272012c02500820cbc00c8ac30416333c36f8c9d14ba1d02012c041065e006456185cf00fa09d436f806507e20092032c0411aee333c00c8ac3065e1b7ca5985b3051629741b2801680330104197807104ea333c1b1808f012233ec00c806b001e02545ef83a900c90066020809119f60cbc0388ccf06c602bc04f80190135027e020809119f60cbc0388ccf06c6) (q (ReplayFast.packedGroup 5 0x3447ea80cb00160cf434e897f0e620fc4890807e80171a940018681002a3f5402280790002032c00c806b00361a0c339800b26de020c015400b801e002c23380b113a5002e26784ab0015006e37e839f083a017a002c02300e20034007808f0169000e00080190dfa0e7c20e80150d3e1a9c0018055000a00742e58a21003652ec053801f006a1224225401b8d3e1a9c00080190006015419e8687002a006c02280cb001a01dc00780b100b6028c15b80648037001c00080190dfa1a9c19e800300aa00141cf801d0b96107451083b50035007600080190dfa0e7c35380050096000c02a80071ec652cc010838d00390086136870b007a02c4467401d8d4e000400c841d0dfa0e7c00294b3083e2884001804b067a000400c80070dfa015400d868d076a000400c805504da52cc1f880071ec6032c03b803d02a6020200dc26d0e16207c021800d0162012405f8058800b000400c86fd0006015434f839f002a006c01784a50039000e353869f0002006437e839f002a000c049801b005e025c25280050b3e002400ec4890051001639185a913623f54009400386b21bf41cf8913018a238a000c0030d06022c033869f0d4e1a54471841b0002169c2e580248003000c341869f0056001c00180670d061a7c34a86a711c6056c20d83590d0e00cc1f2814d002a0004030868d007600c4031835f02221c2c1ee800d05620212000c0030d061a9c1f28015000e019c34f869511c6056c07d8359029a1e547ea8045001a0ee40dd92310002064402780511036036423984e50379000e00a802100060264005400380061b340038005004200ac34f871f0aa21bd412f92db001a0074a068015008a1b3c48a87bf002e22041ef402b802a1a540434021802a011c00186f5000e001400e805d0042000c37a800d000e001400e86cd0e3e01d42a8802b0d4a04240b8808900de0d72015c721000e000c002801d0dea1b3c12f86950e4e1ca434e94df0f7e0f641ed813f22b201cc0d24021a2961a7c3538695144200841f191a88043000c39486870042001c002801d0dea030c007800d0d9e00544ae83d9006a0ac4a44887d10ca00a423380b1019100a626780388043001c00180050d9e1b3412f8015103601d49a285530e3e1c8c0fb869f006a262a001c015008e00a436a804d000e097c001826d005a19cc01580530e0e003405880210e1e277403d402b8e3e00ac05040538e8a09b4031870b00a6011400780b10ca2034c7ae402d8ee611c4353802d2ac646a4510800704be011c3b9801500521b5402686a7005a48340018fd5004100b63538409093e538c1ad924b0221008666d826d001a) (ReplayFast.packedGroup 4 0x400c86fd0e12000c00b87110002006437e8015008a0034003800f281a19d40028009001601f404a80ef0d7e21e40788929223d002e00080190dfa0034003800f000a00240138675002a01143d380588013000c00b80050002033c003800d1de2003a002c0050d061a84343800d000e003c15c800301520032003c0050006005c000801900aa0024a5983f10016001c05a400b8002006402a80092966107c20e868104a200140348012800f3e541828071021e02f2002c003002e000400c8015067a00143408fd500aa00240a68471008a00341ac94b30bda0fc448980ad00e202d405784270a5e1bbc1808800800b000400c86fd0e12001400180170e22000400c8015008a003400780770162016c0059296800b001c00180170002006437e868306b211c47ea800d019a001448980e0800f006c00080190dfa001c02b83a9067a000c00a8709002e0114007940d001a19d40088651003a1ef2008c6750e224a5c02088b11096004415e801d806e02441c1806c8037000400c8fd500ee003c00a80450006005c38880b100b600fc005c6510091000e00185350b4e002c200854e8017000400c80031fc6006c06885a70759000e00080190dfa0e7c00380030ce61a04346806b0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40149 : (runProg 6 (evenMask 217) (s40149,get4 s40149 0) p40149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h46 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u108 := (R u44 Z2242 44)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7322 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z4631,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1579 u63 63),(R Z5346 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2567,(R Z6162 u116 116),Z2567,Z2567⟩⟩,⟨⟨(R u76 Z182 76),Z3808,(R (R Z7559 u104 104) u116 116),(R u76 Z182 76)⟩,⟨Z940,(R Z4982 u107 107),Z940,Z940⟩,⟨(R Z1759 u102 102),(R Z5479 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6594 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4150 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,(R (R Z5098 u84 84) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z5665,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z6850,Z3071,Z3071⟩⟩,⟨⟨Z599,(R Z4354 u117 117),Z599,Z599⟩,⟨Z1359,(R Z5213 u107 107),Z1359,Z1359⟩,⟨Z2313,(R Z5824 u117 117),Z2313,Z2313⟩,⟨Z3441,(R Z6990 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3674,(R Z7356 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),Z4668,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1600,(R Z5380 u90 90),Z1600,Z1600⟩,⟨Z2618,Z6245,Z2618,Z2618⟩⟩,⟨⟨(R u38 Z266 38),Z3861,(R (R Z7595 u28 28) u116 116),(R u38 Z266 38)⟩,⟨Z980,Z5019,Z980,Z980⟩,⟨(R Z1815 u107 107),(R Z5523 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6729 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4199,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R (R Z5129 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u38 Z2032 38),Z5687,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u126 Z3208 126),(R Z6891 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z644,Z4422,Z644,Z644⟩,⟨Z1386,(R Z5249 u107 107),Z1386,Z1386⟩,⟨(R Z2346 u125 125),Z5958,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3488,Z7059,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,(R Z7424 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z4906 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1649,(R (R Z5404 u90 90) u117 117),Z1649,Z1649⟩,⟨(R Z2660 u116 116),Z6338,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3955,Z7661,(R u7 Z309 7)⟩,⟨Z1049,Z5049,Z1049,Z1049⟩,⟨(R u44 Z1833 44),Z5567,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u57 Z2948 57),Z6781,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4236,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1193,(R (R Z5159 u84 84) u107 107),Z1193,Z1193⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨Z3324,(R Z6922 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z679,Z4496,Z679,Z679⟩,⟨(R Z1469 u30 30),(R Z5279 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 Z2430 127),Z6029,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3524,Z7100,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3775,(R Z7507 u104 104),Z88⟩,⟨Z882,(R Z4940 u90 90),Z882,Z882⟩,⟨(R u65 Z1701 65),Z5448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2689 u56 56),(R Z6442 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4100,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z329 71)⟩,⟨Z1088,(R (R Z5075 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u38 Z1877 38),(R Z5618 u107 107),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6815,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4291 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1239 57),(R Z5185 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2198 44),(R (R Z5792 u107 107) u117 117),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3378,Z6953,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R Z4576 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),(R Z5315 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6090,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3568,(R Z7228 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z7327 u104 104),(R u1 Z7 1)⟩,⟨Z758,Z4644,Z758,Z758⟩,⟨(R u127 Z1583 127),(R (R Z5354 u90 90) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2582,Z6182,Z2582,Z2582⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,Z7569,(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,(R Z4993 u107 107),Z958,Z958⟩,⟨(R Z1763 u102 102),Z5486,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2848 u56 56),(R Z6622 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4160 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1125,(R (R Z5106 u84 84) u107 107),Z1125,Z1125⟩,⟨(R u7 Z1990 7),Z5670,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6864 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z615,Z4376,Z615,Z615⟩,⟨Z1369,Z5220,Z1369,Z1369⟩,⟨(R Z2320 u46 46),Z5838,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3447,(R (R Z6999 u28 28) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R (R Z7390 u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z799,(R Z4680 u117 117),Z799,Z799⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5385 u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6262,Z2629,Z2629⟩⟩,⟨⟨Z287,Z3868,Z7612,Z287⟩,⟨Z989,(R (R Z5025 u107 107) u117 117),Z989,Z989⟩,⟨Z1819,Z5527,Z1819,Z1819⟩,⟨(R u57 Z2935 57),(R Z6746 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4213,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z5133 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R u127 Z3255 127),Z6895,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z650,Z4448,Z650,Z650⟩,⟨Z1390,Z5253,Z1390,Z1390⟩,⟨(R u126 Z2384 126),Z5974,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z7069,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,Z7489,(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z4915 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1657 u128 128),(R (R Z5413 u90 90) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2664 u116 116),(R Z6363 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4056,(R Z7676 u116 116),(R u7 Z316 7)⟩,⟨Z1060,(R Z5059 u84 84),Z1060,Z1060⟩,⟨Z1837,(R Z5573 u117 117),Z1837,Z1837⟩,⟨(R u121 Z2953 121),(R Z6796 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4256 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1205 u56 56),(R Z5165 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2167,Z5769,Z2167,Z2167⟩,⟨Z3339,Z6931,Z3339,Z3339⟩⟩,⟨⟨Z689,Z4508,Z689,Z689⟩,⟨Z1475,Z5285,Z1475,Z1475⟩,⟨(R u127 Z2441 127),Z6038,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3530,Z7146,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,Z7513,(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R Z4946 u90 90),Z909,Z909⟩,⟨(R u38 Z1723 38),(R Z5464 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2740,Z6466,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z333 71),Z4114,(R Z7782 u104 104),(R u71 Z333 71)⟩,⟨(R Z1098 u30 30),(R (R Z5080 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5628 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z3020 57),Z6820,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4298 u90 90) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1276 121),(R Z5195 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2244 44),(R (R Z5798 u107 107) u117 117),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3386,Z6960,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4596 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1541 126),(R Z5321 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),Z6106,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7294,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7335,(R u1 Z15 1)⟩,⟨Z782,Z4654,Z782,Z782⟩,⟨(R u127 Z1588 127),(R Z5358 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2596,Z6202,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,Z7582,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z967 u84 84),Z4997,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u120 Z2857 120),Z6650,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4167 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R (R Z5111 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5675 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6881 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z625,Z4394,Z625,Z625⟩,⟨Z1375,Z5233,Z1375,Z1375⟩,⟨Z2326,Z5845,Z2326,Z2326⟩,⟨Z3454,Z7026,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,Z7405,(R u65 Z31 65)⟩,⟨(R u76 Z803 76),Z4701,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1634,(R Z5391 u90 90),Z1634,Z1634⟩,⟨Z2635,Z6298,Z2635,Z2635⟩⟩,⟨⟨(R Z296 u102 102),Z3876,(R Z7630 u116 116),(R Z296 u102 102)⟩,⟨Z1023,Z5036,Z1023,Z1023⟩,⟨Z1824,Z5549,Z1824,Z1824⟩,⟨(R u57 Z2940 57),Z6755,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z447,Z4223,Z447,Z447⟩,⟨(R u71 Z1169 71),(R Z5149 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z5700,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6900,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z654,Z4474,Z654,Z654⟩,⟨(R u76 Z1426 76),Z5269,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2396 u102 102),(R Z5990 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3506,Z7075,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,Z7495,(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z4921 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R Z5427 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,Z6378,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z320 71),Z4068,(R (R Z7743 u28 28) u104 104),(R u71 Z320 71)⟩,⟨(R Z1074 u117 117),(R Z5065 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5592,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2961 121),Z6803,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4275 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u120 Z1212 120),(R Z5170 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2185 u108 108),(R Z5775 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3353,(R Z6936 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z699,Z4561,Z699,Z699⟩,⟨Z1484,Z5293,Z1484,Z1484⟩,⟨(R u44 Z2459 44),Z6049,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3545,(R (R Z7165 u104 104) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R Z7524 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z4954,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1736,Z5468,Z1736,Z1736⟩,⟨Z2745,(R Z6527 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4126 u84 84) u90 90),(R Z7821 u116 116),(R u7 Z337 7)⟩,⟨Z1103,(R (R Z5086 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u38 Z1928 38),Z5636,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3033 57),Z6830,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4316,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1282 u90 90),(R Z5201 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2250 44),(R Z5805 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3413,Z6965,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R Z4604 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R (R Z5331 u90 90) u107 107),Z1553,Z1553⟩,⟨(R u57 Z2525 57),Z6122,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3593,Z7300,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7341 u116 116),(R u65 Z19 65)⟩,⟨Z788,(R Z4660 u117 117),Z788,Z788⟩,⟨(R u127 Z1594 127),(R Z5375 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2611,(R Z6226 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z247,Z3854,(R Z7590 u28 28),Z247⟩,⟨Z973,Z5014,Z973,Z973⟩,⟨Z1797,(R Z5499 u117 117),Z1797,Z1797⟩,⟨(R u127 Z2868 127),(R (R Z6682 u104 104) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4176 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R Z5122 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5681,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z6887,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z632,Z4403,Z632,Z632⟩,⟨Z1379,Z5242,Z1379,Z1379⟩,⟨Z2336,(R Z5858 u117 117),Z2336,Z2336⟩,⟨Z3470,Z7054,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z7416,Z35⟩,⟨(R u1 Z814 1),(R Z4715 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,(R Z5398 u90 90),Z1640,Z1640⟩,⟨Z2656,Z6318,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R Z7645 u28 28),(R u7 Z304 7)⟩,⟨Z1038,Z5042,Z1038,Z1038⟩,⟨Z1828,(R Z5557 u107 107),Z1828,Z1828⟩,⟨(R u57 Z2944 57),Z6770,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4228,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5755 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z6918,Z3318,Z3318⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4488,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5273 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2412,Z6006,Z2412,Z2412⟩,⟨Z3517,Z7089,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,Z7501,(R u65 Z69 65)⟩,⟨Z875,Z4931,Z875,Z875⟩,⟨(R u65 Z1694 65),Z5441,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,Z6398,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z325 71),(R Z4088 u107 107),(R (R Z7752 u28 28) u116 116),(R u71 Z325 71)⟩,⟨Z1079,(R (R Z5069 u84 84) u117 117),Z1079,Z1079⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4283 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u120 Z1224 120),(R Z5178 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 Z2191 44),(R Z5784 u117 117),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3372,Z6946,Z3372,Z3372⟩⟩,⟨⟨Z703,Z4568,Z703,Z703⟩,⟨(R Z1495 u125 125),(R Z5299 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6070,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3551,(R Z7178 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z164,Z3801,(R (R Z7529 u28 28) u116 116),Z164⟩,⟨Z924,(R Z4962 u117 117),Z924,Z924⟩,⟨Z1752,(R Z5474 u107 107),Z1752,Z1752⟩,⟨(R u62 Z2781 62),(R Z6546 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4136 u84 84),(R Z7840 u116 116),(R u7 Z341 7)⟩,⟨Z1113,(R (R Z5093 u84 84) u107 107),Z1113,Z1113⟩,⟨(R (R u38 Z1948 38) u46 46),Z5645,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u121 Z3048 121),(R Z6841 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4340,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2259 44),Z5817,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R Z4616 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,(R Z5338 u90 90),Z1559,Z1559⟩,⟨(R u121 Z2547 121),Z6142,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z7309,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z7323,(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z4632,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,(R (R Z5348 u90 90) u117 117),Z1580,Z1580⟩,⟨Z2570,Z6170,Z2570,Z2570⟩⟩,⟨⟨(R u76 Z185 76),Z3809,(R Z7564 u116 116),(R u76 Z185 76)⟩,⟨Z941,Z4984,Z941,Z941⟩,⟨(R Z1760 u102 102),Z5481,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6602,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4152 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,(R Z5100 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z5666,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u44 Z3079 44),Z6856,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z602,(R Z4356 u117 117),Z602,Z602⟩,⟨(R Z1363 u28 28),Z5215,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2316 u46 46),Z5826,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,(R Z6993 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,(R (R Z7357 u28 28) u104 104),(R u65 Z24 65)⟩,⟨(R u76 Z796 76),Z4675,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1606,(R (R Z5382 u90 90) u107 107),Z1606,Z1606⟩,⟨Z2619,Z6246,Z2619,Z2619⟩⟩,⟨⟨(R u38 Z267 38),Z3862,(R Z7596 u28 28),(R u38 Z267 38)⟩,⟨Z982,(R Z5022 u107 107),Z982,Z982⟩,⟨(R Z1816 u107 107),Z5524,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6734,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4200,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z5130 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u38 Z2041 38),Z5688,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 Z3209 126),Z6892,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z646,Z4440,Z646,Z646⟩,⟨Z1387,Z5250,Z1387,Z1387⟩,⟨(R Z2347 u125 125),Z5962,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,Z7061,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7428,(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4907 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u128 128),(R Z5406 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2661 u116 116),Z6350,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3966,(R Z7671 u116 116),(R u7 Z310 7)⟩,⟨Z1050,(R Z5052 u117 117),Z1050,Z1050⟩,⟨Z1834,(R Z5568 u117 117),Z1834,Z1834⟩,⟨(R u121 Z2949 121),(R Z6791 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4239 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1194,(R (R Z5160 u84 84) u107 107),Z1194,Z1194⟩,⟨(R u44 Z2140 44),(R Z5764 u117 117),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3325,Z6923,Z3325,Z3325⟩⟩,⟨⟨Z680,(R Z4498 u117 117),Z680,Z680⟩,⟨(R Z1470 u30 30),(R Z5280 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,Z6030,Z2431,Z2431⟩,⟨Z3525,Z7101,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,Z7509,(R u7 (R u1 Z89 1) 7)⟩,⟨Z885,(R Z4942 u90 90),Z885,Z885⟩,⟨(R u65 Z1703 65),Z5449,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2691 u56 56),Z6446,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R (R Z7766 u28 28) u116 116),(R u71 Z330 71)⟩,⟨Z1089,(R (R Z5076 u84 84) u90 90),Z1089,Z1089⟩,⟨(R u38 Z1879 38),(R Z5619 u107 107),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6816 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4292 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1242 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,(R Z5794 u107 107),Z2200,Z2200⟩,⟨Z3382,Z6956,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z4584,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1530 126),(R Z5317 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6094 u116 116),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3569,Z7232,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7332,(R u1 Z12 1)⟩,⟨Z774,Z4649,Z774,Z774⟩,⟨Z1584,(R Z5355 u90 90),Z1584,Z1584⟩,⟨Z2584,Z6186,Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3824,Z7572,(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,Z4994,Z961,Z961⟩,⟨(R Z1764 u102 102),Z5488,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6634 u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4162 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1126,(R Z5108 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1992 7),(R Z5672 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6867 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z618,Z4384,Z618,Z618⟩,⟨Z1370,Z5228,Z1370,Z1370⟩,⟨Z2321,(R Z5839 u117 117),Z2321,Z2321⟩,⟨Z3449,Z7003,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7398,(R u65 Z28 65)⟩,⟨Z800,Z4688,Z800,Z800⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,(R Z6274 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z290,Z3873,(R Z7621 u116 116),Z290⟩,⟨(R Z991 u28 28),(R Z5027 u107 107),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u44 Z1820 44),Z5530,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2936 57),Z6748,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z436,Z4215,Z436,Z436⟩,⟨(R u71 Z1163 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5694 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3256 127),(R Z6896 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z651,Z4451,Z651,Z651⟩,⟨Z1391,(R Z5254 u117 117),Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z5977,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z7070,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7490,(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z4916 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z5419,Z1659,Z1659⟩,⟨Z2665,Z6366,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),(R Z4058 u90 90),(R (R Z7695 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z1070,(R Z5060 u84 84),Z1070,Z1070⟩,⟨(R u44 Z1838 44),Z5575,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2955 121),Z6797,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,(R Z4260 u90 90),Z493,Z493⟩,⟨(R Z1206 u56 56),(R Z5166 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2171,(R Z5770 u117 117),Z2171,Z2171⟩,⟨Z3341,Z6932,Z3341,Z3341⟩⟩,⟨⟨Z692,(R Z4554 u107 107),Z692,Z692⟩,⟨Z1476,(R Z5288 u117 117),Z1476,Z1476⟩,⟨(R u127 Z2443 127),Z6042,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3531,(R Z7147 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,Z7516,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4947 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1724 38),Z5465,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2741,(R Z6486 u116 116),Z2741,Z2741⟩⟩,⟨⟨Z334,Z4116,(R Z7798 u104 104),Z334⟩,⟨(R Z1100 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5630,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z3021 57),Z6822,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4299 u90 90) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1277 121),(R Z5196 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2245 44),(R Z5800 u107 107),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3388,(R Z6961 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4598 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),(R (R Z5323 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z6110,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z7295,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7336,(R u1 Z16 1)⟩,⟨(R Z783 u12 12),Z4655,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1589 127),(R Z5361 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2607 u116 116),Z6206,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,(R Z7586 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z968 u84 84),(R Z4998 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1790,Z5494,Z1790,Z1790⟩,⟨(R u120 Z2858 120),(R Z6654 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4168 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R Z5113 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6884,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z626,Z4396,Z626,Z626⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨Z2330,(R Z5848 u117 117),Z2330,Z2330⟩,⟨Z3456,(R (R Z7029 u104 104) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7409 u116 116),(R u65 Z32 65)⟩,⟨Z804,Z4703,Z804,Z804⟩,⟨Z1635,(R (R Z5393 u90 90) u117 117),Z1635,Z1635⟩,⟨Z2651,Z6302,Z2651,Z2651⟩⟩,⟨⟨(R Z297 u102 102),Z3877,(R Z7633 u28 28),(R Z297 u102 102)⟩,⟨Z1025,Z5037,Z1025,Z1025⟩,⟨Z1825,(R Z5552 u107 107),Z1825,Z1825⟩,⟨(R u57 Z2941 57),(R Z6762 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z457,Z4224,Z457,Z457⟩,⟨(R u71 Z1171 71),(R Z5150 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),(R Z5703 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6901,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,Z4476,Z657,Z657⟩,⟨Z1427,Z5270,Z1427,Z1427⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨Z3509,Z7076,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R Z7496 u104 104),(R u65 Z66 65)⟩,⟨Z859,Z4925,Z859,Z859⟩,⟨(R u1 Z1678 1),Z5429,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2674,(R Z6382 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),Z4076,(R (R Z7746 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R Z1075 u117 117),(R Z5066 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5596,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),(R Z6804 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4276 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u120 Z1217 120),(R Z5172 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2186 u108 108),Z5777,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3355,Z6937,Z3355,Z3355⟩⟩,⟨⟨Z700,Z4562,Z700,Z700⟩,⟨Z1485,(R Z5294 u117 117),Z1485,Z1485⟩,⟨(R u44 Z2461 44),Z6050,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3546,Z7173,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R Z7525 u28 28),Z141⟩,⟨(R Z915 u90 90),Z4956,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1740,(R Z5469 u117 117),Z1740,Z1740⟩,⟨Z2772,(R Z6534 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4128 u84 84) u90 90),Z7822,(R u7 Z338 7)⟩,⟨Z1105,(R Z5088 u84 84),Z1105,Z1105⟩,⟨(R u38 Z1931 38),Z5638,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3034 57),Z6832,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4322,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5202 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2253 44),(R (R Z5807 u107 107) u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3417,(R Z6969 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4607 u107 107) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,(R Z5333 u90 90),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z6130 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z7301,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7347,(R u65 Z20 65)⟩,⟨(R u76 Z790 76),Z4665,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u127 Z1595 127),(R Z5376 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2612 u116 116),Z6234,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z261,Z3858,(R Z7591 u28 28),Z261⟩,⟨Z974,Z5015,Z974,Z974⟩,⟨Z1803,Z5501,Z1803,Z1803⟩,⟨(R u127 Z2869 127),Z6713,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4184 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z5682,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),Z6888,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z635,Z4404,Z635,Z635⟩,⟨Z1381,(R Z5243 u117 117),Z1381,Z1381⟩,⟨(R Z2342 u125 125),(R Z5864 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3471,Z7055,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,Z7417,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z4716 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1643,(R (R Z5399 u90 90) u117 117),Z1643,Z1643⟩,⟨Z2657,Z6322,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z3898,(R Z7646 u28 28),(R u7 Z305 7)⟩,⟨Z1041,(R Z5043 u117 117),Z1041,Z1041⟩,⟨(R u44 Z1829 44),(R Z5562 u117 117),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2945 57),Z6772,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4231,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1177,(R Z5155 u84 84),Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z5756 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4490,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1447,Z5275,Z1447,Z1447⟩,⟨Z2423,(R Z6010 u104 104),Z2423,Z2423⟩,⟨Z3519,Z7095,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7502 u28 28),(R u65 Z70 65)⟩,⟨Z877,Z4932,Z877,Z877⟩,⟨(R u65 Z1695 65),(R Z5445 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2681,(R Z6410 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z326 71),Z4092,(R Z7753 u28 28),(R u71 Z326 71)⟩,⟨Z1082,(R Z5071 u84 84),Z1082,Z1082⟩,⟨(R u38 Z1873 38),Z5612,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6809,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4284 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u120 Z1228 120),(R (R Z5179 u84 84) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 Z2194 44),(R Z5789 u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3373,Z6947,Z3373,Z3373⟩⟩,⟨⟨Z704,Z4571,Z704,Z704⟩,⟨(R Z1496 u125 125),Z5301,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2484,Z6074,Z2484,Z2484⟩,⟨Z3563,Z7203,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3803,(R Z7530 u28 28),(R Z165 u12 12)⟩,⟨Z926,Z4964,Z926,Z926⟩,⟨Z1753,(R Z5475 u107 107),Z1753,Z1753⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z6550 u28 28) u104 104),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4140 u84 84),(R Z7842 u116 116),(R u7 Z342 7)⟩,⟨Z1114,(R Z5095 u84 84),Z1114,Z1114⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5648 u117 117),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6843 u28 28) u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4342,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5819 u117 117),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3427,(R Z6980 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4622,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,(R Z5340 u90 90),Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6146,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7314,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z7325,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z4635 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,(R Z5350 u90 90),Z1581,Z1581⟩,⟨Z2576,Z6174,Z2576,Z2576⟩⟩,⟨⟨(R Z190 u84 84),Z3818,Z7567,(R Z190 u84 84)⟩,⟨Z942,(R Z4987 u117 117),Z942,Z942⟩,⟨(R Z1761 u102 102),Z5482,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2816 126),Z6606,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4154 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,(R Z5102 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1986 7),Z5667,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6858 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z605,Z4364,Z605,Z605⟩,⟨(R Z1364 u28 28),Z5216,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2318 u46 46),Z5830,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3445,(R Z6995 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R Z7361 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),Z4676,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1614,(R (R Z5383 u90 90) u107 107),Z1614,Z1614⟩,⟨Z2620,(R Z6254 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z268,Z3864,Z7598,Z268⟩,⟨Z983,(R Z5023 u107 107),Z983,Z983⟩,⟨(R Z1817 u107 107),Z5525,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6735,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z5131 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u38 Z2045 38),(R Z5689 u117 117),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6893,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z647,Z4442,Z647,Z647⟩,⟨Z1388,Z5251,Z1388,Z1388⟩,⟨(R u126 Z2377 126),Z5966,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R (R Z7481 u104 104) u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R Z4909 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u128 128),(R (R Z5408 u90 90) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2662 u116 116),Z6354,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4050 u84 84),(R Z7673 u104 104),(R u7 Z314 7)⟩,⟨Z1051,(R (R Z5057 u84 84) u90 90),Z1051,Z1051⟩,⟨(R u44 Z1835 44),Z5570,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2951 121),Z6793,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4240 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1199,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1199,Z1199⟩,⟨(R u44 Z2151 44),Z5766,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z4500 u117 117),Z683,Z683⟩,⟨(R Z1471 u30 30),(R (R Z5281 u107 107) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 Z2435 127),Z6031,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3527,(R Z7131 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R Z7510 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z887,(R (R Z4943 u90 90) u107 107),Z887,Z887⟩,⟨(R u65 Z1704 65),(R Z5450 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2729,(R Z6454 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z331 71),Z4104,(R Z7767 u28 28),(R u71 Z331 71)⟩,⟨Z1092,(R (R Z5078 u84 84) u90 90),Z1092,Z1092⟩,⟨Z1897,(R (R Z5621 u107 107) u117 117),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6817,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4295 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1248 57),(R Z5193 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z5796 u107 107),Z2207,Z2207⟩,⟨Z3384,(R Z6957 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4592 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1535 126),(R (R Z5318 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6098,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3570,(R (R Z7255 u28 28) u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7333 u28 28),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),Z4650,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1585,(R Z5356 u90 90),Z1585,Z1585⟩,⟨Z2585,(R Z6194 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3825,(R Z7576 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z964 u84 84),Z4995,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨(R (R Z2850 u56 56) u63 63),Z6642,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4164 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1127,(R Z5109 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R Z5673 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6872 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z620,(R Z4388 u107 107),Z620,Z620⟩,⟨Z1372,Z5229,Z1372,Z1372⟩,⟨Z2322,Z5841,Z2322,Z2322⟩,⟨Z3451,(R Z7004 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7399,(R u65 Z29 65)⟩,⟨(R u76 Z801 76),(R Z4695 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5388 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2633,(R Z6286 u116 116),Z2633,Z2633⟩⟩,⟨⟨Z294,Z3874,Z7622,Z294⟩,⟨(R Z992 u28 28),(R Z5032 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1822,Z5545,Z1822,Z1822⟩,⟨(R u57 Z2938 57),Z6749,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z440,Z4216,Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z5136 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5696,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3257 127),Z6898,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z652,Z4452,Z652,Z652⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨(R u126 Z2390 126),Z5978,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R Z7072 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R Z7491 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R Z4917 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z5424,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6370,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),(R Z4060 u90 90),(R Z7734 u28 28),(R u71 Z318 71)⟩,⟨(R Z1072 u117 117),(R Z5063 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1848,Z5579,Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z6800,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4266 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1207 u56 56),(R Z5167 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2180,Z5772,Z2180,Z2180⟩,⟨Z3351,Z6933,Z3351,Z3351⟩⟩,⟨⟨Z693,(R Z4556 u107 107),Z693,Z693⟩,⟨Z1479,Z5290,Z1479,Z1479⟩,⟨(R Z2449 u107 107),Z6046,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3533,(R Z7156 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R Z7520 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4948 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1726,Z5466,Z1726,Z1726⟩,⟨Z2743,Z6490,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z335 7),(R Z4123 u84 84),(R Z7801 u116 116),(R u7 Z335 7)⟩,⟨(R Z1101 u30 30),(R (R Z5082 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1923 u117 117),Z5632,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3022 57),Z6823,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4300 u90 90) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1279 121),(R Z5198 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2247 44),(R Z5802 u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3390,Z6962,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R Z4600 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),(R Z5325 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),Z6114,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7297 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7337,(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z4658 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1591,(R (R Z5373 u90 90) u107 107),Z1591,Z1591⟩,⟨(R Z2608 u116 116),(R Z6214 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,(R Z7588 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,Z5000,Z969,Z969⟩,⟨Z1791,(R Z5495 u117 117),Z1791,Z1791⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6661,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4170 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R Z5115 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5678 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3181 62),Z6885,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z628,Z4399,Z628,Z628⟩,⟨Z1377,(R Z5238 u107 107),Z1377,Z1377⟩,⟨Z2332,(R Z5853 u117 117),Z2332,Z2332⟩,⟨Z3458,Z7037,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,Z7411,(R u65 Z33 65)⟩,⟨Z808,Z4704,Z808,Z808⟩,⟨Z1637,(R Z5395 u90 90),Z1637,Z1637⟩,⟨Z2652,(R Z6310 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R Z298 u102 102),Z3878,Z7637,(R Z298 u102 102)⟩,⟨Z1028,(R Z5038 u117 117),Z1028,Z1028⟩,⟨(R u44 Z1826 44),(R Z5553 u107 107),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u57 Z2942 57),Z6766,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z458,Z4226,Z458,Z458⟩,⟨(R u71 Z1172 71),(R Z5151 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5753 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6903,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,(R Z4478 u107 107),Z663,Z663⟩,⟨(R u76 Z1430 76),Z5271,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2402,Z6001,Z2402,Z2402⟩,⟨Z3512,Z7082,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,Z7498,(R u65 Z67 65)⟩,⟨Z864,Z4927,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5433,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,Z6390,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),Z4084,(R (R Z7749 u28 28) u104 104),(R u71 Z322 71)⟩,⟨Z1076,(R Z5067 u84 84),Z1076,Z1076⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5608 u107 107),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2963 121),Z6806,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R (R Z4278 u90 90) u107 107),Z519,Z519⟩,⟨Z1222,(R Z5173 u84 84),Z1222,Z1222⟩,⟨Z2187,(R Z5779 u117 117),Z2187,Z2187⟩,⟨Z3357,Z6939,Z3357,Z3357⟩⟩,⟨⟨Z701,Z4563,Z701,Z701⟩,⟨Z1487,Z5296,Z1487,Z1487⟩,⟨Z2463,Z6054,Z2463,Z2463⟩,⟨Z3547,Z7174,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3795,(R (R Z7526 u28 28) u104 104),(R Z162 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),Z4959,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1741,Z5471,Z1741,Z1741⟩,⟨(R u62 Z2777 62),(R Z6538 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4131 u84 84),(R (R Z7825 u104 104) u116 116),(R u7 Z339 7)⟩,⟨Z1107,(R Z5090 u84 84),Z1107,Z1107⟩,⟨(R u38 Z1937 38),(R Z5639 u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6833,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4332,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5203 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2254 44),(R Z5809 u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3422,(R Z6972 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4608 u107 107) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1555,(R Z5334 u90 90),Z1555,Z1555⟩,⟨(R u121 Z2541 121),Z6134,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z7307,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7353 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),Z4666,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 Z1597 127),(R Z5377 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2613,Z6238,Z2613,Z2613⟩⟩,⟨⟨(R u38 Z263 38),Z3859,(R (R Z7592 u28 28) u104 104),(R u38 Z263 38)⟩,⟨Z976,Z5016,Z976,Z976⟩,⟨(R Z1813 u107 107),(R Z5504 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2908 120),Z6719,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4192 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R Z5125 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5683 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),Z6889,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z637,(R Z4408 u117 117),Z637,Z637⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z5895,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3472,Z7056,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R Z7418 u104 104),(R u1 Z37 1)⟩,⟨(R u1 Z821 1),(R Z4904 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1644,(R Z5401 u90 90),Z1644,Z1644⟩,⟨Z2658,Z6326,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z3914,(R (R Z7650 u28 28) u116 116),(R u7 Z306 7)⟩,⟨Z1044,Z5045,Z1044,Z1044⟩,⟨Z1831,Z5564,Z1831,Z1831⟩,⟨(R u57 Z2946 57),Z6779,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4232,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1182,(R (R Z5157 u84 84) u107 107),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z5757 u107 107) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4492,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,(R Z5277 u107 107),Z1461,Z1461⟩,⟨(R Z2426 u63 63),Z6018,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3521,Z7096,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7503,(R u65 Z71 65)⟩,⟨Z879,(R Z4933 u117 117),Z879,Z879⟩,⟨(R u65 Z1698 65),Z5446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2682,Z6422,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z327 71),Z4094,(R (R Z7754 u28 28) u104 104),(R u71 Z327 71)⟩,⟨Z1083,(R (R Z5073 u84 84) u90 90),Z1083,Z1083⟩,⟨(R u38 Z1874 38),(R Z5613 u117 117),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6812,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z531,(R Z4286 u90 90),Z531,Z531⟩,⟨(R Z1229 u84 84),(R Z5181 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2195 44),(R Z5790 u107 107),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3375,(R Z6949 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z705,Z4572,Z705,Z705⟩,⟨(R Z1497 u125 125),Z5305,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6078,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3805,Z7533,(R Z166 u12 12)⟩,⟨Z935,Z4967,Z935,Z935⟩,⟨Z1754,(R Z5476 u107 107),Z1754,Z1754⟩,⟨(R u62 Z2790 62),(R Z6558 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4142 u84 84),(R (R Z7846 u104 104) u116 116),(R u7 Z343 7)⟩,⟨Z1115,(R Z5096 u84 84),Z1115,Z1115⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5663 u107 107),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z6846 u28 28) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4344,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1352,Z5210,Z1352,Z1352⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨Z3428,Z6983,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4624,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1565,(R Z5342 u90 90),Z1565,Z1565⟩,⟨(R Z2556 u117 117),(R Z6150 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3611,Z7320,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,Z7326,(R u1 Z6 1)⟩,⟨Z754,(R Z4636 u117 117),Z754,Z754⟩,⟨Z1582,(R Z5353 u90 90),Z1582,Z1582⟩,⟨Z2581,Z6178,Z2581,Z2581⟩⟩,⟨⟨Z194,Z3821,(R Z7568 u28 28),Z194⟩,⟨Z943,Z4989,Z943,Z943⟩,⟨Z1762,(R Z5484 u117 117),Z1762,Z1762⟩,⟨Z2825,(R Z6610 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4156 u84 84) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1124,(R Z5103 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R Z5668 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6861 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z609,Z4374,Z609,Z609⟩,⟨(R Z1365 u28 28),(R Z5218 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2319 u46 46),(R Z5833 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,(R (R Z6996 u28 28) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3679,Z7363,(R u65 Z26 65)⟩,⟨Z798,(R Z4679 u117 117),Z798,Z798⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5384 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6258,Z2623,Z2623⟩⟩,⟨⟨Z284,Z3866,Z7599,Z284⟩,⟨Z986,(R Z5024 u107 107),Z986,Z986⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6737,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4208,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R Z5132 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),Z5691,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3254 127),Z6894,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z649,Z4443,Z649,Z649⟩,⟨Z1389,Z5252,Z1389,Z1389⟩,⟨(R u126 Z2380 126),Z5970,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z7068,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z7486 u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z4912 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1656 u128 128),(R Z5410 u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2663 u116 116),(R Z6362 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4052 u84 84),Z7675,(R u7 Z315 7)⟩,⟨Z1054,(R Z5058 u84 84),Z1054,Z1054⟩,⟨(R u44 Z1836 44),Z5572,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2952 121),Z6795,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,Z4248,Z484,Z484⟩,⟨Z1203,(R (R Z5163 u84 84) u107 107),Z1203,Z1203⟩,⟨(R Z2161 u46 46),Z5768,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨Z686,Z4506,Z686,Z686⟩,⟨(R Z1472 u30 30),(R Z5283 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u127 Z2437 127),Z6034,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3528,(R (R Z7135 u28 28) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R Z7512 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R Z4945 u90 90),Z897,Z897⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2735,Z6462,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4108 u117 117),(R (R Z7768 u28 28) u116 116),(R u71 Z332 71)⟩,⟨Z1095,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1095,Z1095⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5623 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z577 76),(R Z4296 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1274 121),(R Z5194 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2243 44),(R Z5797 u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3385,Z6959,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4594 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1536 126),(R Z5320 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,Z6102,Z2507,Z2507⟩,⟨Z3572,Z7293,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7334,(R u1 Z14 1)⟩,⟨(R Z780 u12 12),Z4651,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 Z1586 127),(R Z5357 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2586,Z6198,Z2586,Z2586⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R Z7578 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z966 u84 84),Z4996,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1787,(R Z5490 u117 117),Z1787,Z1787⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6646 u116 116),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z387,(R Z4165 u84 84),Z387,Z387⟩,⟨Z1128,(R Z5110 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1995 7),(R Z5674 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6876 u104 104) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z621,Z4392,Z621,Z621⟩,⟨Z1373,(R Z5231 u117 117),Z1373,Z1373⟩,⟨Z2325,(R Z5843 u117 117),Z2325,Z2325⟩,⟨Z3452,(R Z7025 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z7401 u28 28),(R u65 Z30 65)⟩,⟨(R u76 Z802 76),(R Z4696 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1633,(R Z5390 u90 90),Z1633,Z1633⟩,⟨Z2634,Z6294,Z2634,Z2634⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R (R Z7625 u104 104) u116 116),(R Z295 u102 102)⟩,⟨(R Z996 u28 28),Z5034,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u44 Z1823 44),(R Z5547 u117 117),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2939 57),Z6752,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z446,(R Z4220 u107 107),Z446,Z446⟩,⟨(R u71 Z1167 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5698 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6899 u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z653,Z4464,Z653,Z653⟩,⟨Z1393,(R Z5268 u107 107),Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z5982,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,Z7073,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,Z7492,(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z4919 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5425,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6374,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),Z4064,(R Z7742 u28 28),(R u71 Z319 71)⟩,⟨(R Z1073 u117 117),(R (R Z5064 u84 84) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5582 u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R Z6801 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4268 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1210,(R (R Z5168 u84 84) u117 117),Z1210,Z1210⟩,⟨(R Z2183 u108 108),Z5774,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3352,Z6934,Z3352,Z3352⟩⟩,⟨⟨Z696,Z4560,Z696,Z696⟩,⟨Z1481,Z5292,Z1481,Z1481⟩,⟨Z2454,Z6047,Z2454,Z2454⟩,⟨Z3534,(R Z7158 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,(R Z7523 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z913 u84 84),(R Z4950 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1729 38),Z5467,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2744,(R Z6526 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z336 7),(R Z4124 u84 84),(R (R Z7810 u104 104) u116 116),(R u7 Z336 7)⟩,⟨(R Z1102 u30 30),(R (R Z5083 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1925 38),(R Z5634 u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3032 57),(R Z6829 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4308 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1280 121),(R (R Z5199 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2248 44),(R (R Z5803 u107 107) u117 117),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3412,Z6964,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),(R Z4603 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1547 u90 90),(R Z5328 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2524 57),Z6118,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7338 u104 104),(R u1 Z18 1)⟩,⟨Z787,(R Z4659 u117 117),Z787,Z787⟩,⟨(R u127 Z1592 127),(R Z5374 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2610 u116 116),Z6222,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3839,(R Z7589 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z971,(R Z5012 u107 107),Z971,Z971⟩,⟨Z1794,Z5497,Z1794,Z1794⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6678 u104 104),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4172 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1137 7),(R Z5121 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5680,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6886,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z629,Z4400,Z629,Z629⟩,⟨Z1378,Z5241,Z1378,Z1378⟩,⟨Z2334,Z5855,Z2334,Z2334⟩,⟨Z3469,Z7039,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7413 u28 28),(R u65 Z34 65)⟩,⟨Z811,(R Z4713 u117 117),Z811,Z811⟩,⟨Z1638,(R Z5397 u90 90),Z1638,Z1638⟩,⟨Z2655,Z6314,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z302 7),Z3879,(R Z7641 u116 116),(R u7 Z302 7)⟩,⟨Z1032,Z5040,Z1032,Z1032⟩,⟨(R u44 Z1827 44),(R (R Z5555 u107 107) u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2943 57),Z6767,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z459,Z4227,Z459,Z459⟩,⟨(R u71 Z1174 71),(R Z5152 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5754 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z6905,Z3317,Z3317⟩⟩,⟨⟨(R Z673 u30 30),Z4484,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u76 Z1439 76),Z5272,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2408,Z6002,Z2408,Z2408⟩,⟨Z3515,Z7084,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7499 u116 116),(R u65 Z68 65)⟩,⟨Z869,(R Z4928 u107 107),Z869,Z869⟩,⟨(R u65 Z1692 65),(R Z5439 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2676,(R Z6394 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z324 71),(R Z4086 u107 107),(R Z7751 u28 28),(R u71 Z324 71)⟩,⟨Z1077,(R Z5068 u84 84),Z1077,Z1077⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5610,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6807,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4280 u90 90) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u120 Z1223 120),(R Z5176 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2188 u108 108),Z5781,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3359,Z6940,Z3359,Z3359⟩⟩,⟨⟨Z702,Z4564,Z702,Z702⟩,⟨Z1490,Z5298,Z1490,Z1490⟩,⟨(R u44 Z2472 44),(R Z6062 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3550,Z7176,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3799,(R Z7528 u28 28),(R Z163 u12 12)⟩,⟨Z919,Z4960,Z919,Z919⟩,⟨Z1746,(R Z5473 u107 107),Z1746,Z1746⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6542 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4132 u84 84),(R (R Z7835 u104 104) u116 116),(R u7 Z340 7)⟩,⟨Z1108,(R Z5092 u84 84),Z1108,Z1108⟩,⟨(R (R u38 Z1945 38) u46 46),Z5641,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u121 Z3046 121),(R Z6837 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4336 u107 107),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R Z1312 u28 28),(R (R Z5204 u90 90) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2256 44),(R (R Z5812 u107 107) u117 117),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3424,Z6973,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),(R Z4614 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1556,(R (R Z5336 u90 90) u117 117),Z1556,Z1556⟩,⟨(R u121 Z2542 121),Z6138,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z7308,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R Z7355 u28 28),(R u65 Z22 65)⟩,⟨Z794,Z4667,Z794,Z794⟩,⟨(R u127 Z1598 127),(R (R Z5378 u90 90) u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2617,Z6242,Z2617,Z2617⟩⟩,⟨⟨(R u38 Z265 38),Z3860,(R Z7594 u28 28),(R u38 Z265 38)⟩,⟨Z977,(R Z5017 u117 117),Z977,Z977⟩,⟨Z1814,Z5522,Z1814,Z1814⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6722,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4196,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R Z5128 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z5685,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z6890,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z641,Z4416,Z641,Z641⟩,⟨Z1385,Z5248,Z1385,Z1385⟩,⟨(R Z2345 u125 125),Z5954,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3475,(R Z7058 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R Z7421 u116 116),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z4905 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1646,(R Z5403 u90 90),Z1646,Z1646⟩,⟨Z2659,(R Z6330 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z308 7),Z3947,Z7654,(R u7 Z308 7)⟩,⟨Z1046,(R Z5047 u117 117),Z1046,Z1046⟩,⟨(R u44 Z1832 44),Z5566,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u57 Z2947 57),Z6780,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,Z4235,Z473,Z473⟩,⟨Z1187,(R (R Z5158 u84 84) u107 107),Z1187,Z1187⟩,⟨(R Z2131 u107 107),(R Z5759 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3323,Z6921,Z3323,Z3323⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4494,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1464,(R Z5278 u107 107),Z1464,Z1464⟩,⟨Z2429,(R Z6022 u116 116),Z2429,Z2429⟩,⟨Z3522,(R Z7097 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z7506,Z87⟩,⟨Z881,Z4935,Z881,Z881⟩,⟨(R u65 Z1700 65),Z5447,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2686,Z6438,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z328 71),Z4096,(R (R Z7757 u28 28) u116 116),(R u71 Z328 71)⟩,⟨Z1086,(R (R Z5074 u84 84) u90 90),Z1086,Z1086⟩,⟨(R u38 Z1876 38),Z5615,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6813 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4288 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1235,(R (R Z5183 u84 84) u117 117),Z1235,Z1235⟩,⟨(R u44 Z2196 44),(R Z5791 u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3376,Z6950,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R Z4575 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1498 u125 125),(R Z5308 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6082 u104 104),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3566,Z7218,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3806,(R Z7544 u116 116),(R u76 Z178 76)⟩,⟨Z938,Z4977,Z938,Z938⟩,⟨Z1758,(R (R Z5477 u107 107) u117 117),Z1758,Z1758⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6562 u28 28) u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4143 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,(R Z5097 u84 84),Z1118,Z1118⟩,⟨Z1977,Z5664,Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z6849,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4352,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1358,Z5212,Z1358,Z1358⟩,⟨Z2310,Z5823,Z2310,Z2310⟩,⟨Z3430,Z6986,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),Z4628,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,(R Z5345 u90 90),Z1574,Z1574⟩,⟨Z2560,Z6158,Z2560,Z2560⟩,⟨Z3613,Z7321,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40149 ok40149)
