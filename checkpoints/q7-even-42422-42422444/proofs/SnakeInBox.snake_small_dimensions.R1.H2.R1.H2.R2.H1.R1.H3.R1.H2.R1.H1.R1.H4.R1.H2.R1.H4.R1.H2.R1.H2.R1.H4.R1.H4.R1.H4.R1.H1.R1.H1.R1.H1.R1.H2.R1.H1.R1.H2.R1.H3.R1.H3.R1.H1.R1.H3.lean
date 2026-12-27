import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s22863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641295912) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 828743704423596040) (lf 22542605918217) (lf 22542605918217)) (lf 6107603027) (lf 3260687)) (node (node (lf 1400971) (lf 102261695397940) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 792710506137124876) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3547567)) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 828755800259641370) (lf 12953575599) (lf 12953575599)) (lf 15638257831) (lf 3416479)) (node (node (lf 120956615032972) (lf 126458870415456) (lf 120956615032972) (lf 120956615032972)) (node (lf 99739700883462732043010058) (lf 909828291610361904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958565) (lf 15301640203))) (node (node (node (lf 1597579) (lf 1117009263874179112) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 738665111585325064) (lf 102816082665643) (lf 102816082665643)) (lf 102762974726248130400518164) (lf 3162395)) (node (node (lf 253963) (lf 1026937269984591924) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 855765297221861396) (lf 1466419) (lf 1466419)) (lf 14967070879) (lf 3424597)) (node (node (lf 1252013892092182534) (lf 9150611991234194735176) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 106115691389105) (lf 96761587040288) (lf 106115691389105) (lf 106115691389105)) (lf 136904835899593) (lf 1138728)) (node (node (lf 12819095703) (lf 134702523547656) (lf 12819095703) (lf 12819095703)) (node (lf 100344827939109294114897932) (lf 127555697705048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1007723) (lf 774702702281457688))) (node (node (node (lf 9463472261) (lf 11543150636) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 936823494653018120) (lf 97318390292621) (lf 97318390292621)) (lf 66526426865689) (lf 3424553)) (node (node (lf 1695919) (lf 15435874356) (lf 1695919) (lf 1695919)) (node (lf 12416508055) (lf 855765298966937620) (lf 12416508055) (lf 12416508055)) (lf 140752589668572) (lf 3342687)) (node (node (lf 48929945329673) (lf 13691076684) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505183301) (lf 8560036937906308562980) (lf 55530505183301) (lf 55530505183301)) (lf 7315497005) (lf 1035930178205564986)) (node (node (lf 15235063971) (lf 1103478676735262756) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 1071971067906162768) (lf 6375989323) (lf 6375989323)) (lf 17181819070) (lf 8043645190834743672856))) (node (node (node (lf 79791760605869320014209030) (lf 981879283881033772) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 666609715228344332) (lf 3154468903) (lf 3154468903)) (lf 120410684874907) (lf 3424565)) (node (node (lf 11879456905) (lf 1026922976736215098) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909034) (lf 7453277321781414592534) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 107598678076773038304280612) (lf 3285391)) (node (node (lf 10404224882845061103626) (lf 14227947604) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 44535120437257) (lf 936849888703545382) (lf 44535120437257) (lf 44535120437257)) (lf 974899) (lf 13691347020)) (node (node (lf 94569074278532) (lf 134704134553680) (lf 94569074278532) (lf 94569074278532)) (lf 12396576851988690042896) (lf 3449251) (lf 981868288764755992)))) (node (node (node (node (lf 155659) (lf 102261695397928) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 675614716802023432) (lf 57727112241161) (lf 57727112241161)) (lf 14295916691) (lf 3195157)) (node (node (lf 9887797105876965343236) (lf 1116998268757737524) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416605713) (lf 936849886958714892) (lf 35737416605713) (lf 35737416605713)) (lf 1810645) (lf 3342661)) (node (node (lf 10182981044251920580612) (lf 8412634141893413404744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819325103) (lf 792718201376342042) (lf 12819325103) (lf 12819325103)) (lf 16040911015) (lf 3539325)) (node (node (lf 2214846487) (lf 126459138850916) (lf 2214846487) (lf 2214846487)) (node (lf 120410416455883) (lf 855780692129726512) (lf 120410416455883) (lf 120410416455883)) (lf 2007269) (lf 15436177510))) (node (node (node (lf 873787397950750852) (lf 1035951066443415592) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 828753600028393480) (lf 783720904639398026) (lf 783720904639398026)) (lf 1098999269653364884) (lf 3211553)) (node (node (lf 385055) (lf 1117009263874179124) (lf 385055) (lf 385055)) (node (lf 1466515) (lf 81369766297620) (lf 1466515) (lf 1466515)) (lf 1826975) (lf 3178841)) (node (node (lf 10671562903) (lf 8043735291414593568844) (lf 10671562903) (lf 10671562903)) (node (lf 140750441922744) (lf 12348751904) (lf 140750441922744) (lf 140750441922744)) (lf 136355080077512) (lf 112155286732811)) (node (node (lf 53330676293657) (lf 1103463281961631756) (lf 53330676293657) (lf 53330676293657)) (node (lf 121510062301325) (lf 1071961172301348926) (lf 121510062301325) (lf 121510062301325)) (lf 893021) (lf 8412490000317058220056))) (node (node (node (lf 11074117765) (lf 105564659515436) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 8560226073697495678984) (lf 130304007577741) (lf 130304007577741)) (lf 66526426767385) (lf 3309867)) (node (node (lf 2214731789) (lf 9150449853951027707962) (lf 2214731789) (lf 2214731789)) (node (lf 104465954128022) (lf 1071938082557329428) (lf 104465954128022) (lf 104465954128022)) (lf 6913040483) (lf 3375461)) (node (node (lf 10330573015638421438472) (lf 8412697198885266473044) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 97926681079912863791333380) (lf 8560081973902582349860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 12885426187)) (node (node (lf 12013887651) (lf 1103496268921569316) (lf 12013887651) (lf 12013887651)) (lf 1712335) (lf 2105569) (lf 8412616101106624823320))) (node (node (node (lf 83572548509828) (lf 8486511174787770613804) (lf 83572548509828) (lf 83572548509828)) (node (lf 7449468967) (lf 8191020978444014092300) (lf 7449468967) (lf 7449468967)) (lf 999919527894007962) (lf 3391803)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 1044936278686892054) (lf 105015911211163) (lf 105015911211163)) (lf 130307766132901) (lf 3359091)) (node (node (lf 14698143899) (lf 1008926170412744794) (lf 14698143899) (lf 14698143899)) (node (lf 57730333810761) (lf 1071957877524906022) (lf 57730333810761) (lf 57730333810761)) (lf 811091) (lf 14227767307)) (node (node (lf 125355869642884) (lf 134705744511044) (lf 125355869642884) (lf 125355869642884)) (lf 114912858317001) (lf 3227913) (lf 1008889886529028120)))) (node (node (node (node (lf 548899) (lf 1008916274136809512) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 747672307484590088) (lf 57727649128457) (lf 57727649128457)) (lf 14698569875) (lf 3162391)) (node (node (lf 112711552868493) (lf 1117002666804314164) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681310224) (lf 6493929535256949604372) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1576312652513787934) (lf 3342667)) (node (node (lf 10268876933) (lf 116561655005256) (lf 10268876933) (lf 10268876933)) (node (lf 12819325087) (lf 747687700647411744) (lf 12819325087) (lf 12819325087)) (lf 66527500755017) (lf 83569997447179)) (node (node (lf 4228112411) (lf 136354877866086) (lf 4228112411) (lf 4228112411)) (node (lf 981897982089117834) (lf 1071953475720118320) (lf 981897982089117834) (lf 981897982089117834)) (lf 66528440295513) (lf 16643981323))) (node (node (node (lf 2483101701) (lf 1117018059967332392) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 828759097586614280) (lf 1417261) (lf 1417261)) (lf 1728663) (lf 3326241)) (node (node (lf 1187979) (lf 1026943867054456884) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 6494001592850987663380) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 53332689952801) (lf 3391835)) (node (node (lf 18143619768341) (lf 9150539935839179931724) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 130849266237472) (lf 5033730115) (lf 5033730115)) (lf 109412288176133265261412394) (lf 126453166161972)) (node (node (lf 87046201075363972919787536) (lf 1103509461987557396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1062963875027697804) (lf 114355115524164) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2105565) (lf 1008889885857579032))) (node (node (node (lf 188423) (lf 8265060173910305767468) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 5682263784414951669772) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 104576584825608357357961290) (lf 3178801)) (node (node (lf 3288473609) (lf 8265096210403906191418) (lf 3288473609) (lf 3288473609)) (node (lf 12953526425) (lf 82467935748118) (lf 12953526425) (lf 12953526425)) (lf 15369789635) (lf 3506533)) (node (node (lf 101715094446217) (lf 8412724220483030745172) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503843529) (lf 828755801064947750) (lf 15503843529) (lf 15503843529)) (lf 16040911055) (lf 1008916274136809479)) (node (node (lf 29140078338083) (lf 1103509463195516966) (lf 29140078338083) (lf 29140078338083)) (lf 14966972619) (lf 17248821441) (lf 9150503878454858579992))) (node (node (node (lf 109961364504713) (lf 125355869110316) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819243183) (lf 7453178237092054122508) (lf 12819243183) (lf 12819243183)) (lf 6241869901) (lf 3162431)) (node (node (lf 10403094675) (lf 981890278997311552) (lf 10403094675) (lf 10403094675)) (node (lf 104466155389082) (lf 1044917583901917206) (lf 104466155389082) (lf 104466155389082)) (lf 1099008067021611172) (lf 3449251)) (node (node (lf 120409073901723) (lf 125358956118106) (lf 120409073901723) (lf 120409073901723)) (node (lf 15638077641) (lf 7674638261661448142890) (lf 15638077641) (lf 15638077641)) (lf 2007267) (lf 119856096428122)) (node (node (lf 88859811084653856798556166) (lf 1103512766159634536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123709085524113) (lf 3178765) (lf 125354526933016)))) (node (node (node (node (lf 1335429) (lf 1117004865827602472) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 1044909887320227848) (lf 58827831877675) (lf 58827831877675)) (lf 102762974726248130400632900) (lf 3293463)) (node (node (lf 7527046280383705464964) (lf 13690830900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995961004) (lf 8559964871516177481748) (lf 105564995961004) (lf 105564995961004)) (lf 15101321375) (lf 3244369)) (node (node (lf 954846693886673028) (lf 1008916274808094792) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356162593) (lf 936839987327189024) (lf 35738356162593) (lf 35738356162593)) (lf 57731139051561) (lf 126453166161960)) (node (node (lf 6375858207) (lf 134699301470216) (lf 6375858207) (lf 6375858207)) (node (lf 42336231399437) (lf 114361557975108) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988130267224) (lf 900803493189976088))) (node (node (node (lf 4630618117) (lf 918828887084269612) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 8781442887394336833544) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769429) (lf 3227943)) (node (node (lf 1433739) (lf 1117015860944044084) (lf 1433739) (lf 1433739)) (node (lf 12416606375) (lf 7010555462912068419604) (lf 12416606375) (lf 12416606375)) (lf 123710025212113) (lf 3162463)) (node (node (lf 48930482233367) (lf 123158993305676) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161633475) (lf 1071984262045827104) (lf 14161633475) (lf 14161633475)) (lf 7315742797) (lf 954865381221548043)) (node (node (lf 2886000675) (lf 1103509462390210586) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 130849266401348) (lf 1695823) (lf 1695823)) (lf 140753864851676) (lf 8264979098121896673304))) (node (node (node (lf 79790579942186610048679940) (lf 8486457131592242069548) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 6272559594774731063308) (lf 3288719403) (lf 3288719403)) (lf 104576584825607806998102042) (lf 3309873)) (node (node (lf 5436219409) (lf 981886980462428218) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261784) (lf 828753600967917590) (lf 136352328261784) (lf 136352328261784)) (lf 1035953273856082082) (lf 3441003)) (node (node (lf 101165338640520) (lf 1026937270387376212) (lf 101165338640520) (lf 101165338640520)) (node (lf 126457663258818) (lf 8560081975002093977638) (lf 126457663258818) (lf 126457663258818)) (lf 958547) (lf 981896878281670732)) (node (node (lf 55528894341157) (lf 134702523875376) (lf 55528894341157) (lf 55528894341157)) (lf 16040845519) (lf 3252619) (lf 954846691000483864))) (node (node (node (lf 352267) (lf 136350985551916) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 828755799320117260) (lf 16040452267) (lf 16040452267)) (lf 15101305051) (lf 3350935)) (node (node (lf 14161207443) (lf 125357211287616) (lf 14161207443) (lf 14161207443)) (node (lf 1432179870104141854) (lf 6272640667264605274138) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 131407277777123) (lf 3187075)) (node (node (lf 14832328845) (lf 136354072559706) (lf 14832328845) (lf 14832328845)) (node (lf 127557309112456) (lf 909820589123387434) (lf 127557309112456) (lf 127557309112456)) (lf 1859763) (lf 15033171979)) (node (node (lf 15503515811) (lf 666607513789169672) (lf 15503515811) (lf 15503515811)) (lf 1008921229322190992) (lf 3326221) (lf 136349643374616))))) (node (node (node (node (node (lf 155653) (lf 426024) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 666607517547266056) (lf 57727112241189) (lf 57727112241189)) (lf 1745107) (lf 3293455)) (node (node (lf 1663115) (lf 12482723892) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 8560081960708442816524) (lf 35737416622125) (lf 35737416622125)) (lf 15101305037) (lf 3195205)) (node (node (lf 46732801122323) (lf 7822338331533634011208) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581247) (lf 765696603612069914) (lf 1581247) (lf 1581247)) (lf 16040911075) (lf 3441021)) (node (node (lf 14765162636) (lf 15033253984) (lf 14765162636) (lf 14765162636)) (node (lf 99740291179273090748661770) (lf 101166881636400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958549) (lf 15301959780))) (node (node (node (lf 1335443) (lf 1008926169741606952) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 8560027915313891016712) (lf 102815948431523) (lf 102815948431523)) (lf 134155184283858) (lf 3195163)) (node (node (lf 385035) (lf 1035944469373550644) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 81368424120340) (lf 3959857203) (lf 3959857203)) (lf 14967070927) (lf 3473749)) (node (node (lf 1252017190694215686) (lf 126457259802696) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 141300197695665) (lf 96762929217568) (lf 141300197695665) (lf 141300197695665)) (lf 136355080093924) (lf 918828891312324652)) (node (node (lf 14966579351) (lf 134699301765128) (lf 14966579351) (lf 14966579351)) (node (lf 130306155323595) (lf 1044957171689521246) (lf 130306155323595) (lf 130306155323595)) (lf 1007707) (lf 7084324427007554584600))) (node (node (node (lf 10000343173) (lf 1116987273641361452) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 74772696825864) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769417) (lf 3457321)) (node (node (lf 927837191354318986) (lf 868404) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819259559) (lf 8781505944386189901844) (lf 12819259559) (lf 12819259559)) (lf 140752589668560) (lf 3408225)) (node (node (lf 48930482233353) (lf 1117004865827848268) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042054213) (lf 8560054952304818077732) (lf 55531042054213) (lf 55531042054213)) (lf 15906676941) (lf 102263910383674)) (node (node (lf 11476983971) (lf 792723702625468452) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 8781695128555888640080) (lf 7449731147) (lf 7449731147)) (lf 17181687998) (lf 105563317338136))) (node (node (node (lf 110510650499205) (lf 119858310889516) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243499) (lf 7453151215494289850380) (lf 4228243499) (lf 4228243499)) (lf 999920078253867210) (lf 3473717)) (node (node (lf 14026940553) (lf 125356808634426) (lf 14026940553) (lf 14026940553)) (node (lf 11585104751532957909018) (lf 792716003695263766) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 107598678076771388835266596) (lf 3309935)) (node (node (lf 10404368998033136959498) (lf 1117009263874359380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57730333745221) (lf 101166210547750) (lf 57730333745221) (lf 57730333745221)) (lf 1007715) (lf 1026937269984591879)) (node (node (lf 125355869642914) (lf 134705745166440) (lf 125355869642914) (lf 125355869642914)) (lf 12396644407632502292496) (lf 3514795) (lf 119856968712216)))) (node (node (node (node (lf 286731) (lf 12482723880) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 8559964864919107715080) (lf 26940786647049) (lf 26940786647049)) (lf 1794259) (lf 3227925)) (node (node (lf 81000834017446539126980612) (lf 954873077803057204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 1044936278015803404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1810637) (lf 3162443)) (node (node (lf 10268876947) (lf 112163608428616) (lf 10268876947) (lf 10268876947)) (node (lf 12819325087) (lf 7453277323980437848090) (lf 12819325087) (lf 12819325087)) (lf 1908841) (lf 3383707)) (node (node (lf 4228128799) (lf 15301689444) (lf 4228128799) (lf 4228128799)) (node (lf 8043708269824413548682) (lf 7674755358550294872112) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007253) (lf 868363))) (node (node (node (lf 1089541) (lf 15033172008) (lf 1089541) (lf 1089541)) (node (lf 837765199746654346) (lf 747672310840082440) (lf 837765199746654346) (lf 837765199746654346)) (lf 134155184283796) (lf 3244321)) (node (node (lf 647199) (lf 1008926169741606964) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 1071938082556870676) (lf 12550824099) (lf 12550824099)) (lf 1843297) (lf 3277145)) (node (node (lf 1253527) (lf 8265096220299510841420) (lf 1253527) (lf 1253527)) (node (lf 140750441922736) (lf 104458168549408) (lf 140750441922736) (lf 140750441922736)) (lf 61030076604459) (lf 116553870114827)) (node (node (lf 10625612834976808763408) (lf 1103472078054785036) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 130306155323533) (lf 936853182003937342) (lf 130306155323533) (lf 130306155323533)) (lf 1711434936395595868) (lf 94568200896536))) (node (node (node (lf 11074183301) (lf 9150449846254446313516) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1044909887320686600) (lf 130303739076749) (lf 130303739076749)) (lf 12691792317210304249880) (lf 3326251)) (node (node (lf 3288473613) (lf 109963645616186) (lf 3288473613) (lf 3288473613)) (node (lf 101167016493206) (lf 6272586621870053474326) (lf 101167016493206) (lf 101167016493206)) (lf 7181475939) (lf 3391845)) (node (node (lf 84122774184073) (lf 981901274113589332) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115941660810297348) (lf 8781442902787499622436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1648378493627318318) (lf 1116998270033264704)) (node (node (lf 15235113123) (lf 1103509463061299236) (lf 15235113123) (lf 15235113123)) (lf 14966989007) (lf 2105537) (lf 109961363914776))) (node (node (node (lf 900803498022609028) (lf 1008900881645305900) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449600047) (lf 8559955859918876213260) (lf 7449600047) (lf 7449600047)) (lf 1810525) (lf 3440955)) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 855766397136388118) (lf 102816351084699) (lf 102816351084699)) (lf 1099008067021611234) (lf 3252619)) (node (node (lf 12550627475) (lf 123159932829786) (lf 12550627475) (lf 12550627475)) (node (lf 48933703852041) (lf 936839987864404006) (lf 48933703852041) (lf 48933703852041)) (lf 811059) (lf 1008926172627337306)) (node (node (lf 1368103) (lf 1103509465611436106) (lf 1368103) (lf 1368103)) (lf 123709085573321) (lf 3260681) (lf 123155503644696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331929608) (lf 792708304429383688) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 48933972369429) (lf 3211543)) (node (node (lf 11610988677) (lf 954875276826345524) (lf 11610988677) (lf 11610988677)) (node (lf 106114751783085) (lf 828744804740546580) (lf 106114751783085) (lf 106114751783085)) (lf 1576312102422429726) (lf 3457357)) (node (node (lf 14295441557) (lf 9150539933640156676168) (lf 14295441557) (lf 14295441557)) (node (lf 1564847) (lf 792723697592205344) (lf 1564847) (lf 1564847)) (lf 66527500754985) (lf 83572212711448)) (node (node (lf 6375596059) (lf 16643981418) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 8781695110963702595632) (lf 1679437) (lf 1679437)) (lf 13872496543863466164312) (lf 16644137080))) (node (node (node (lf 4630585349) (lf 15435874344) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 792708305771692040) (lf 26941055131685) (lf 26941055131685)) (lf 1826967) (lf 3195173)) (node (node (lf 1302673) (lf 1035951066443415604) (lf 1302673) (lf 1302673)) (node (lf 11363716796102272647188) (lf 828753600833699860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 53332287299617) (lf 3473755)) (node (node (lf 13745439023113) (lf 8265123241897275113548) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 111056580591648) (lf 1663171) (lf 1663171)) (lf 109412288167125515646877738) (lf 425995)) (node (node (lf 1335331) (lf 1103472078725873686) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132620) (lf 1044949469739221060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007277) (lf 1026904284635496472))) (node (node (node (lf 319495) (lf 112161729380396) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 666609712812425228) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 104576584825608357357961242) (lf 3211569)) (node (node (lf 5435957257) (lf 954865382698156090) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 936831191234117654) (lf 16711688377) (lf 16711688377)) (lf 15369789603) (lf 3457383)) (node (node (lf 84122707067016) (lf 8486511196778003169364) (lf 84122707067016) (lf 84122707067016)) (node (lf 1892553) (lf 7453250308979743342630) (lf 1892553) (lf 1892553)) (lf 16040911023) (lf 13422911560)) (node (node (lf 29140078370853) (lf 1103492970789290026) (lf 29140078370853) (lf 29140078370853)) (lf 16040714443) (lf 3187075) (lf 8265096191712208519192))) (node (node (node (lf 1138699) (lf 9150611975841031946284) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 909804095509102604) (lf 16040468655) (lf 16040468655)) (lf 6510321749) (lf 3244351)) (node (node (lf 12013707411) (lf 119859653066816) (lf 12013707411) (lf 12013707411)) (node (lf 102816283967642) (lf 1044917583902081046) (lf 102816283967642) (lf 102816283967642)) (lf 1892455) (lf 3473785)) (node (node (lf 8043618172539877081226) (lf 126458467762266) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14027399305) (lf 8560081977201117233194) (lf 14027399305) (lf 14027399305)) (lf 2007251) (lf 14630469643)) (node (node (lf 10847144907794660253702) (lf 5460866824533992112136) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1008921229322191048) (lf 3195149) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 981901273039798312) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 6125057697579801018376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 102762974726248130400632852) (lf 3326231)) (node (node (lf 253969) (lf 1117004865827602484) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 6493947549655459119124) (lf 97318457409680) (lf 97318457409680)) (lf 15101321375) (lf 3293521)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 101166478606368) (lf 175926223028272) (lf 175926223028272)) (lf 66527500509225) (lf 9329000488)) (node (node (lf 10671579287) (lf 1103472077786349576) (lf 10671579287) (lf 10671579287)) (node (lf 51132727140421) (lf 127555697705028) (lf 51132727140421) (lf 51132727140421)) (lf 140754200461544) (lf 1008889885857480728))) (node (node (node (lf 2483200005) (lf 1008900880973856812) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 101164197281800) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 53332287332377) (lf 3260711)) (node (node (lf 1695883) (lf 125351439925300) (lf 1695883) (lf 1695883)) (node (lf 12416606359) (lf 101165002588180) (lf 12416606359) (lf 12416606359)) (lf 141302345490641) (lf 3211615)) (node (node (lf 48929945346057) (lf 9150593979034708475980) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235375299) (lf 6494001601647080685604) (lf 15235375299) (lf 15235375299)) (lf 7315742765) (lf 981886979388424203)) (node (node (lf 11208532131) (lf 134701180551200) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 8781587038866296668234) (lf 5436465227) (lf 5436465227)) (lf 17248805055) (lf 837753100688637976))) (node (node (node (lf 79791760533807327459983364) (lf 954857686116761644) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 6493920523659648335884) (lf 3288719399) (lf 3288719399)) (lf 122610245066955) (lf 3326257)) (node (node (lf 9731940489) (lf 119859250413626) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 6494019608349008805910) (lf 1531963) (lf 1531963)) (lf 1876069) (lf 3457387)) (node (node (lf 101165338624136) (lf 125358553464916) (lf 101165338624136) (lf 101165338624136)) (node (lf 1646665) (lf 855785095410728998) (lf 1646665) (lf 1646665)) (lf 1007735) (lf 1008918476045942860)) (node (node (lf 88255274378863047984037892) (lf 134701986119728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1712209) (lf 3260675) (lf 116558433779736))) (node (node (node (lf 614411) (lf 954865381221548084) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 7453250294686092181516) (lf 12819226791) (lf 12819226791)) (lf 14832853205) (lf 3408193)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (node (lf 1432179320012783646) (lf 828753601236353050) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15638257891) (lf 3219847)) (node (node (lf 10335977612) (lf 1026943867457142880) (lf 10335977612) (lf 10335977612)) (node (lf 1663051) (lf 8560199070791429079082) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 1117015860944044039)) (node (node (lf 15503581351) (lf 6051198663690790535176) (lf 15503581351) (lf 15503581351)) (lf 1008921229322158224) (lf 3162383) (lf 1008900880973791272))))) (node (node (node (node (node (lf 286725) (lf 136347495333928) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 675614713043927048) (lf 26940786663433) (lf 26940786663433)) (lf 14698586323) (lf 3326223)) (node (node (lf 1155085) (lf 981890277923356724) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 101164465553420) (lf 35737416622121) (lf 35737416622121)) (lf 1843421) (lf 3227973)) (node (node (lf 46732801155093) (lf 8043699260418551283784) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575599) (lf 7453250302382673575962) (lf 12953575599) (lf 12953575599)) (lf 131407143526567) (lf 3473789)) (node (node (lf 1302559) (lf 1117015860944126048) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385855918090) (lf 1044936280431722544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 958517) (lf 126453166194790))) (node (node (node (lf 1597587) (lf 14630469672) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 8781388844198808289288) (lf 102816082649251) (lf 102816082649251)) (lf 1098999269653364884) (lf 3244315)) (node (node (lf 647179) (lf 116555346772020) (lf 647179) (lf 647179)) (node (lf 1532083) (lf 909808493555613716) (lf 1532083) (lf 1532083)) (lf 14967070879) (lf 3490133)) (node (node (lf 1252017190627065862) (lf 13422641224) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115624272048) (lf 1044931877552914464) (lf 106115624272048) (lf 106115624272048)) (lf 128108541542600) (lf 11543085067)) (node (node (lf 14966841503) (lf 1103496267042521096) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082829) (lf 1071984267011932264) (lf 114912724082829) (lf 114912724082829)) (lf 1007675) (lf 8043555118842196099096))) (node (node (node (lf 11074084997) (lf 837764095804915756) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 1044909887320522760) (lf 130303739125901) (lf 130303739125901)) (lf 53332287234073) (lf 3195179)) (node (node (lf 1187857) (lf 16643981364) (lf 1187857) (lf 1187857)) (node (lf 12819259543) (lf 7674755343157132083220) (lf 12819259543) (lf 12819259543)) (lf 140752589652176) (lf 3490145)) (node (node (lf 10330573015638421454868) (lf 136353133035596) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042086981) (lf 828759099465662500) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 12482723851)) (node (node (lf 12013854883) (lf 134702523777060) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 1071978764487606360) (lf 7449862223) (lf 7449862223)) (lf 15973728446) (lf 7822320290746845429784))) (node (node (node (lf 110511187370117) (lf 9150566939844758159404) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468971) (lf 7674512144379207122956) (lf 7449468971) (lf 7449468971)) (lf 999920078253867162) (lf 3522869)) (node (node (lf 14027202705) (lf 12483117114) (lf 14027202705) (lf 14027202705)) (node (lf 11585104749883086422042) (lf 8560081966206000955414) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 107598678076773038304034852) (lf 3342703)) (node (node (lf 85232590957989897410068490) (lf 136353669906516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166948361) (lf 999900283486847014) (lf 48933166948361) (lf 48933166948361)) (lf 1007699) (lf 1026937269984591883)) (node (node (lf 125355399856260) (lf 1103509464806129726) (lf 125355399856260) (lf 125355399856260)) (lf 12396644407632502259728) (lf 3178761) (lf 8412724187497681911832)))) (node (node (node (node (lf 286739) (lf 12885426216) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 6272586614173472079880) (lf 57727649128485) (lf 57727649128485)) (lf 1728707) (lf 3277077)) (node (node (lf 11611021453) (lf 1008916274136809524) (lf 11611021453) (lf 11611021453)) (node (lf 11215841098488869093392) (lf 909804096448970764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1826911) (lf 3195211)) (node (node (lf 117108257235091) (lf 8265096218100487585864) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564859) (lf 792718202718519322) (lf 1564859) (lf 1564859)) (lf 66527500755045) (lf 918817891967762443)) (node (node (lf 6375612447) (lf 136354743648356) (lf 6375612447) (lf 6375612447)) (node (lf 927853687049044106) (lf 936845485422542896) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147495) (lf 1138794))) (node (node (node (lf 872488965) (lf 1117015860944044072) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 8560036922513145774088) (lf 837764100167843978) (lf 837764100167843978)) (lf 1827027) (lf 3277089)) (node (node (lf 647215) (lf 119853881704500) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 6125057704176870785044) (lf 12550824083) (lf 12550824083)) (lf 53332690018385) (lf 3342681)) (node (node (lf 1237139) (lf 954875278302806092) (lf 1237139) (lf 1237139)) (node (lf 140750441873584) (lf 104459510726688) (lf 140750441873584) (lf 140750441873584)) (lf 109412288176133265261609034) (lf 119852807651339)) (node (node (lf 10625756950164884619280) (lf 1103478675124649996) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1062970472298815690) (lf 1071961172301512766) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2105589) (lf 9150359763266782461976))) (node (node (node (lf 738671712145571973) (lf 109962706092076) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 792728653582860428) (lf 8781695088973470040072) (lf 792728653582860428) (lf 792728653582860428)) (lf 1794139) (lf 3391789)) (node (node (lf 5435957261) (lf 918836585679126586) (lf 5435957261) (lf 5435957261)) (node (lf 104465954029718) (lf 7453178242589612261398) (lf 104465954029718) (lf 104465954029718)) (lf 7181492323) (lf 3424613)) (node (node (lf 101715094462613) (lf 119860995244116) (lf 101715094462613) (lf 101715094462613)) (node (lf 1646787) (lf 1044936279626416164) (lf 1646787) (lf 1646787)) (lf 1648378493627121710) (lf 918844280247222279)) (node (node (lf 8338730055520019054755) (lf 1103478676869480486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040730831) (lf 17249018081) (lf 9150485864056349065240))) (node (node (node (lf 109960827576452) (lf 123156845821996) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 8781316788803793485836) (lf 11879702699) (lf 11879702699)) (lf 6510321755) (lf 3506491)) (node (node (lf 1812111379) (lf 8412670166292385923136) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454634) (lf 855766398478565398) (lf 104466155454634) (lf 104466155454634)) (lf 1099005867797004452) (lf 3408249)) (node (node (lf 14698111123) (lf 9150593986731289870426) (lf 14698111123) (lf 14698111123)) (node (lf 57729796874249) (lf 1044926379995103270) (lf 57729796874249) (lf 57729796874249)) (lf 679987) (lf 1026940568519524363)) (node (node (lf 56628003282983) (lf 1103509466014089296) (lf 56628003282983) (lf 56628003282983)) (lf 123709085556937) (lf 3293449) (lf 9150593950447406153752)))) (node (node (node (node (lf 1138821) (lf 1008918473160097832) (lf 1138821) (lf 1138821)) (node (lf 10920940892388331913224) (lf 101164196823048) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 51133264076821) (lf 3227927)) (node (node (lf 13758472325) (lf 1008918473160097844) (lf 13758472325) (lf 13758472325)) (node (lf 106114751766673) (lf 7010438369321756573716) (lf 106114751766673) (lf 106114751766673)) (lf 15101321435) (lf 3178833)) (node (node (lf 117108257235077) (lf 119860189937736) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564831) (lf 792724797103849504) (lf 1564831) (lf 1564831)) (lf 66527500738633) (lf 123151745089543)) (node (node (lf 4228112407) (lf 134705744666728) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 909831590682116158) (lf 44535388921925) (lf 44535388921925)) (lf 1693419988264583272) (lf 774702701744554008))) (node (node (node (lf 1409392645) (lf 868392) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 792708307113869320) (lf 26941055131661) (lf 26941055131661)) (lf 14899888278) (lf 3162407)) (node (node (lf 1433745) (lf 123152416636980) (lf 1433745) (lf 1433745)) (node (lf 1387172460461588500) (lf 828755799856988180) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 12986944728738600517664) (lf 3490139)) (node (node (lf 48929945346069) (lf 119860458373196) (lf 48929945346069) (lf 48929945346069)) (node (lf 1728707) (lf 114355115524128) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 136348770959412)) (node (node (lf 2617548835) (lf 1103509462121775126) (lf 2617548835) (lf 2617548835)) (node (lf 1062970472097464460) (lf 1071971067906097220) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2007261) (lf 10200973336))) (node (node (node (lf 1122313) (lf 9150503889449974857772) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 6051198665889813790732) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 104576584825608357357895706) (lf 3244337)) (node (node (lf 3288604689) (lf 116560715481146) (lf 3288604689) (lf 3288604689)) (node (lf 16711622809) (lf 82469277925398) (lf 16711622809) (lf 16711622809)) (lf 15504007363) (lf 3359083)) (node (node (lf 101165338640532) (lf 123159530176596) (lf 101165338640532) (lf 101165338640532)) (node (lf 1892547) (lf 828759099599880230) (lf 1892547) (lf 1892547)) (lf 131407076245678) (lf 954875276826345483)) (node (node (lf 55528357437477) (lf 1103509463463952426) (lf 55528357437477) (lf 55528357437477)) (lf 1827023) (lf 3195139) (lf 8412670144302153367576))) (node (node (node (lf 106507) (lf 11543593004) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8560027917512914272268) (lf 11745452199) (lf 11745452199)) (lf 6510321741) (lf 3277119)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 765696601867157530) (lf 1564735) (lf 1564735)) (lf 61029942616103) (lf 3506553)) (node (node (lf 10403094669) (lf 14630600794) (lf 10403094669) (lf 10403094669)) (node (lf 15638012041) (lf 1044936280029069354) (lf 15638012041) (lf 15638012041)) (lf 2007219) (lf 14630871130)) (node (node (lf 10847144907794593103878) (lf 828739306377019400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8265082710607389065360) (lf 3244301) (lf 10201415704)))) (node (node (node (node (lf 1204363) (lf 1008922871206674472) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 6493992579054663139336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 102762974708232082422267924) (lf 3408153)) (node (node (lf 385041) (lf 981901273039798324) (lf 385041) (lf 385041)) (node (lf 105564995960976) (lf 792714901499150356) (lf 105564995960976) (lf 105564995960976)) (lf 14967070927) (lf 3342673)) (node (node (lf 10256524826167014998022) (lf 9150593976835685220424) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028256) (lf 936842186350477344) (lf 175926223028256) (lf 175926223028256)) (lf 128108608659657) (lf 327687)) (node (node (lf 12819095707) (lf 1103473177297993736) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 936859785516154954) (lf 44535388872717) (lf 44535388872717)) (lf 140754200461496) (lf 1026904284635398168))) (node (node (node (lf 4630683653) (lf 1026915279751774252) (lf 4630683653) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 1044936277747367944) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 66526426865737) (lf 3309863)) (node (node (lf 1433759) (lf 15301640244) (lf 1433759) (lf 1433759)) (node (lf 12819308711) (lf 1044936278552674324) (lf 12819308711) (lf 12819308711)) (lf 1153045214564942032) (lf 3277151)) (node (node (lf 18143619751945) (lf 125358016593996) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412128323) (lf 828753601907441700) (lf 46734412128323) (lf 46734412128323)) (lf 7315693645) (lf 981886982677020730)) (node (node (lf 11476967587) (lf 96765278027808) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 1071967769371279434) (lf 6376005711) (lf 6376005711)) (lf 16040845503) (lf 102264782405656))) (node (node (node (lf 79791760605864921497911300) (lf 116559775957036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 828743704692031500) (lf 4228259887) (lf 4228259887)) (lf 122610245066907) (lf 3375413)) (node (node (lf 11879456909) (lf 123157785346106) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 7453250300183650320406) (lf 34638576050203) (lf 34638576050203)) (lf 57731139018789) (lf 3162479)) (node (node (lf 1269787) (lf 9150611997831264501844) (lf 1269787) (lf 1269787)) (node (lf 48933703852101) (lf 101166210383910) (lf 48933703852101) (lf 48933703852101)) (lf 974947) (lf 1035940073810214988)) (node (node (lf 125905692565667) (lf 1103496269726875696) (lf 125905692565667) (lf 125905692565667)) (lf 53331750395977) (lf 3318163) (lf 9150539907251877609496))) (node (node (node (lf 1155211) (lf 981886979388424244) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8560054939110678544396) (lf 16040452263) (lf 16040452263)) (lf 14832853197) (lf 3440961)) (node (node (lf 14161240211) (lf 12885770304) (lf 14161240211) (lf 14161240211)) (node (lf 12953575611) (lf 7453232287984164061210) (lf 12953575611) (lf 12953575611)) (lf 16040927463) (lf 3375485)) (node (node (lf 14765211796) (lf 125359358771296) (lf 14765211796) (lf 14765211796)) (node (lf 58829979623499) (lf 1071950177185234986) (lf 58829979623499) (lf 58829979623499)) (lf 134155586912434) (lf 1117015860944044043)) (node (node (lf 126455515504802) (lf 6124985639985762959368) (lf 126455515504802) (lf 126455515504802)) (lf 1008921229187940496) (lf 3211535) (lf 1026915279751708712))))) (node (node (node (node (node (lf 155655) (lf 1008908577555300392) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 828744803935240200) (lf 57727649128487) (lf 57727649128487)) (lf 14295916739) (lf 3178773)) (node (node (lf 9887652990688889487364) (lf 12885426228) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 909828289194442764) (lf 35737416605737) (lf 35737416605737)) (lf 14832804045) (lf 3260741)) (node (node (lf 46732801122309) (lf 8265060189303468556360) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575583) (lf 7674611231267590848538) (lf 12953575583) (lf 12953575583)) (lf 15504007335) (lf 3506557)) (node (node (lf 2214846491) (lf 136354475212896) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 855780690787549232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040053) (lf 15435874315))) (node (node (node (lf 1597603) (lf 1026943867054456872) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 6494001586253917896712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 134154714497172) (lf 3178785)) (node (node (lf 385031) (lf 14227767348) (lf 385031) (lf 385031)) (node (lf 1466531) (lf 936830091722489876) (lf 1466531) (lf 1466531)) (lf 1827023) (lf 3539285)) (node (node (lf 10268893331) (lf 136352864600136) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119024) (lf 111063023042592) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136355080093896) (lf 1116987274916986924)) (node (node (lf 53330676293663) (lf 1103509461182251016) (lf 53330676293663) (lf 53330676293663)) (node (lf 121509793849485) (lf 936853181466968126) (lf 121509793849485) (lf 121509793849485)) (lf 1007725) (lf 8264916047727113371672))) (node (node (node (lf 10000375941) (lf 102266124582956) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 936823495189987336) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769369) (lf 3244331)) (node (node (lf 1140957193) (lf 105565599039546) (lf 1140957193) (lf 1140957193)) (node (lf 104465954128038) (lf 8781587009179482718228) (lf 104465954128038) (lf 104465954128038)) (lf 1859683) (lf 3514795)) (node (node (lf 10330573015638421454856) (lf 8265123246295321624660) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 97926090784102505085681668) (lf 792723700276658212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906480301) (lf 1116994971498381370)) (node (node (lf 15235080355) (lf 134701180813348) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 1071984262045827160) (lf 14027448523) (lf 14027448523)) (lf 2105593) (lf 8265042148516679974936))) (node (node (node (lf 110511187435657) (lf 8412724198492798189612) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243495) (lf 666609716570521612) (lf 4228243495) (lf 4228243495)) (lf 990912328639266970) (lf 3359035)) (node (node (lf 936845489248239752) (lf 1116994970223198266) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015911276715) (lf 8781442895090918227990) (lf 105015911276715) (lf 105015911276715)) (lf 128108474425509) (lf 3482023)) (node (node (lf 12550660251) (lf 8412724223781565628506) (lf 12550660251) (lf 12550660251)) (node (lf 57729259970569) (lf 1044936279760633894) (lf 57729259970569) (lf 57729259970569)) (lf 1007667) (lf 116557561544788)) (node (node (lf 1026915284114751620) (lf 16442392644) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12396644407632368042000) (lf 3211529) (lf 8486511163792654336024)))) (node (node (node (node (lf 548883) (lf 1116998268757737512) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 738665108095631368) (lf 57727112224777) (lf 57727112224777)) (lf 1728659) (lf 3326229)) (node (node (lf 13758505101) (lf 13422362676) (lf 13758505101) (lf 13758505101)) (node (lf 11215908654132681342992) (lf 675621310113693716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12913153249393756454942) (lf 3244363)) (node (node (lf 14295408787) (lf 8412670170690432434248) (lf 14295408787) (lf 14295408787)) (node (lf 12819325103) (lf 1044936278955327514) (lf 12819325103) (lf 12819325103)) (lf 57731273498665) (lf 981868287690473483)) (node (node (lf 2080595991) (lf 15435907174) (lf 2080595991) (lf 2080595991)) (node (lf 981897982156300426) (lf 1044931877553242160) (lf 981897982156300426) (lf 981897982156300426)) (lf 2039929) (lf 136348770959466))) (node (node (node (lf 1409359877) (lf 15301640232) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 828755799051681800) (lf 837765199679471754) (lf 837765199679471754)) (lf 14967005335) (lf 3293473)) (node (node (lf 81605370723245044590002182) (lf 14630469684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 6493992585651732906004) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 53332690018337) (lf 3359067)) (node (node (lf 1253401) (lf 116561923440716) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 111055641018400) (lf 1597507) (lf 1597507)) (lf 109412288176133265261609002) (lf 125351036878859)) (node (node (lf 10625756967207516225552) (lf 1103509461450686476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 990906280989769868) (lf 8781695118660283990078) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105581) (lf 954846689523826712))) (node (node (node (lf 73735) (lf 7822338316140471222316) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 5534689831825006821388) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232909840411) (lf 3457325)) (node (node (lf 2214731785) (lf 112162668904506) (lf 2214731785) (lf 2214731785)) (node (lf 104465551376534) (lf 101165136347158) (lf 104465551376534) (lf 104465551376534)) (lf 15504023779) (lf 3457381)) (node (node (lf 101715094462601) (lf 9150566961834990714964) (lf 101715094462601) (lf 101715094462601)) (node (lf 1695945) (lf 8781695104366632828964) (lf 1695945) (lf 1695945)) (lf 1648378493358686254) (lf 954873077803057159)) (node (node (lf 1351717) (lf 134702523793446) (lf 1351717) (lf 1351717)) (lf 1695947) (lf 17249018049) (lf 112160387203096))) (node (node (node (lf 109961364447364) (lf 9150593961442522431532) (lf 109961364447364) (lf 109961364447364)) (node (lf 11879702695) (lf 6272586616372495335436) (lf 11879702695) (lf 11879702695)) (lf 6241869909) (lf 3522875)) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (node (lf 104466155454618) (lf 8560145016600784257046) (lf 104466155454618) (lf 104466155454618)) (lf 1099008066820260004) (lf 3424633)) (node (node (lf 14698373275) (lf 1026940568922259546) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745161) (lf 828759099868315690) (lf 57730333745161) (lf 57730333745161)) (lf 111830139851395718072385586) (lf 1035947770391609434)) (node (node (lf 10846892702916925472774) (lf 134705744511064) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 114912724066449) (lf 3326217) (lf 1026904285038542872)))) (node (node (node (node (lf 1204357) (lf 13690830888) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 74772696530952) (lf 1400875) (lf 1400875)) (lf 48933972254741) (lf 3277079)) (node (node (lf 13758734477) (lf 112157300195380) (lf 13758734477) (lf 13758734477)) (node (lf 864788446912544912) (lf 675621313871790100) (lf 864788446912544912) (lf 864788446912544912)) (lf 1843423) (lf 3211601)) (node (node (lf 14295408773) (lf 8412724213885960978504) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 101166210138144) (lf 1581121) (lf 1581121)) (lf 66527500738601) (lf 125351036780555)) (node (node (lf 6375596055) (lf 1103458883646619656) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 111063023042628) (lf 44535388921869) (lf 44535388921869)) (lf 1693419988264583256) (lf 83566373699608))) (node (node (node (lf 2483134469) (lf 16643981352) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 8560081958509419560968) (lf 24741897609229) (lf 24741897609229)) (lf 53332287332425) (lf 3211559)) (node (node (lf 1695889) (lf 15033172020) (lf 1695889) (lf 1695889)) (node (lf 12819308723) (lf 828759098391920660) (lf 12819308723) (lf 12819308723)) (lf 12986944727638820388896) (lf 3539291)) (node (node (lf 18143619768329) (lf 1008918473831350348) (lf 18143619768329) (lf 18143619768329)) (node (lf 1859779) (lf 127550328864800) (lf 1859779) (lf 1859779)) (lf 7315742821) (lf 918836583665713163)) (node (node (lf 2885984291) (lf 1103475377529241626) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472298815628) (lf 127550328864836) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1941725) (lf 7822257240352062128152))) (node (node (node (lf 40134926082057) (lf 8412670155297269645356) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 6124985642184786214924) (lf 1433647) (lf 1433647)) (lf 104576584816600607743361050) (lf 3260721)) (node (node (lf 5436088337) (lf 9150539925943575281722) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184537) (lf 1044917583901622294) (lf 136902151184537) (lf 136902151184537)) (lf 15504007331) (lf 3391851)) (node (node (lf 828746454143238280) (lf 9150593983432754987092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1892559) (lf 792724799788285990) (lf 1892559) (lf 1892559)) (lf 958563) (lf 981896874993221643)) (node (node (lf 55528894308389) (lf 101166881873968) (lf 55528894308389) (lf 55528894308389)) (lf 1958095) (lf 3227907) (lf 8486457120597125791768))) (node (node (node (lf 221195) (lf 1116987273641803820) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 828753600296828940) (lf 12819226795) (lf 12819226795)) (lf 6241820749) (lf 3309887)) (node (node (lf 10403111059) (lf 9150593972437638709312) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893935505438) (lf 7453223280784909303834) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 13208400238713586335782) (lf 3539321)) (node (node (lf 14832328853) (lf 1117012562409242714) (lf 14832328853) (lf 14832328853)) (node (lf 128107132035209) (lf 1071957877793341482) (lf 128107132035209) (lf 128107132035209)) (lf 1859795) (lf 1026943867054456843)) (node (node (lf 11745419427) (lf 5534689829625983565832) (lf 11745419427) (lf 11745419427)) (lf 941365585509941392) (lf 3260685) (lf 1116976278525526040)))) (node (node (node (node (lf 1335435) (lf 14227767336) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 828752500516749320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 102762974726246480931749908) (lf 3490073)) (node (node (lf 647185) (lf 1008922871206674484) (lf 647185) (lf 647185)) (node (lf 105564995944592) (lf 101165002129428) (lf 105564995944592) (lf 105564995944592)) (lf 1827035) (lf 3391829)) (node (node (lf 10256524826167014998022) (lf 125357748158536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926222913568) (lf 93464394285088) (lf 175926222913568) (lf 175926222913568)) (lf 136904835915977) (lf 327691)) (node (node (lf 14966579355) (lf 1103478674856214536) (lf 14966579355) (lf 14966579355)) (node (lf 100344827939109294114947084) (lf 1044946176573243466) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136905574121656) (lf 10200875032))) (node (node (node (lf 4630814725) (lf 94565113954348) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 1071957875511640072) (lf 97318390292645) (lf 97318390292645)) (lf 48933972287513) (lf 3326247)) (node (node (lf 1695903) (lf 1117018059967332404) (lf 1695903) (lf 1695903)) (node (lf 12819308695) (lf 7674701299961603538964) (lf 12819308695) (lf 12819308695)) (lf 123709958095056) (lf 3318163)) (node (node (lf 48930482233365) (lf 126457528238156) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 747687704002871332) (lf 46734412161093) (lf 46734412161093)) (lf 7315693613) (lf 1026922976333217803)) (node (node (lf 12013838499) (lf 134705744511008) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 1044949469739286608) (lf 7449747535) (lf 7449747535)) (lf 17181819102) (lf 9150422813661565763608))) (node (node (node (lf 79791760605869319544422404) (lf 8265123224305089069100) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485359) (lf 7010429357724455305228) (lf 7449485359) (lf 7449485359)) (lf 122610245001371) (lf 3391797)) (node (node (lf 14026940557) (lf 9150593969139103825978) (lf 14026940557) (lf 14026940557)) (node (lf 32439015923739) (lf 792716002353086486) (lf 32439015923739) (lf 32439015923739)) (lf 107598678076773038304280644) (lf 3244399)) (node (node (lf 50031738740763) (lf 126458065109076) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729796874309) (lf 909828290939273254) (lf 57729796874309) (lf 57729796874309)) (lf 974931) (lf 13690830859)) (node (node (lf 125905692565637) (lf 1103509463866605616) (lf 125905692565637) (lf 125905692565637)) (lf 101553310987325458780586000) (lf 3350935) (lf 8265123213309972791320))) (node (node (node (lf 1269899) (lf 1008908577555300404) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 792710504794947596) (lf 16040583343) (lf 16040583343)) (lf 1810651) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 1116998268758081600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575611) (lf 6494019610548032061466) (lf 12953575611) (lf 12953575611)) (lf 131407277777063) (lf 3391869)) (node (node (lf 14765211788) (lf 9150612004428334268512) (lf 14765211788) (lf 14765211788)) (node (lf 58829979639883) (lf 101166881472560) (lf 58829979639883) (lf 58829979639883)) (lf 991349) (lf 125353654567012)) (node (node (lf 26940786663461) (lf 6493920521460625080328) (lf 26940786663461) (lf 26940786663461)) (lf 1728595) (lf 3244303) (lf 11543085096))))))
set_option maxRecDepth 524288 in
private def p22863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ba113c081044d08a6040822884570204115422d810208b22cdc5870b3513ae2c484ea89e3162427844ed8b1213b2277c58909dd10ae2c5842a884f162c21344238b16108a214c58b0851167e2c3859e97cf01145f34c6b81c631aa677c5c90b7133b603b8cee999f12cc1b58cce9947198c327c6e70c9d0a2e12e80d506320a2a5e7c5d1179d31b60c88053194530f663686778d7e19da31cc26703220b7461e82fb0c721bac33946918cf21a42604c0451811315e0218cec8c431be43104bd980ea032c11c8037010d17ee06a807b17b212cc62b85fa823b03ac098811c99ff0384034826f19f133f61298cfb81ba0a7267cc2d1053933de03f819f19b133d60dd81e48c03049c07f40af815e180437086bd091d2f5e0408bd699e701140364cf18c0202ba5ecc3bb17b133be0768160989303946244cd981ca3362676c14b00d1320e0208c8299d709cc14e460d8dc21832674c3190355339e13f8c8699cb0f5c0614ce387260fda670c2611879337e0a181ac8d1b1bec3464cdd810209b4061438f81060e3a66dc04f015e17ec37c85e500ba001461f4cd98796030a66bc0c319ab01f40bf439181060e42669c26f018533461b083de999f018463c81b0999b02dc060829a9997020c1e380e50185332625584908c8f17a432345ff8bfe02ba663c69507c117fe2ff85e900b9181630280ae823f013c09b811e998b02cc05e829a870f14ac1c34cc3896232aa660c5e90d31314609b8c50997f17ec0574c3f987e07c265ec04f040200c402c4cbb8bd219522e9c04f00b6174c2f24cb9826e033c102825b0c7932de027803306ce016a65ac3190521313625883e48c7b013c63686bf0c7a07bc0068005189931b602785ed0c3231b2659c04f026e048a33ac6e10ce932c605980bd0539316630a86248bab004c0578c590ba9192635f864898b7020462d46858dd61a12657c049048632b60de81e08bfb17f40574be5815e2f941ef4cab815e0f945f2cbe50bf532a619082ce994f013c063808700b632962f485f4994703bc08e421b85ba086a650c0f10305327e143831e8c83012c02481828bc317843204c9d8202054a334c7010cd1314602780cf0312314264dc6150c55326634e86790bf1325e137829c992b1bbc33e45df8bbe1a72649c595192316ac37687010dfd31460d58c510c55323e33186438dce190a2cbc57f0802110423785968bc7178c35246b18e021ac2377c6f10ddd180e30180ae8d3f1c0434f4c8d8b0a0a8c1584c8b85460aba304c6090df6179a644c04518c1321e1e680c2990b01240bf4c8381b601a2640c37300e131fe1b98c7d808230c263dc6eb0c7131e631585e98dd617a263bc051023d31d609b81aa8bb301442ec4bd981b202ba333c70b0ccd194e2c282af18461652322c6450ca60a322f9c6fb0be51ba661d828c8adf15bc2d58bd90dd131ce37d864498df014c63745df815e177c3024c718bfe02ba637c1b903e131b602c8003023931ae0228bec8ca71bec3294c69808601a2633c083078e030a32cc659015d185637586148cb3185437585fe8bb302bc2ff85d90c2a04922eec5dd0cb1184637c861098cb075c4204c5580a23152631c059187302bc61c85e498c30dd40364c498792030a31acc490c69317e0c7811c8ba7174c308811e98bb1be431a46238df6188a62dc1bd045d316637d85fc98af174c31381ac98ab03bc629c0af0bfe31462ec8615023d313e0a880688c2f185c370863a989b047402c8c4b8c22312637c85e4988f18a4622c6fb0c1107a604081e897e7020c5f94c438bba18f236bc7010dad310606e829a987f18f405785dd0c0507a613b822a83c7078c00c81e882e701fc0b94c3d837207ba0b9c0f702e530ee057865118731be42fd4c3784f630d60dd81fc9867006c01381e09863036c03646fd8dfa16aa617c07f02e530b61ac83d5086930ae168812b054e0b22614c58b090e108a60ecc1d0ccd07160e281c70af9147e2c3851f0b35165e20d86a50b2e178e2f186f4984f04ac1654c25811e0eda611c6ed0cbf1c0432f459d8b0e173c169859c98432fd40144c1f83520c72212c58b0806122408984248bc3178433e4c1d8e1619725fbc2b10cc316ac5fb8660983715fc2cb46a18de21a8230fc5e30c3d1abe38586ae98330bbc17882ab0451305e3788660982b008c01284d89827122c6074c11839609e41144c0f811e05fa1fec27504510fce1f980b707f9303617782f3181702040de8277045130260708068980f0ccc5f14c0581060f3c199839098070a3431a86f90ca119c637c86709803172c2dc4bff8dc2185a5fec35909f615f25fdc0bb005113962c084e517f316ac3668bf78de21c0a5fac1bf038215f25f9c3d107212fc61ec80c297df15dc21a46b98df21ae25f6c37700d92fae2c3859c97d30f2c1fd4be781c201b25f2c6f90d292f8e04183cf071512ee25d84b90b712f7e1e48bde97c30f241b9835897bf0dcc1fd431b8b560c6c37f87010cf52f7624585b897b711c42d1837d0a7211442d586af17b31c2c37e4bd784f208aa298c5a30a720df42984bd58afe16542708bd38dda1b2e38086ca97a308ec2d5864f0dce1c125e7c547090616e25e6c5a308e20df422b43f188da114a1f5c3eb07e2030a5e5c57f0a36110c2cc4407880e10240144bc98a7620d22c9c57f0b25) (q (ReplayFast.packedGroup 6 0x198a709c6611915384626584e088a30df42284e0f88763836200841a9c07020c03f847b1c05382e23a85da9c130df42994e0788360ac4702c6650d4d353603e801d002a01fc6a6817a9c0710142334e01802a37fe00f81e09bfb172c2e14dfb853a093227cc4f90af937e638186cf09bd37de12880b901620a726fac4cf0af937ce00a801f03c937c66bf852e9bdf020c03f840b093e11a26f6c5a50db90b862d282e08f071e0c29b878c9bd7125c2604de985462fda6f3c08300fe102c2334de580fa01fc242817e8bc7178c20d4de3817202c414d4d9d9b3a10626f0c275038607f2385c70b196d377e1378c3485c314ec10c86fd0cce0b820e4c1c9039615f26eec0e507f1376e1c6839108fa36026ecc07b07821b1a6ebc267033231c26eac13b0245374e06e8241013137461e483f6844f09b411f81bd044d373e1a680289b9b132c2714dcb872e0e545304dc994ce04ec5274dc787ae16fa322c52b0c89371602581189b8714ac1c14dc18d8a1c12688c03d1a211536295854c9b7f020413b80c29b7b105c225460986ca105c304805a9b7703ac0778a508c1318240844db981f630ba629c05118a536de12c81b7046608726dac0c1016e07f400c806c9b430f3c6d0465983121964091424984920a7e06e809885330a7c05a82989b670bf46d8c2a505d936be2458097030536b64628dab9006145c45e4da9899213826d3c5cf0b71120624084229b4b10142114da381be0fe26d0c33306b11b6636686d89b3f0acc2b584e29b3b1a943824d9b8a6e35ba6ccc69f0d96137c2b484189b2f10142144d958806109a6c9c7030db614ca6c8c57709d5363e240842a8cd719ac60b8c8c9b1b04ac1644d8b825610d26c2cd850561362608b84289b0f134c26880289b0b158460d4d8382de360620584649adb11bc6b64c95992a0c726bfc6db0e0535f62d5855b183535ee37e82a30cce0b926bccc910b2535de34986b29aeb0a8c1724d73837a08a26b7c07b00f235ba6b8cc91183535be26585329adb100422b4d6b80f60f0c3634cd7802e0782609c48b1826335a6b4c04b03c9359e01980d104220d9c02e4d65890a060a6b1c273079a155224ec49d1ac3102c23144c38a8e0ed225fc4c30b6212fa6afc19518ed191611986449abb039414d45038a0615f26adc4890b71356624b84bc9aaf0aec6aac3371aa70cd42be4d518c6a07c26a7c3c906b1353608c848902fd352e20184229a0709246814d498082091c04c848b02f934260da8d091979351e072829c9a8b0ef43634d438342030a6a0c27119f534fe13985c09a7b172424b85c29a77016c652cca50111313e0708043189d34e630a8122852f09cc14b4d3784e60a6a69ac26518e134ce2e585c09a63121c2dc4d2f854a0bca696c32104e20a72695c271034a3362694c1a517e1349e2018c2899cf06846734d25835a02242f986289a470b142be4bf184fe2fc2690c60b0be9347e30b81f29a3b0a8c1704c1d991630741704d1b873a0222546c13f15192fb60718bec9a3312cc0d6424b849616e268bc61518bd34561b580609a2712bc0d68c9b993631da601c25b09ea300c0f84cc78d8e331a688c4170211316663b8c5902c5343e118809885bf0b7c2b74d0d8c6a3382685c5e900b934262f28d0798ba07ba682c41711dd340e1d580989a0309fc67241e78046079a668c6af08a1333e3088c5e997f03d42be46478c8e0172322c259036e191410e4cb980b232d66258c5e994f171c5f54c4d8b92125c2df4c3f80b21c2e2f287098c2231da383c63b17fe0492380cc7b19c11bfe09b8c5e8df7185409246f9809e333a378c053187d18e60298638843701e410d46eb81a63342373c3bd18991b9612e8cb4870f01ec1c34493878a124a371c075194d04760c4811c823f062408f46e1831232e202ec04f00b90166027805880bf013c02f405b809e016a030c04f00c114ce2d085328a5f1684297452d8b4214b222cc5a308b111562d1845488a3168c22844e38b02138a0b0c07702c107be02981ee811701d4045421d80f208720b1c07702c5059603b8164810f01d4043438380f60e0a0fac05303e907c602981f083e7014c0f9412580a20492090c0510241048e0288122870301ec1c0438580f60e12044c07501110ace2c282b28563161415842b58b0a0ad220ec583083910862c18420883f160c20f441b8b06106a157c585055d087e03c821e8b2b15fc2ca42e18b4a0b8222bc5a308ad114e2d1845287e3168c1f842e58b4a0b92171c5a505c516662bf85988833160c20c44df8b02137a270c58109c11b3637886cc8dbb1c0437f464d8e0219322ebc6eb0bad182e375860a8d8f1be465f468b8df21b72340c6f90d1519fe340867e8cdf1a0433746658d021992362c6c70d891ad636386b48d4b1b1c35246db8dce1b6a369c6e70da51a4e37386928d9f1b9c36746d58e161b5233cc6790dc91b0633c86c08d5b19e4356469d8cf21a72344c6790d111afe35f86e28d7b1b8435e46ab8dc21aaa316c6e10c591a0e37d86828c671bec31945ab8e1216aa382c7070b551bfe37f85aa8e071c142d545db8e0616aa009c5db0025175e2eb801299c3014c6704c5f81de014462f4ced830e33b2645c585191530460408c1087fb02041fe4bdf81c62f7a1c5c0830715026603e8098871b020c1c6422f8102) (ReplayFast.packedGroup 6 0x3b9678d85db0ac23b9279ac2a506120bb2799c28706353cc62c382a50af93ba677482289c37386c3684c2589163092797cbf91c613cb6082841a9dd3134c7744f258cca3c92795c46f08e625a220cc43706861062794c53b0e093c9e200841e9e4b158415748ab88de11cc455493388de11dc23989329c4f041460d4d9d8b0a389a459c439116512de0d484b68cff19fc64f441f8b06367215ac2b5056215b42b0841f09ba1652719c5151c653c7e2c68f1e9b9b105c6e64e839d0616aa791c1d9056920e629d853910713c8615282fd05dd381e21c8c1b9c0e306a78fc50d0b293c7618685c29e3716146b84f1986663c5e1e7838c9e2b14dc36e4f1397f2138236dc5a1099614dc36d4efb816a02dc77d4f1187220f1c1db4d89804a0e42243c4871b113c3e2bf8581117d3c362e385c29e1739f42784f0984da08ba783c0e300d93c16012801b02313c0e1f780c29e03161c2e685b89dff10340144597820a165a77ec33b072137a618685c49b2716942c28de88ab30f4c13c8efa8aaf364c2ab85590a663afe35984569b271bf46c986af1d7d3bee117802707213be6289881e9daf10e421e891a9837306c376865f0d3e3b5a77bc56d083539d673a85989bfb0bfc6fe4ef58dda166273fc6dd0bb61bb460b8e7f0b293bce1e98ef19c8a0e4216bc2d706513bbe207857c9ddb15dc09680fe9dd703646634da78b0e369a774c1bd09dd3b9e0ef84ee9dcb305c1584ee38afe160c454465980a219626c9c5a11b253b8621b843912413b7e136829c9dbb1bb42c944218842381415a4ed58b023b5276dc1c304ea08ba76cc53712b53b562d085371da93b5e20d856d056135ee2d28d7a9dab132c6c94c9199221662440c5a50b422202769c43708722242768c8bd0a6e230a64ac4471929344e0c68d129a9303746a446f981a61be2767c3d31bb53b362058d8a9baf03641484cdf80a6375a601c0cf19bd2fc61038c02811701f45f84037806e022a707c46f1c1d05960c981649c6714dc71946a78b161a9a68dc0cd1a3537460728dd09d9700d4043421b84c6086a373c0d70dcd1b9606a86e49d930f0c1c344938332124a371c02d0dc53a3e01a8e8e9cef122c73b4dcd8a6e37326c1c47f1b05340e06f8d02823b014408e4c6181c2318275dc5cb1d7539360cf8e4c9d8f171c2cd4ec58b9a2faa761c5c70b813b0623684750ead365e6cb838e9d7f15a422b4d7580ee01e46ba4d6f8f1635bc3994d7f87b209e40614d6f8b0a35bc2d085350e4a1c0c03a80790c9e08f40e9871e9adf168429a85450f0235fc6b74ebd854a0b1a75dc3030b813ae6011801703c93ade6aa8d4e9d6b04dc73d4eb39896016a687c3d3051f09e42aa41a78d32097c63883e507c2069c1c98d0f051d39060dc8e409d63127c6c04eaf8b92170a756cb9f174a14ac5ba493d927a262c29e8940927b14e429b893c9d57038414e4ea985e608fc6064ea788660b2a726c0fd1c992fc606d8bf09d4b185c0914c3180820ddc6184ea3836a099c0f74ea189ae00a2728c4fd1ca10ff60e183fc88c303f42308c2e9d3f00fc1af84dd06913a762e583289d3709bc0fe45d580ee03bc0c785d49d3314f426f4e978916060a6e0c46f0802106225bcdc1096d3a560f084ee9937062464d4e93832e31da748c0eb1abd3a3e06480889d1b00d40844e8b8c161892744c03501923482743c5770851177e243842a811708e40454323864616e21f1c5df07c53a160da81ee9d07199415a4c238b2a308c1584b8f83721bc25b6cb6d15e61b845c74c6f84c231ba684c2011a11120620184809d0304e40c481b09cbf05bc72f4e0d88de383273fc561056128de265853709c128b651b8a2c9cfb14a429384cf09dd39ee133863c952f04dc54b4e7984ce196273bc547012e0eda62ac18f18a939d63768e738cbe0aba738c1d71915385e70b85989a43022469081089cdf0d2434185e69cdb15142dc4cbb83fe080451a4acf8cc60aba54fccbb0519281e0988a0695272a7c09b813d15252a7e54f8133159d1c1e38381f4946f07fc51b4e6b88fe05bc0be4e6988fe16e2733c20504022d12732c54509e1398e62581229cc3096c3784e5f854a0bba72ec47f0305396e0da826903e1396608c8e578912108a685cd0b0d31395602080db00d5394e342868e97f72fec1ac4e5187ae0d62727c5011869393622e8c2e9c97127c6174165889e0592724c19904d60bea723c051032e180a722c40d067615f2721c45f180d390613081f49c7f0654092449d88fa0e2424e4c95835232542cc4e3d861a34f271dc3eb097938e62428dea9c6f11e46f54e3587a60cec1c64deb8b9237aa36dc7030db614b2359c6db0d65367e0fe801f01851a9e201857c8d47010c03744e38a4a166a20ec3430d4610742b4856d09c6198c15846a38d461a9c36786651b3d38ce1a18e318996137a703c55f0ac2381a717c3031bf938b62db817f02fa011c04c4e21899e3882715c547012e0942709c5851c2538a65a88b5f0a562da2713c5db182e0aba712c07d00fe05ea6a8cd5100b9388e5ba8a8b046a2e12710c51d09d515be26485810add387e6e084b49c3b0fb42624e1b8d4a106270cc07d003a005403f811903010ece24583b29c2f1bb432f8c8c9937326c0d84e158562199437b8c1a9be701f40408251049a15146f946638d9e))) (q (ReplayFast.packedGroup 6 0x11cc2c089370dba369426e8ef482c30fc43d6843908e6160429f830d0ef605843ef8d831e863c9c0ae82170fb2230a0b0c53f087211cc6c1858111e21f0444385db0d42058408387c28f8314fc44281070f82041470a47df83b224da3d6c3f108e6360c2c087d112ee1f7c421887710ca14dc2ed86a102c2041c3d647df8fa2360c4bb83f108e6160429f87df0bb61a844628161020e1fe23efc7d11b0625e23ecc53f087211cc2c085a112261bf435a86d51f0a15242e2848d1c3e3e1c0d481070fc50fc66c183f11c211dee6fe82ff0b9617043bd816b1b660a940838f631252304421782290afa00642da81191882060a1f8c30d10ba1f7c4a5885b0b02041c7a18f2702ba085c37e86d507e215247c288a50fb20764223893687e3160438286b50b8a12344a683f10abe35c47cac4470fb52f4e5e985989f2712342a485c49c231f444b248298a1a145c414485b8a7e14dc42d4bd397a638427c8c3450686242a668ccd10d913cf61528f3d1d79025604a8e969f1f020c0614f8d8a16166a7c5c473114d079e02581e6863f22843ea81a9063d3bde21d81050bb62fdc3508ef69f1311cc0828e829317262c29d853710e13e16265852e9ecf0b545f54f2f8b423cba3e8c5870fa13d8623987de9eb711cc23689488f2f07543cb4f59886e0d0c6e048618b4616844304acf959e38427a9c5a30b4225ba7a2c2791d853ca62d185a112e93c0e2e38ec31c1f0f642e14d338032008c08c43e987d23c0a60cc50b1d8d2f6e02381189287148476349138b423ca2222c445122524e62a4848d1dc924a613c8d328cff06a433f85aa909f0f441c7483f8d5e114a081c1030b121f422cfc2d50b3d1fde2a184ea8fbf11b44a647d18b8e0a941868f631e4e3c747618c111dd11bde37b89548efb11d42398892865b16bc196477b85fe306237bc4771271040e081816f054a3cec2058f588837102c2be433d87a20e320e8c475125d040e08188af1d2a040c7a68ee3116e3d3449488a682c3041470741039d2a1bdc4bc8977128616147a685d70e0a1ad43ef8401020605840e8843b1e8605745e681070fa107467a685d712ee16144a187050d6a3d147c24161930a10ec3fb810782563d8a081c7df08023d342eb858512ee250c38286a51b4a106c0808103020e213c49484010b0a250c7a685d712ee176c60b87050d6a0b6c49d877d0ef621bc7c2833d17b605740c9883f02c20a8415781d10c49213e3ef8585125226123efcf4d12c91bde74a884f1e9a175c3ef892d08723d4c2c28f4d0bae0c3479382170dee19944ba85a10dfa176c6b886d50dde15742b085990a5e0abc2858549039e17044a3c5af09e124ce0de8f66925b3d344a647df9e9a251c7b1812b0fbe21462208e26909f3a5442788510b0a24a2495c4cf09d924a62d18f4d0bae16247a1815d10ea1c1435a8f87091a3d6c7b048519306214420085a30b0a3d342eb87050d6a24e47a28bcc912f12342e1484f912e3d3442785a30bae3d0c793815d042e24ac4b048979e9a24ba2ebc933125107460e885d69123110c488484f909e150429c885a909f24b429d884e907f224460684ef0b6e05f241cc839112e20fa7c3c40107e13e1649d888b12da2f344c24f8382560b3a4b4c5a30b4225a2774c42f0af924ae1be8556925324ac23a846d125124ae4958471128d37d62c48df49207240c23a890c926f1bdc33282af0ace15846b84851926e14e429d8850926f24dc2a0886a9d2b3a546c1c49f1b053a562a18e9509163df4788807d1dd23c9a48ec91d0f993e0621c843d08821f1a7bfc9610a7621724a5c5a30b42252a7bec48b0a86006c04a8f10923b10ec21f891c9ef710c416742ab85560bb2769c46f12d522462bc84d31e752236239846f12d9222e4b6840112ad1fb63f68891117210dc45447ed8fda3b4c221888a8fdb223421e889e8f9b1fb43e684370fb93de615682ec844b073411280c29eef11b44a74f6980fe007c79d4ee99dd208947b44e95804e006c2688e949eeb15fc36e4f73871e3dc61e883d31dc922b62d185a111593106176832b04da31027b7c8030a36223a7b6c513118132462bf8c90912f150444b42f185de0bc404082ac9ed701fc04082f09ed30ab4014816b1e750ab615582ad005135f60c180db02a53066178808118312fde2c28bf692ef168c2d0897691e3168c2d088f08def1bdc6be4f119e220ed27b3c26d045130662e582ff18320bc47b2c2790b813d8e152830d1e7a0b3a7b0c2a51bd20c341768c110af93d7e0848c4703593d6e2bd8de9061a0bb413c8f5a9ebb1bf43578bcc9eb715ec2e182ed0b5e3ba27acc5890556134c2be4f578202385243ac8750a7214ec4294f55932614ec43c4943928614e429d8854928721dc2a089429ea721d429c89349ea3074c1574f4f8a7621b27a6c4891a953d2e2a18e209e93150c5ee4f4797ea078222bc15d08ad0c7e2c2831e9e8b05747a1c2a5061a0bba793c2a5061a0bb26d2c5a31e4d0c7e36e867b063d13960ec84e4928311ec6d248759282150443a4ee58b8e16fa4c5c98b0a7e21d2739c5b708453856772855b0ace38525eacbd50dda15ac7394f418ac22b3a6d4c53d0e09198e3318da89e7f07640eb88009e7b0ff41764f3b85e60bbc79cc27704513b962bf8ee49e6f15fc6b84d798afe35e278dc2a50d4d) (q (ReplayFast.packedGroup 6 0x162c6ad43398672116c1c84edd83b20a226cccd991db92d660eb828896831514619497b92f600a2516c4a90b85216e205885a94472d045168a2296832d04102820116912d065a0820b16b106be25881ae9ed316dc0bf4d69837635a27afc0eb03123d7a7b2c5b704a1394e19883831ca60d2204cc04101313346237840109960d1474c837d19a13d8e2a184f088cb03c407a84649ebb16d40be4f4184ce07ca737c03306620e647378f3d818e0172707ce0f0aa93cee13c822e969b3cec5a68b8503fe2d9a79dcf3b041a080c5aa4f3b968a081c59e4f2b803601b2791c50d1e4620da4c4c831100a076440048bf83a6075445f450d931220bc28688329313144c28b89889e47263428789909e1f14644c64ecb80623b2a780c21100c1306e1028c1a9deb07140fe4ee3805a021a769c1c309fe07f2765c20b00b13a862f586ab08953a7e016805a9d0f02cc05f83f69cf333746d94e678bba1b9268dc07900ee29ba61dc25f1876346a718c6890bf1346602281e503c2325e2a284ea97ab035c68c4a9f81c2325a08cc04302310a2654f855d05112a7e5ea859488cf034454f805c867b0eec1f0433b8aee1194233833b0679387e2bd84348c47123c0b186230d750c9616883249b470e946d14e158b9a166a708c49f0ded375e41a8539102d3746110810280270cc401f80128bff013c2ff4dcd872a3a7a6d2c08104ea030a6c0c0ed030e058a69dc365073234ea601c4af031a300a304c02f0c1135ee20b8346912f0bd444b4d7181a201726acc4731c0d0bde13382f697f32fe474c45e38af20b2a2c9c5e30b2534862a28e8709dd347628487de85af173c16b4d1b84be375a382c0970e0914b629b852c99af14dc7c24cd58a8e3b9a663c5371c61032e2a184ee811706940454037819600da65fc3711ba12db60648eca921b171c5b6447988f2243264cc5851e1d31562e68f66834f19540d34c4180a639e21d8c0351a410ebe1d885b7075d30b61b0803300b5306e31d85eb00b200140f84c0f80ee3152606c2950526030a5b6c5bf04fe170a554c04300d52a5e2a985c0860f0e242314305860e0c140614a938256055a50fc9930a72251250ac25504a60a4c1174a0980fe3352503c07d01060ed2501c12d1859280609682ca92f71f447774601855a00a4085816b081e180204cc0db013125de2378da492db15e416449078c46179a481c90308e611dc4834409880a10246174969830605fc0788dc485e300a40b582f092930a94613492989a2354a48ec10b0c01244e0f081bb184d08ee10c823a921b12546c048f1952628545038a0091db085c68e48bb80fe020417948b5858e3e0c16c48b18fa2106a452c0391a35222e0de822c911315e4275415982560562442c19d185d21de0118cd690d71344277486190c22aa454b8a0290cf31dc432c0090d8d1ede21c87b690c304cc504813d15a904ce0988133142d217e13b822e843b14ac10e485b86720e2a42bc5851dc5203e444880f03a6212a41fc27b03f920f61ea835890772cdc5b68a4a903705a423247ef8fa215f23bdc77b143e399c59e42e185460b823f4c1d319151f4615387e88def102c37b477b8fa21dea3f4c2a900510fd61e583f48fbf09f40fe47cd8f9a1f14223890c8f9b110421c87c6888b24743e6844512ad1f6609581528fa3082c0ff8a288f5b28f45c2820516cd1b3620786cc8767025c1d942cd82560b323d3c57b058d1e962c28d7a8ef72d547338a308ec7121478040f381e632fa359c6b316aa082451847058916130a37bc47f08c5074637b847303a11b36154857c8d8b03c40bf46b3840e08445144499893212fa2cbc5970ef5041e152810687e3100423783f08b2f1204081452d899614b228ac5150a2e204a297c517101912de17f8d3c893b17246ac44559c7a040a1fec4971e390fc641f86fc8623173428f42ef8622059c177437f861e3d94176431f8a5a1acc22a42b58b4211c47ae42899e821382141c57d09aa3a82112c439114d072e239881a82073d340814161861a3cf20a3c16f1e41041e7b4816f05de0bcc79d81cb07fa303423f8c0f06161274112410382c2040c0a38867056a2544458897b0a7616842bf8d8312ce11bc200830d1e863c9c083815d042e1f941f8855d0b2d051e3bd82b502c2040c0a3847308720a0c41e8c1b020a041c3d44283856a040c0b08147087211cc6c182831176306c08281070fdd0a0e7a9843908e615fc29d86fd0daa0c347b18f27042e35c42ae852f0a9210cc2e24147828e360c7ad414790ae256429d85a111da1d943b1857f1226176c36e861f0d8a1bbc33d8d8312923d0c7b18f2702ba046c10b855706fa0dfc08387d5063e06a422384b7183e0a2414184b5028e16640cc836d198d0ad60b081030fa226320b0c7ad0f4a360c0b089690b021b34435883b10be14dc23787050dba176c35286ed182e0ad408281070f4d1b3629f81610f5a1e946c189690b021b3445a8f2b03b224dc22081070fd11b36769853f0b02176c60b86cd116e160429f81d91e46373449b47c199320f7a3d6c16112a91e966c1816112d21f444ab896d1116223418687d1130a21bc26585370b023d0c793815d042e0fc648986fd0d6a1b542298f930a5d05866c1810307e21eb40b08861087211cc4208c1b020a1e944c586a08f4b041c3d246a18872) (ReplayFast.packedGroup 6 0x236607183731d4a3e0427984f517c223645354f819cb633cc52a4be586e6038c036885b808a29540ff8a5b1f02293c070807114a60624097820314d606d40298a6100363944536826910b629946a784f31d4a07d242dca4f031201c40978a6701ae2f941ae84b3077e298c1e78c0f14a2219c1ef83931c86216c21a48678d321a5430a886697cb0eec03d80d706ea01c40368a611b96006c7288a6d1f7e295c029826914ba053c5338a4f09660d740c48be49f7f0dd42808db506b13ef607080c28c6b01e41318c7083e718d40f94fbb840229741608a569da7095c12c825b04be296452b8ed314d9209e1908a5c89330efc53641c7803e06ec52a87fb03860064036837514d6071c27689e10ffa334c1b98a6514ce294c2598499104d1ff652c8a5514b6093411987fc8ff7071c0e18a59039e02dc07180e114b6093411987fb06ea29ac27689e10ffb08343fe47fb838629641198a6714ca294c259802713520d647cc8501097e29ac10687fa9f730ddc03840d381a601727dbc0d907c93ed60ca8fb3949e3ec61608a5c86730f4419c4faf857a29727d6c33114c12e3e03c8b8e9f4f03540c686e89e73117c6024d5194a62fc60c48f9e8a9713d41038c6f0c7e19e42a5852b1f4e298a2a5c4f504b6152a374c4f5040e1ba403c8077001629645288bf105d209dc118822a8dd3096c02986f10dd206cc0dc82311e722962554c4f51aa22aa27d3cc051f5a3e9c52f4fad83320644534845f14a13e9e7d38a51031e064c7d5ca4f1f5310cc5344fa788be29a40cb8fa5949e3e8e15f8a5c9f43294c073818b1a52297a6a8c0010016354266dc07b0776336a7cfc433149d3e765278dc90c793e6e18c8a5e9f030384434c86900e1236600d8bec90d3053c52e47d38b422362222c4450f9b1f347c0844908861f4a42cc869087221627ccc42d03893e5e09d814102862a3a63ac0cf18e9206e23f881a91b3168c2d288d8958b3e5c562839914c93e5e1ce839514c5342e0698d0b06793d7606b813909660da41f28d170d3133d62c48cf49dcf006c1ac4e1d80f23872750c3bf14453a361ca833d0a562cee34b868d07050cf61ca833c955309a41048cda9447034c1b583e51982016a50ec1d71059282601d89ee8f5b0b6416446b3874a3c622a6c2650a990fd635987ac8753037c1d483f48ed7288c5048b3b0ed6288c5048b3b1439289e0718aa8943713744874a09944608341078203144d1dae1038a1a856b14e415a47218ed60d4c390478986063a72390ca090e42144c3c4476b8ea6282428d87208eb71214677473d8b46169439e47598ed61d6c23687588ed711c423a876a94131e4c285859b0b62282270ec26318a535de1818d3c8db7160436d4bdd8a8e2f7259dc2090422083c59d4d2f8916281e2a18a0696b301f40408a5914aa08cc52d49e194aa137453049c9810201fc69749c584a6337412a49bb8b52145e28b8b589367151477349ab893e16fa4ccc36113d11f2607581208d5b15ac15744158b12161c29143b186e214a21d0cea100b500ee1d081010fb21f2401d841713d20dd4262403b8f9216242c3803b137e0dd4294403b807610544cc83a10f9212cc1d8814f13c627841bb84c48763266425983a1025e1f242b984350d5a31f426289af13da26d406480e307ea03ac1c983b08d5b0dd46bb44c58b12161c2944415874204bc3e484c5082a272c4e2814f136603ac08e86130c36311435689bb18fa3a344d549bb86b60ddc22584b3139110561d0812f0f9226ec1ad841513c6053c4da811d0c361ab422584b31aef0dcc4f644158b1210524ddc589008a07940de81e30b6631f45f38250898b16244df89bb082b078c02281e5037a16cc1ba8c6118fa094201dc7c90b6a16b425584c5007610544df8c6b1375105607183a1025e35dc6798c7d00da27144d5802b029e03247af89b2807716d42d684c509560e843e485890b0e00ec20a8d7718fa14a409789e3135e053c0648f5f136935de1d0812f0f920d6c1bb844b13c61aa40a78611023a26d220ac5890b0e26fc1bb8528874310541d049998b12162c4a8881d03ae227a229c5890b0e0d4c2914415828204fc08085b50306320c4cc43a18742161c3fc43a18b160e843ed4413981a0caa1d0c43d0f9610e43f587c9082e3e6424a848d082a104c7cb81010b6a16b470e84c503063d743f187cf07b602140ae853d074235dc2294f978b12162c3ea84391f2e1f927ccc5b50b5a3afc25e4edd8a7e3b727cbc5b51bd53cbe0da825b03e13b862f98e8e9d7f0dc44f4497f81a630b24aec5371e5d254e4ae8ee112fd248621e8920922f245c770890e9243110c4a847d792a6111c3eb47e7887211043f34829887211043f547c99d7e1f24490843d087211043cf85b50b5a3e5c262858910513e5e08085b50b1216b441484c1030610cc63f8152905320444138353105124863e48587106d1f263e485170a323e4c4904f8786a63c8a490c587124d1f2675f85890b0e1f2421e898c8f9316242c387c91f2624823e4cebf020216d42c4843908823e1c2198f930f92060c63e81529f0f3e1c7c9c3531f093e1e2da85890b5a130448b4f858b12161c7914ebf8b12162c75f895b0b0e162c28b89649d7f162c40f4c3b81b230ea298c31f06fa14c42b48ebe863f14e41be8471063d356e1a9852888b7)))) (q (q (ReplayFast.packedGroup 6 0x7b643481c714ae099c0f686fe90d329847e9811f14ca071c52b8053030a30b42f286110d8e01dc0048a5118ee066c527417180f201ec52c8d0f14c5047e0e38a570166047c4f9817114d621a41018a55153e33ca434c869153f047c1b989f290d3047c4f980b319e605c453589e11d0e3d8c4174171823e27cc52981c714ae26a416b8a5b04b603540b842d786ee02fc05980bd0536351c1fd8bcf1d0d05c608f89f306ee02cc0b88291825e01c20b8c11f13e60ddc4348a6918c60a4403b800914a2066c0ce8a4f05ae05c2434c8690346293a434c19f14a2069452f81c714ae31b416bc61714be071c52b811f13e631ac52a81b506ee02cc05e8ea303ea07fc279807114b6351c16b85268523047c4f98377038e295c029818519e22ffc4348291149d21a605988688fcb053c038429194a6071c52b81711b7606746208a5e82e3061463b411f8fca297c0d0819d14a6293c6dd817117fe047a0b8c17114d61f9452f81a514d20a440d08a4f033a36ec52980cf1896318c5288077038e295c02981850bd632f452a8a9f19e1318e1e283c114da35745314a9f838e295c05e826104b62a7a625c35b14c200cc7598e928fcb05c453581c714ae061405e82671896293c0cd81a314a229a45298077019e3f4c3f28a5b19be358c3138c629ac7071c52b8053030a37643638a63078a29b41b88d5d8666394266fc3171a8d1f967e98c4b149e294c06781a314d2071c52b8185040a0c643f28c63836212bc53347e59896293c52980cf0336294403b81a314d2071c52b826700a6061431387e50d8d312e7e981850246071c52b8267030a02f430c86771886312c1028a5b1a8e0c5c17c4c4b838e295c0c280bd1cf63a8c67080d114aa2a7e52c8a5b047e35720b8c171019e294a37fca5f05221bfc625806082e33f4c0b84291834237220b8c17114c601ec1488a67038e295c1048a9f14d20dbc03085e50bd2184466f86ff14bd05c60e38a5704120a440c2817106b629840198ddb14da318c12d8a5b06a6358a631cfd3038e295c029818518c601dc528819b1f39376e1048269155105c619981c714ae082454f80bf017a26a46d084f314c200cc1b3805d0bca31746378a59180a376c20581711a7307241174291838e295c1048fcb013e0a442f28fd300c12a7e0e38a57030a068c0d28a4f153e297a148c611013e071c52b81850522297c3f28a690346293c54fceb514a51f9604f80ad038e295c0c280bf091a0f0453183331f3a066c6ed470b81aa294a37fc1850342067454f8a4e852306840ce8a530dfe293a0e3cfb11a723ecc148870b017e071c3f28a5b14ba29b412f8a530e16061415e8a5f06321b94328867105f13ece38580bf017a071c730c50103f934e6527870b030a02f44f98fd314a6033c5338dd517fe17ac030805906de00c43cdca6b1c9e2952148cd1d016600643cd829100d11e6e52989f3149e04dc53381530f352a7e6dd8c76852304bc5278a530e16061405f89a902aa0af415c8a5f038e355468e8fbf14da1f941358a5b01aa0c641488d390ca91c2e7d98a9f13e63f4c3854a9f953e14047304fbb8272299a730c1f9023629ac3f28a5b041a2954680c04503ca133c68c4a9f816602f461a81fd14aa006401380691f7e29ac1068a5d14b60b4454f470b817a27cc3858c3514aa3eec5278a5d057a3402385c70b0a0229aa680ce6114a530fe1358cf88e1729741608a4f0e16294a3cdc9f3030a06ec52a80311fae1e6c52f81a1033a294c5278dbb019e30fa3cdca5305ea27cc0dd8fd70f3634045348a6b03461c2c527479b895e34f43cd4fd794aa083c6808a6a9fab299c5298139149e066c0bd4fd394ce050c5294e618e1629ac4f980cf14be02f44d48d0114da09ac28081fd1bc229647cc807914d20f1432c4d01817e02f427f85548e1727cc3858a6d1a02083c7e98a549a0327cc06781851a0229540188fa500b134063858fd314d91bfe37f8a5090cb3b2c52a470b93e6033c7308a51033e29a41e28d01030a013c5308cb70e1621942f24c3d819e0c641088c3d05f13f4e05e850918693d7611f829a9cc303bc0c289f30e162982680c9f3013a0994135825f14b2297c52d81a1033a294c5278a51026e340452a8031041e32e2680c30b044d152e39080c31b7e09ec1388a5914ae296c03c81b91a0203442a58e6099ff09a41dc854e99f33ebc52f4c8184ba09ac52d8a6d01ca0f3466947e581c209bc0fe87e500d233fc0aa47e5949e03841378a6b008a27844958a5d190233e4070826f00e229945298a6b0e42299c25981390a120d443f28a6d018612fc1df819f1eba2942640c0e11902038467c4fd187763f3e19883829f9b09f41eb855497c30dcc7958be09a3f347c0914fcb86ce29827e4c27f1ca20f5c01080c29a031c8427a8d0114d93f1e0ca80510e0e31c42ec8c7b001a07d2383c00900161c1a5f4ca6d016a0efc1e283c314ca29a45318353180a12545f4428d84660a327d4c0e514ca0ef47d44fa5989632ca77dc28107b6039c7e18fa499870ef466142c385d239340d283d51b7e03144d48efb14b6038411389f314aa04dc1618d0914ad0b0e6f082c31f8b141c2be4fc381c2296c1ba8f8114d6081c7e0cfaf14ad3e06529806714ce04e43cf4efb85d20f540d28dbf1f02298c22f8efa9f03299c02881390bf5) (q (ReplayFast.packedGroup 6 0x176403b870714a2295c07d8fc4813f04b40928bff0bd612644f9809f14ae140c52d870b0df229946e486fb8e1602fa37cc3711b9229ac65b8a608a07008c059850504de140a04fc49913e604945ff85eb0c32310c1ad80f9120e1bec52d809f0a091266092861b0d3a0d6c00e837314a629945308a6709661be43918a5b0a0a1ff424c46fb86b604b407c86fb041229ac1b88dc9017e299237dc6fb00b9241e10288690df700140f74125825a293c092818914a5185e0968a4f01d237240904125825a293c07481248a0b04b4527805101f203a4012850504e609bc138826d14da295c52f8a59032a01e437d8c710252299430b837114d613d47208c4306e618644f98dc91abd185e1ac84f31c7e185c7204505825a293c07c80e9004a007405989a9018631247de80c514ca27cc5298137031231dc6298bff00ee00042f58a5100b603ec07e835b06da2ff453545038ce629b428481fc88231b9452f42ad8bfe05960198a6081f303e40b28c3f14d9059607c8257004605941178a5904c633e20b2c01d04ae03e40128017004626a4156840f03fa14142be40f9813a095c0748025002e00740598a5704d2099c12d826114da297c52d8a5918da3ef452989f319360b6c15682e914a23aa452a85bd0aaa29a428180f90822293c1c8813714c632f448381648a0726a42814c9b94ae095c1308a59190f008c1174c6d94ae09a4631c3d714d931867d18dc898970664620c2bf14bd30f61ad84ad077a303e34e8fb697e3065c0cc8a4f16773e8c52f4919895a0ef45114679809e12b41de81290d8e1a5437586f90726301c22680ae838b26a47cc8a6914ce12b453681c314b2009c00c867906b20d6c5308865180a102c0e24865877e0f6c5318ac50df214ac1988b3a8cf329b452c80b7079e0d3c531852b0cf201b44f94679895a0dac62689188c7f13d4134820903e218fc33c8cfe8ce70efc1e18a651996298a073ca53031203140588a5b04fa02cc02a813701ce297415e8a5f19020c6461e82f914d619cc27f85e9186a219231ac1950bd20144094863514b2179400486c704ce295c2848de097cb065409b8bcf1f4a04a40b8c17100b52f3e0ca805102520004001803118ee295430a8ddf0a1229b45acc3bf04d631c254fc05314b201e42f286c7120b297c46cc18b14a521a61028d708e471b041ad84b302520f9c53483bd031a1bfe1ef83930caf1bfc60343e794c212cc1f383750e4627cc536803302863a821f3c33306b612cc09483db06f23edc1f383bf072629b471a8c070cae295402289a911611c8e1ad84b302520f6c140837513e6039c5308143185a17ac2f7862d0d3a1be40418fa11a523e6c0d846f982520f6c5318ac507760f7a32bc3db0502073c32b837514c21be4040808316b209341d78ac50e451be61ed82811f421be232bca6b041a1c8432b8a5f1df634a232bc4b302520c6437286570c5a3a047cf46f987b60a044f980e70416050c6948f9b0df11ff61eb80b304e63ef400a872118c229aa3a6c07b077a04a41eb8a53016604e46208a5f04fe17ec52d80e11f7a3f243908a6a8bf704e4029818d04b617ea37fc44d091d12861398c8688d307fc1038a5518d629aa19ac0cf0286016a10ec2650439080e1398554830b061400d820314d62fb4114c01b18c2296c7698a5301aa0ccc531807b14c229941d78ac50776299c259835d07be1d3434a8bf10d8d080e0c2833314c2080c1d78ac514ca0d7c4854203830a038c795418587aa294c41e843314ce293c0c28a570a1214045368a6b0e420b0c101822914c9080e1df8202858702cc12b825f058508a653587210166038c6798da519a624ac4f087fc84070624028812909660da443383e4830b10cc527842d107a294c4d4818514ca080c094833514d613ec27e8a6d04d2303c1148a5110b601fc3f743358406061453283d514a602cc39081c70452095c12d82c39f7a296a114c83d09e610cc527818903da297c0948b8f181e29641618a50840706145328a530866293c0c4883d09e602b41df8a6d1ca229ac0e38d1e83db3a947a041c78406081c52a8be714b5061652983d50866293c0c4883d09e602cc071811f14da394453587210186048c13c861914b2310c720411f94a6293c0c48be511b102ce059811f14ca299c1ae8a6082e30dac53340bf985a2982059ca67023e299405f83bd14d2069452f81a3149e294c0cf8dbb025212cc09c80b3193502fe08f8a65030a294c05f8a5f034206740d28a4f1b7629a47dd8c770c361a7437340bf823e299409480bf02e2294c0e38a5700a606141338cf10c5a07b452781a314d212c40598fd5036102ce05980bd062e0c6414e8a5a83db071c52b811f14ca04a41338fc682e3047c5328129038e295c03b80a314a2066c0ce8a4f1f8e297a094c0d714a502fe279811f14ca071c52b81ed13e6294c05f837514d6298453384f5096629b40b8811f14ca071c52b8053030a04a41148cf10d8e1af434a83df0726301c22684a1091e29a2114c333038e295c1338a5f033a06947674129823e29940e38a5700a6061405e8a63158a0cc41ef86990d2a1a143638dcd04c2096c52a8a5914b606f411f8228817f294c08f8a65038e295c05f80b306b2368400d833514c60ebc035807b1b9604bc0948a4f1882297c0ce81a514a211a4534844f1209) (ReplayFast.packedGroup 6 0x6cc0da8a55008a00a41d7c33314c2298c19ec35f0679029605b8a6d0ffa296c08f8a6b0a12295c103828d01c629945298229149e299c25980a485870114656428d816e29b41eb811f14d61c8405980c314a602dc536827f14be09e452c87fd14b6047c535827d14ae081c37287010ca902de08f8a6b0e42001405b84f309ea295c6f08a590586299409483bf051a295402281bb186a00a405a832f06660e1c5308a6306b63a32146c11f14d602dc27a8a5709e60a3405a87fb03f90a3608f8a6b016e13cc1618a65077e04a427a8a571bc22964132872114a602cc1c3835b14c2299c25983e510ca1a6c1e785dd19a6296c106828c870f01b46da8ee68587038c5f0429194b629540e3c26d1eb9061614d8231043902de08f8a6b030a0f241e78a6514c602dc52d81c706a22f9c53083af1b9624ac4f0835f1211071e0c283c914ca294c1ea8a69096212fc4c040b7830a0f3c531807b14a60f54534818d0792299425881290772097c05b871d1b960f8a05bc281016e030408f8a6b040e083452b8a5503860d446794185823e29ac3908005030a071c52d8207041a295c52a8045037600a419b8d18838f061408f8a6b0e420b0c52980b301c233747de8cd314b209c452b80790372297c02981c703160dcc53281f5025231ec5ac4185823e29ac39080b30522295c0c28a5b01c2334a0c2c29114ae294c1c38a691f5e297c0c58319030a29941df83e6830b038c1b98071025e06121f3ca650e3e1c7461d4387823e29ac39082c314a633e41e286e50a9e1a2c3284291823e29ac39082c314a60a44534818d07ce297c2fd8a5b0e160e1c37245fb852229a4529818d078a047c5358721058602cc0708cdd14b231bc5c7863b02521af4532837319920fea1f3c3c5023e29ac3908a5301663e9c52d82711f790a466a8811f14d61c841618a530522296c38583870dca08a452f8a4f0dd20efc5328a6706e61be21c3c053023e29ac39080050caa194463d8d6b03e2396c53181b314aa0ccc02280288523047c5358721058602cc0708cdd1f7a29641388a5f18de18ec33a86370d1a0014059863905f6294416d8c2f089a117c53183c31f5a0e1a114ca530dca2cea052c0a514a6062412d8053023e29ac385872106d2330c53486f91f0208a41df83bb14da298c69483e714be399c34d422984b6014c65540a594a6062412d80530e16047c53580a514ce0da409c88671f6d047e08f8a650c8a293c1488a6d06ea13f47288da1004e08a45318d1d14d2295c3a68a6685230a4452d8ed314a61914527818906ea29743f28a570bf601ec5318da109e61c1a2fdc3750c8a293c2fd8a690df2299a2fdc11f14ca04a41df8645149e01441488a5b1da6294c0c486050d8229743f28a5709620f8c1c985fb0cae298a2fdc29114b6047c5328645149e294c2fd8a668fcb26a47df82b91aa90a4653080e114a6047c532837500da0a4400d8a6709660d740c28fbf097e1f9208fc50b01ce29b4322837701c60a44036801b1f7e047a3f2c81110b6295a322c9a914ba0dd40a787e500de02dc21882bb00362ff20e1ca5b0e160f5c1e78a6d14c607f40dd81c314aa29641068644920f1bec53483bd0252377c52a8031120e0f5c0e28a6b06da083c02e85ef0d3a0f942568a66838b07147304907920e02cc6cf46fb81660f5437d826f120e367a37dc9a914b610cc7cc8a4f1b921bec2f2861103fa09ec091819514bd2fb6059890719a52f961b28a66920f294c072879994ca1c8e52e82c1057a293c5f28a5e8c2f096c2f48c7b120d140e38583e4802f2984019836b040a342c53185ef0d3a1794308836b040a36845308c3d14d210cc5278dd50156063c00b8a508823293c0ca8f9c823f047c52b41f389fa1552073c61714ce13cc20880e313e6140c52d8a5d01ce295c102825b14a61c2c0a1850503e6018230bc41101c627cc2818a5b14d629740738a57040a294c2348a6702860dc429382d50f3111a62828a6681cf0b040738a4e8823299c535850314b611a430b89f314a61c2c0a1850500c217b42ee8411079a02cc00a80c2882309fc208461797da0ddc00d8e5088d30f34059861714ae081423489f28c2f09f427f8d9e8a0b0d94530450394d60f344d480e504e60dc41fb84a114ba03946a383230a8e0a6a250c3f709060fea04dc9f30e16296c1378a57041209cc53684f504da2964637863b0d7a19d41388a5f013607b600280b3086629a472484930c720b6c22683e08137293c6e4870b14b609bc52b827114be08241398a6d09ea026c0f64499816604a453287210e16312452d43e1985e2942092c0e509410056002801f002a00843908a6b09fa0dc45fd40f98572297204fc3c914c9005e01981291a160f8453183931c8500160968a4f01f203a400283b907aa0f3c1e48a6914c629940cb807b02521762002c017013e001453281251e0e27ca092c12514b61c2c012809f06b213cc09680f914ce372430b8bff0bd6306c52b850114d60dbc7804125800a2994012809f06b20074059850501ca31242508be8800b009404f835909e604b452780f9025204945348a670df227cc24c86171b920dac52d861917fe140c62185eb14ae016c00281f48df3061409c8a52893304b430b8bff1b9217ac37d41258252009404f835909e6103c0968a4f01f203a44d48197077a))) (q (ReplayFast.packedGroup 6 0x297204fc3c9002a02944f9809b0042295c10280b31b7e152c52c8a6b06e236842798c6f14c2317401985e517ca21a200ac09b0042295c12d80a513e6081438580b30772027c2088dc914be36fc52c80b714ca005407c8a6d0786298453180331b4201641b885e514d6317427a8c6e816f02dc534809b0042295c12d870b014a27cc102809f0822297c1df83bb14da298c0418d2881f302cc00a8a6d0786298c5f48c66802b02dc534809b0042295c12d870b014a27cc102809f0822297c00a8d28816f026c0108a5704b61c2c05289f3040a027c2088a5f01660ef41e283c114ca29b4531827f18cd027e05289f30136008452b8205016610cc53483bd078a0f045328a6d14c6039c633827914b2338462e85e501f1008604f80b714ca008413a8a5904fa29b405289f302ca14045308da1023e298a0b2c09f013602dc53280a513e629ac108836d1025027e010827d14da026c05b8a6504ea296403c827b14be095c0c2835b077e1c2c05289f3013e02940b289f2830b02944f9809b0042095c13a8a59016e299403c821114d602944f9850103e21bec53440b78042026c05289f3016e0614108837114d5061613d8a5f014a27cc385835b14c200cc02e85ed0bba1b9452941298bd203e205bc09b016e29ac05289f3042229841b3881281f3359c53040b7935214046a7833701f2354a04fcfb50bfd008604f8a6501660f2406180210e4229ac28083711a9d027e04d82810166027c53587210186070c05289f314d60db404d821106a2204a04fc501038a140405983d71b3d026e05289f314b6026c53580b714ca027c52b826f0a02241a04fc0b714ca296c0598185013e0efc1dd8a6d14c609cc7c7409f838e06d452c826100f202944f980b714ca04a452d809f009e08a463841c794ba296c6968904830b06d452c81b904c202944f98a5d016e29940948a5b009e03041dc83d5079e0f5c5348a6314da06146258197149d061603c86030c9206120dac0a513e606d41008290836b02dc532812914b6027c0598a5d043633740e383b907aa0f3c1eb8a5514d2298c53681b500f6396c1348c4306461bc210dca5d016e29940948a5b013e026c53580a513e6013c0598a5900f209846378c7b18860a3410d80c307720f543018a690647312c7238a4e8437296404187190436298a146ca5900f204a405289f3009e09cc1388a6d14be24145ac421b89fa29b4295871a838f071c52d40b794b602cc04d8a6b07920a3452b80b719ba29640dc80e714da027c14e829904e208c452f8e410c6e18ec63986bd043a086c5318a5114da301479c844d092629a2146c26f0a02367a05bc09b14d60f241b880e714da02cc66e8a59094232fc1c9809f016e0e8c5318a61078614ac19883830d1e08a663d8e4083db1c8c52940b793520c8c52e409f89e6026c53580b7013e36840f68a65197e0f2414c84a1098507b605b8edf013629ac05b8ceb14da13cc04f8da114c602944f98a5914c2047e29583db078600cc1b08ac51ca6136c292409f86b6027c52b809b14d602dc6758a6d04d202cc1b88a6514c2047c66e81ed14b229a403c81f083db02cc66e8a59014a27cc0198a650252299c04f8a57077e07b404180c3086609c46e48a9f00b507b653288650966294a08fc3d5079e29a4531807b03e102de04f8a5709e6026c53580a513e602dc69b829b14da030412b827104da29645308033023e14941ac8da1065e298c0f68a65197e12842a183b483db0f0c05289f302520d84746411f813629ac05289f306b60dc45328a6702520efc54f833514a502de04f8a57013602944f9804f01660a4c08f8a65025202dc530803303da296403c8261037207c453483d5018601fc0418a5114c610cc1dd83310baa293a0f8ca6114ce0d6c05289f317e219e20f6c0b3069e337205bc293013613cc04f8a57023e29940598da1016e0f546318a6914c60eec03d8129062e02944f9804f04d2209c52f81990c0606ce33b82f8816f02dc061411f89e629ac05983c918920dc405bc02106b1027e27980b304de027c6cf409b814a27cc390809b09e602dc52b8bed013f09bc05289f3120e027a05bc09b0e4202cc27a80b714d9026e39080a513e602cc08f809b0412295c52e8cd3057a0f542e2409b823e29b439080a513e602cc0f88a57036633740618a59013609c46378a5f0c76317433a86bd0bca07b20f8c1f10e4202cc1ab8cd283e31c8405289f3016607c452b826f1892241c53241f1823e29b439080a5016606cc66e80c314b2026c1388c6f14be18ec62e86750d7a179405289f303db3f2c05289f300c207b46e441b384d21c8405289f30166030424c8c4907aa0f3c5328a6914c60db466d863f032606640dc8a5114be29641748227036a295208fc721016602de1398ce4814b02dc536828d014a07c452a811f14ae1fec3ef411f823e29ac05b8a6d0ffa296c0f88a55041a06cc34c8c7b04b63a120f8c0a5023e29ac05b8a6d0ffa296c14680e314ca02d43858a53008a30d452b805304b6081c0d9869b0bba1b941148a5f149e06247e18da100de298c09783bb10cd06ce052811f14d602dc53687fd14b60a340718a650e160f5c52983af06b20d6c7c086e71f55029608f8a6b016e29b43fe8a5b051a038c532870b0e420014279850914ae096c10380a50caa196c63d869d03e2) (q (ReplayFast.packedGroup 6 0xece0ae8478875f0c4c2e043a3879a0fea1c2c1d303aa22f21c1c5810b06243a1a8c5c71ecd0d0616482cb04f63bd219bcb1715b204dc51442dd96a20b745ad432f8afe324a194c2ff1d390c9e17a85c482af04ac61981570fa2244a191c1d705b50bee24f8ecc85ef00e41a38e3101110b6e2c287030b561b3c33286ad09c10b0e2c28f88855b11cc2c28ef685233e444888341125d0a360c481ac84eb04fc68842398aa216fa11bc435025a373a002c3c3000908a61688328844f08fc161421f878212bc247421b86ca300c63c833483e304fc5ea8c471a2107b60768608838f05fc023817c838b176c2b184de81eb03d477f41c389d6134478841b9887235e20dac1b50372284c1008b148373082c0ff8a10836b2c4c5078205162101be022806e8333161418d4185868a3a620b8cc9d056105162cc81450c3e1bd20abc04b008a055a0b2cd3d062a125c2e484851c75057e71c896a82531f9c3eb4015802a2a0c53a823314f9047e2d7832681f324d429e897081cf067c61740bf854a36e2059cca3055d02b62a284ee814b03bc62c409f8a8e040a04dc88d1eee255a030c5a30b060fc2010c5470765005e2bc82c6802b00545b982371691005611c82351685002606b8d44800b0cc46e140038012001452b8cf9002a0394532800514ae008400b8a4f014a27cc5298137000602b405480c504d62f3c53680590bca18d4384400594ba005c52780a513e6294c09b8015018a018452a80310006099c52f826114b2008400280b3197229441748e5d185d0186001826714be096c52d832104c2027c52c4021800602944f9802114ae096c13382610402296c52f8a5914aa2974190809e8043294c0018015016202944f980b31f5e297c12e8c810f32296a004ca5b0006097452f825b1f81000e00180ab002e293c00a80c5014a27cc0048a570042294c09b8a611f4a30b2010c017149e005405289f314ca039452986e114b500260558017149e005406280a513e6002452a802114ca03945298a5b026e398c7654021814a27cc1de83bf14d229b428486fa8013002400b80a513e637240a9879e801306ec00a80b5014a27cc0fe800914b608447278a6a8013005405a80b30ce6142453640038006295c7d780088007005c05289f31b92000c00b8a4f002a031405289f314a6062431e4003802e293c00a80c5014a27cc027820514b603945328a53026e062403086c70bca00840018c5280c3005c5278a53031202944f9813700c1008600a80c5014a05c44f9400994be008452b8a61013600240008017149e065400a80c5014a27cc05f8a5b01ca29945298361026e174a05fc09b0012005c52780a513e6294c18c8c508137005c5278195002a031405a80a513e6013c36385e50c4e02fc04d8a5b14c202dc6b3820b0f3502fe00b8a4f032a005405289f314ca03945298a5b063231d204dc0a503da27ca010c017149e297c0ca8015018a02944f9804f004239ec1028a5b01ca299403086c70bca02fa030c01501ca299400b8a4f018a02944f9800918ee2ffc53085eb185900860528fd313e5005e05289f314a6005c0a18a66802f3ec452b80f90042005400b8a53018a02944f9804f0136080452a8a5d057e297c0c582670d8e01e452c822701ce0c5c03040f9802a3ea400b40e79f62295c05289f30136080452a8017013f08fc14c409b9f62295c010867114a6026c16d8fa314be062c13382fa81373ec452b802118ba338452c86b9002a005c52980e514ca031405289f3044e29546848ea31f5202a41348a5f14da16f453484b1092101867d88a57004219c452982db05fa297c0c582f68043179400a801714a6039453280c5014a27cc5338143017d005e53380a513e6141405289f314b63ec452b86170c5610cc5348a6714b602944f98015018a294c0a1818d095e06c452e831918810056073801507aa2fc45344015813e299405289f30136008452b82050e1602cc07c8a5f1b7e296400a84f318de31742f28a6718c2345200ac09f14ca02944f9809b0042295c102870b002a299c6e4836b002e018200ac09f14ca00540108a57013602944f9843314ce29a41b584ad0c2e1a6428140f991b2039e04f8a65002a026c0108a5704b602944f982050e1629840198361016e17fc2f2800b1a0d02de019836101a5027e00a809b0042295c12d80a513e61c2c02780b30792027c0738721018609e452c8079016e04a463840b7813e0f2405980e70e42030c13f8904813f0f2405289f30136008452b8205016603e44828dbf14b2027c380868e813f02dc1e4811f09e60d64197809f14c629b405980f9120a36fc52c852b002a338c1c1411f813e298c53683c9016602dc07c89051b7e2964295802114ae06e400a809b04b602944f98205000a31bc31b8c730d1a087c16d83f707260e14226815f07c103e604d802114ae096c385809f14c601ec05289f3002a081423482ac816f29b400a809b0042295c12d80a513e60d6c1b8861714d61b7c27a854e813f29b400a809b0042295c12d80a513e60814385809f14be02dc6d0835b06e229ac2088aa90866066453440b789e60d4c010809b14da027c52f801514ae096c05289f3040a1c2c7e38a4f0866299c5348199016e29ac1b78aa8816f027c52f801501361c2c0108a5704b63f1c527843106660f244d48bfd0576) (ReplayFast.packedGroup 6 0x247c15a8925122230641a2837d19a224e403642b592160ad448842df864e0b8a15ac93d0706164c465891f122a249449384cb06fa10041a28477083e257415a8ed50b220b7a31dcdb90af918e62c6832e8c5f14f448f45938c5e360c2c9462f8b46245230dc49f1e191866082843b0ce60ac22c9c5a51195153624f84348a5b156c2b28592875b150c1d64201956227fc1008aae8a2b31742f288688a0f151422d44bd812e151c12a44938a8a1d8a210ccb50aa10f9629e83e4882314f42648bf8870f082c515434b84ee17ea19ecde11d790ce62d4842080db331c36c852c8087010c03642f98b5a16d425e42b9834e278a0d9c1510305069e0d38515123e146c41741a7924e3c3c41b414f930e3b5c4aa40d9808a06ec06c806d016a30d41c38d008243151412840ff80ea01ec53840e985da30ba06cc38701b21bc40a8814f023606ec283883f0e1103660a781bb008a33d43178e9b107e1f7c0fe80b9016a3b0c2e085b108560364074819500d2046c2d785c503ca136c097825706b632241b98889067a03fc30d81b30c26185438586830c560d2c5ea8b31082e2aaa074cbad15862ea420b870b19122eba06cc0d9034e06ec317883f008a07f405a8069029e04bc05c834d06e600a407481210c261854622862b057206245ea8ba704ea2afa15ccb2b1a222a8206cc1a7037618bc6f0883f0fbe17042d7804503fa02d4034814f023607842e281e5025e095c05c8cf5032a0ce420882b901fe32241b9863901d238fc3098619188a19dc35f82f9063218ec03d83c30a9a124c06c8b1c8c772cbc6888aa4882306ec317883f029e046c3724339829e06540dd862f107e046c37281a70c5e06ec41f87df0b8216c421585c51d8601140fe80b503ca02e474d814f023633d415c80ff06722c8454e8c89082e1c2c5924339834e06ec3178e9b1bc201140fe80b500d204bc36086150c7503fe19c857d09a2361c20880fe8d8301140dd862f03fa02d4034812f0246053a31dc3730dbe18ac5ea8b8b0a9a2dc20d3c1bb0c5e3a6c6f0883f0fbe17042d7804503fa02d4034814f03c209442e281e5025e095c060805106b633d464483731112127c31d8ef10c32185436186770d7e069c0ca82f90d822e3459180d716b11b0618c8b1f0a9a2cca0d3cb8917562cb41df81a68c771f2409181951581186e3e48123032a2b0a1a5cbb5158e2eec01e841706620d2a0d9cbc316722ebc5c984b3063206ca19ec62f008a06ec0fe80b500d207940f085450fbe378409780b9107e3a6c0a78b91175a2ee45648e910c361a746448373069a346431c8bc717821b0431d833d08222ef2372c3870e111b065e08b91175a2b245be8bc501b203ac1de86c08bff0a1c43c459f80f201d403d8a7a884f354c4bd414f83761bc41c3814f1a0206ec02281fd024e079405c8d871a31053e1c386f1037618bc41f814f02a21c220a7c3870de218bc2cf81bb107e3a6c38482d11a3215dc21386e90bfe053c5488a9506322a3a2ffcad715de0c64572414f80aa0e1c31781bb1d361bc42cf804503ca20fc38482d11a3215dc21387df0dd20ae40fe80b903c2151431c80ff09a2378437d870b029e105c2ff8ad0829f1b940a7470b92be3be44b246fb95c62b7c20b843508221bec4b046e98dd22bc43858a988dd323ec37489008e1723ec40689010a263414579470992da3462317c3870a0d04360868426836703540c581b1036618ba380c417007a0d2a37dcadb15ce14ac57046f98b922a5a37ac439103d1bc61c3804500d202d461a85078376141c68c46e98a262032372c31915d91b0e03c807b16f114be47c852f12011b060ca8e1c8d7b01240f246ad8a7a1e921e9c3d307190e1e1ba8fbf0a02009c1c380b503f90cf606c833c8d4302046bf469b8b1634c2347c83d17dd1a2e0ec8e128cfb0efc7754059805e033c09e80588cf7323c10a4663812e151c788450f83ae39c428786628cf30c4c54b4675985215dc06546738cbe12d2338c5a30b4a21f21acc11506b1196e2bf8e7e8caf17043ef8f828cab163428985948ca3258429c892e896b1b0c33d81a9096a307a324c4cf015912d644b84b48c8b04e44fb46398c7213aa31fc539113118f64728539119d18ee2bc8eec8c73361c0ef84f08c6b345c315461f80ee113c1e080ae829f285c0a78ad48bb30f0c2ec461781c63ee218ec31d0cf619f432f86ef1b09125624a840b086918262bc83408c0b2bfc57a8af915961b845064603930e10ec4b245ff86322baa133c7f10a6e1fd2131c26704c62d42159ce05056517ee2ba857b1a7104562538dc6821b043408a8028843700cc10d45d5831232ca2a6c3c30a9910662398418847714ec11d45d3831231d22dec3951fa1034e1b680d2874703941d145578956057a25cc5091f990ea625c83a8852f039414b4551818e3a7a2a7c02d1e79152e1e38da28a4b01d468d4173833605ca0d3c0d5034d14162d185568a0714dc56744e18b0a24da261c5a30d4104ce09a81328943078c0f281bd1ec912660258c20892707f412b8c5289230544513448f846a3b8a069c031041e034a234c19d1b7d104622f8bf287e309e46b943ed8272344a1f3c4830a860fb41d643e588ea0d1421c8d9887c72f7408143e1837a3cea0fccde105d907360fc81cc87b7120c67743c592d209521dcc5891cd9))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4165435f86d60d7c1b7836306d22902360ceef0d8200a21b6c9fb03fe27f21b5c35f06d60d941ae8a4886d729141b58bb286c3108c2db84ee86bf0db4459835f06c2292a459ca4706ce2efa451c7eb07ba1f3a44bcb6302762b6244acb37149604dc579436d976e2ec41b68a42870f0e1c65d8a21040a2d1a1c3cb57070e2cfa11fc23f12651b3e1ee89448b0720fc165441f8b061c0c367834309be15a420f44439dae110a24ac12b0929110e22189108df3361c37c41c58b2a1bb437786cb03892246040888d80fa37da2a6c40b0a990cee23f816f067506067068101030121fe63e8a288ca3194436e487d9e323842026c065009920264048f5b08de259a3acce030eb121ee29d884090d321ec239887e90cf150c73e8f628f6311243e547af8f5e10e43d846a7899e1a9a432c2531e120952351ce550d46060a087c117021e361a233c20508cd21262d08c908e0f16340dc46338a762122253c4a9094d076e31981da8d7f035c35f459b818e1c1a15ac4390569123e063848e8143028c05041af81ae06ba1a5c5c90b3503fe03b80fe85cf0b9c1a5485b8b4237c20e2c581038921161dd8e8c837311cc0dc41f387ae07ca33ec25f0cf91c1e01c8d3a8c47064c31141c38a86070a10fc18d043d07b60a081ec814302843834009831a002241ec36d133114c62388530835f06340d7401380f6004a414c5a51c25209e7b58f788a5b053c648852d129520560a788138fa6175c6484811829e0cba221c58f0885112621e84490fb5135626a8d5290133d6c4a8429f8f16366c3c04247848e0a7a3fec74d0db91fee76c89608feb16c433b4225844a22da233c25b08cd1fce2d285a11011114620084508fcf22cc451477d8efa227c23b88948fcb012c01447c98b12150c1ed474d8b4a1684472471d83a6204a38dc5a50b422112372cbf30b7d02fe05f82ce8d93378438e46578c7e230a289c0291b0e354a0a7c14f0a263db4401450d8cee14342e0451386a63dbc0a7cf4d029d143613e82ce82cb030c0338152829f053c390850d1a7a0c4c0b2450d8a1a1f2438d874d0d92207c713879e8a1b1f240a7834f0a1a34f462683130aa9143628681cf0f921c6c3a687e50a261382286c7c90256143428584ed17de125c38d874d0cad144e37285131bad195e0a7812b069e1434390850b09da13c42bc84d317de14d42d785b70952195c18980c31eae04ac6be47e5829e0bec1a7850d0a161fdc77e87050fee134c7b187d79efa07823e4c353029d1b964c78539127d1b663d28e35135514462078a02829f14442868589099e1b340a78403099e142c49584eb16821b620a7c50d0a16133c27585b70dca163c6f5814f1dae22423d2c49f1ac11b96286850b099e13ac2db8deb0a1a142c267892b039e1b923cdc7f50a761eaa3ccc8291f2a2552085c10b09311d8e27684f10aee39ca3a6c74d0deb1bd4415474d8a261c8e4c0843912bd1c7e2bc8c268e13009400d8c330a8a1c2238ec1fd04de093a38dc7190a26257c23989808d93144c3f988c112be1b244c04719905611cc40f451b97921ffa060c0b501820fe2288c5111026144c49145118a36144441946d98b121c8428584eb0b6e1b62372c50b09d61fdc29a84e10dca240a385c5b703051b9628d86e5103d110e221814e8e131c842858d8709d51bee09682ce8df31f44353410d8aee134c08646f194762aec09e8b288dd33054079459b862a166a0fcc2a503f23e0a361c5a50d851b96239847710290c2e18980c286130c2418580c28dbf0b1c16583091a851b6e12786bd04a11b6624c842889370d4c0d34383893a0e0a1f5ce2f07b23aea1c1c5c90706126c1f5450d8b1e069c1a9850c8dab0f6420946c988e6389a345c3030d151b0e2d088e08d83103414146bf82623d7a0bfc097091605fa2e8c5d10655060624581808937126c260468b85a23a7233bce0f0b8119ce36486d519ad129e25380c28c5f18bc3398397072a2a12339cb97073a2a1a317ca89173a0e645cc459b8936170a11cc4a70471164e181832a8abf22145168c2e898704046d7449d86261be2036c06d0806395c036448397a6230a22bccfd049d0ff60d389ee8707121424e406d80da2442148c4831bd501b61c185c70b0e01b42c983fd07c6240c48f8291111e166c285832310250ff603683830b8e0ff21c1c927123e0e0c0368d8312362454447867309850e0e71e806c852314f4485406d9222115c03688cb0522171c2c38bdd123e246c426853f08e6164c345888e80db0a442e3806d0b262444485862f1c6e246c7b387cb055a223a148c291124d0b7e2a38c00852301b424f88cb122201b4148847d123e0e0c2c9855f123611cc33b856108163ac4231892502ba0dec29b86db0dfa152433382de8cef069c488806d123e0a442af891b08e63b5c2c98d790ce714dc492455f88fa37aa148c911123e164c22b89031216249c1488ed70c5e107c2af8f3688af38dc03643e5893e38ba15ac477068a0f942ae855f1c363a62159c46f080204141598f2c84ef08bc79d82770b81060604b870503020dec22b406d92220ad42e38f8d056a01b42c8891508de247c426888f0a7e07642c982da8b23171c2c38bdc864f3d9c3e542b5922224540d382b5124d0b8e2a3809704a50ad648f846f0b26249429b8c911c723b5a036c90b122a) (q (ReplayFast.packedGroup 6 0x15b408787c91222246c2618d588c3301341518e750cea38e4221456d909a1c74447437f80da0c9c493875306fe01347a18d8302d615b21bfc06d0b123c9c15286190eb617242a2837f1ae5186679381bd1e8605ac152806d0ea6144c0ef81028a27162428940cb819601322b6cf7d0a86141e6c384ee865316ac792832e864f223c2b688cb065223ac71e832686530b4c19443278b8e0c9c48d85c70ada232c18685c100da12d44888f270a0e304478d44b588e6041421d84b50563197c34f82b08adb171c44782a31c72246c1a887cb0b3a3d34475891108e61862158c2b10ada3cb23f4c28703a608ec65187e88f431e8447c483383be0774014482384b607fc742481d89ce3ae240acf4d0d8b1b140c144838512120a09dc13902762862409c42d17f91fce2c28e828fdb10bc5fa47bb885a2fd2079c0f31b891bae1dd83950dd51e8e019805b12fe033c58c46458f761fb43d1413390c23e5c3228133027e2812322cf970c8a27e23f6c2870f551f0e42e828711dd1eee14387c28f7321946a0824e80e3320c48980708f5f09c476146c58d8a0462170c7350f1e1c9c2c282e08f1b1c8404180811d5a1e3a3b0c7610a721e323d0c82f050e21c23cbc22303991e564848ee48efb151443247638b1215dc26883418fa20d0401444078a8a134c0ee84ee859315dc4d984068237046c1644707899a216a166c2cd185636343ef84ff111118ce31988fc8df7232411d88fe8db33c8c2918b488dab0a640d3852916911b464c386cf88e625920e5c1cb103a11bc41141cb88da072a364cf8b116d1a9647a847311dd1a3e143884083ab075463287fe83ab07540ec88028a4f149c3ca81d70f41196e1548a008c7739145f1461f930e11d44a245978b4a16843dd44118b0211dc20844df917211cc454441989be159420c86d08a7f261c36789268a4f07643cb44e58b1e1fb41a987e6894714fc2724251810201f412844198d4a1062155c22305550fbe1f78c24860f128c18345119b1230ba26bc5cb05fe0bbc6fe86d50b8104467828f10812b044404a449d8f5e1104223889e889322ac453435f8c761ee4468416783c6059a192c343119d07162bf81c50aba156c6fc43018cb6156c2b38c2285db009428841cd89ae0732163c1930c3d08a6198884482cf3d342c9804d058e0bb414a8ebb04e6059c71785cb060608a4253801f00fa38642db886485db3aec139829b01ca038427e835306bd0b1e75d859307d6080a0f9cedd0ffd058613f832a809b013426780ad009a0584201859682c3013448a82c708920c042c782c705b201340b0892b10ea07cc43e881483e7013424e81f318990b1e0268353058e0bb402642c7809a21d4163810305f62052176c443058f125c6268deb1b1616dc27e8d90824f024c129404d8a4e151417683010b1e0c9405681f70af2134c02682d908ae0b1a026c0ad0af215dc419804d0d1e361c1dc8127059e16ec6c544578626217c22b468f815a134c2bc85770a8a01346c38127123a0b3c0bc885f04a50c9629382ed0602163c4e4830d1e4e0c9402685d785b20cf2293cf4d1c72053c2bf810310ea149c43e85d70fa6176c1978c170ac216343f388591ea21c1a293ce39029e166437781030d9221d442981d1192213840e987f285db0bb4347858f0a4e1d8a347ce39020621d42c78f0b121e16bc2db84d10db21114095868e8db31b6440a4341825a0d02364c77d10722204648404d8126044402641f783ee1b22176c5450b1e3c2a13cc2a5061a170433b827905d90cf6186833d1e4d12a62d285a111a50cb618681f8860312a448a8f4d06060c0419682930b9619da196c3010a8a093c6f982550126378419280ad0af21bec48b432584460bc426880ac86030c0c4998300817f05cc05f43018ba20c040a783e50f3221d4081881286030c042a282d10b1204ac30484ee860312a4192830105a2162409589210c12019c277829b06590c9649b83248c1315dc304493785a20b346158e9a8b2f133c1b044a98b1e24dc254416787d63c840b38e788953164c75d82730b2e163c2c48e2f0606172c707829b099e03741f284a91ed23c2a49bc5451e1524ce2e583031d7609cc70745938b96164a0e6c2a7039924be1aa8028924b0bf442f492385a22a4a490c2d102b1247e77482c8902f20ac23a881690db10943e5410f891202b40878d2090a7040c38d88750afe21b47058852922f15142698d870126285248ac51d1255244e07082548f63151412a41f79bc207dc22b44498f6211242208910921f149c27648cf887a37022a0c541108d18e6436847310b917fe2ff88368253324431c812890371e9c40d82ce9067020403e80b1017237ea1afc35f00d917fe2ff89008ce719cc51b47b78b5e13ba123c049048d18ee22387b68a83150446744a98952393431d453d8a7a20ba0e4c1c904ed1ee622087b88e0f20cc4158707103d10461a284108a7b14f440b46638916198a485c9930a6e26321dace450769242648685548a0b0df428248e78b4a168447341e997ae07a42e04907910a39342e2481b885e0afc2e144a5894a206a451c8a30f95241646e847311a9240e7b0896b08de255247dcb87082e2ae2459c8b310f1238648b892112a51f3e3e7853d0fe123662c08f128c07180c3fc436b86d61eaa459c53f13190dae29f87f086d3) (ReplayFast.packedGroup 6 0x2ac1c980890bee18b40d6818d01c502ae58b807f0072010c25580870012034c04485f10bee1a0431681ad015606340c58b6516b60f5472184691a522d7c7148fce81a70e741cc8b61021e2d7a052c039010e034c2fb88a501122d841c9839916be301c226810f15f6063c052410f879200247218b65162e086c07083f681a7010c25580870c5a0a3458b4043810e010c1ad80b716ba043c0698393074a29dc01c80e1023f15440638ca481a702dc069810f96c600240878c5714522d7458b821b01c5043e5b180b700860dcc56c8b5f14522d74019804306b6021c2cd8a7702ea2c5c57d8cb5066902de05b8b5c81c710cc5b240b796c62d84021835b0012038c5b28b17016e2b6462b821b145102de06b83bd095a02dc57d80ef07d902de0ba80b714ed038e58b806303122d845b1808717aa18a42f988a514ee05d431a8afa8087010c5ae8b6314520d9419340438012010a070c3731451034e00483c707f1021e0438b16815f1e6430140a98c3a0522043c12f0012038c514808715b204c46348ab281230e7417b408781c628a40048b63027e315c5594009812229dc06e8b5501522d9458b808716c212c41de811f0012303c3184009812229dc05780dd16aa02a45b28b17010e2d8400481af06320b145ad40b7873a1f0445240af810e2d840548b65162e12c406d8a29023e031456c8337051a18ac2f487a316b902a60438b6116ba02a40578a2912fe17943088433016e2b62057c0a916ba021c5b080c501b629dc58b843316c62b6425980af0bee18b414640b78baa2c5a004cea7001102a60548a290866225a057c087114a2d82054c0db14ee02460438b6116ba0e745b18b170966002408f80c5114a17dc2fc862d0d3a0f7c0558bd50272018e2198ad88013021c5b08b65001212b45b14009810e2d845b283bd0012018c5af8333015229dc06d80dd14522d5412f8259015e2da45a8869907a617a404883f116ba1dec05b40a996ca021c5b083bd015217d42fc85e90d3a02bc5aa80e101a628a2054cb650012018c5af8333016202a451480e116aa2c5c12f825916d22d441e98393180a00dc747847d167a2acc23281bd0fc902a60318b5f0152021c5b083bd023e031406985e50bde1ae434e86fe81a72c5c016811f021d018e0438b61077a047c03186990d2e17a4342868d0be6034c5aa80dd01c229dc58b8a29005a043e19a8b6281a7021c5b0825d04be09645ad80d314ee22945ae40d396a2021c5b080db1452043c5b380d3167a090c605410f823e021c5b0850b16ba00cc1ca80b7066216f41a4820b0ce5018e08f808716c203141ef839714ee03747db8b548013021c5b08b65077a018c53b80db01ba2d540578a29162e021c5b0811f018a038c02786990d2a17a4004800100b502be08f80871f6e2d82031c08716c22d941de811f018a01d40318ad900a2065c0574063962e2d940c68075010e2d841de811f018a018c057c6c7015e1a5422683df07260e5c0874063823e021c05889cf009e28a4070814706ea018c25f8715169a0d4c1a6843117ea0d020a3c4bf0ea1047e0438b6116c60d745ae410f980e2d7a072c36516b9038e0a18b62810f2d8c06280e501c6037c53b8b1716ba28a40168365066a043c2f385f316aa02d4247808716a208c46b9411185d22d42087c5e70be62d545ec8b3c816726c42dc409b8b0e171c1f140218d920084118810301660084352890501361fa438c40b383a21c641bf80b3022226ec36440b38d9202cc36885890b9e3d240e840b3822211ac0598da70da102ce368802103b208c408189050546026c10c80b305ea3072059c0b305020b4c08f40b3854600840ec80b30475026e4b08473130500861f080210136074431c809503962022010c63903a20b8c235814705be1a2c75d8573021e025c2a38295052605fc4b4816900420e244e242e385c60742224c2fb06a61112171c3e108921b3c171444985c6112431c41cb8b52072a224c81908e616a445385170e310b8e1f0863910321df417189850136360c38284df0546287428142e38c720b8c28389028397112428b81ca85c718e440c85a905c621a428b880685c70f8431c88190efa16a4171844905120c1e0e7866685c70f8431c88190efa11ac2d4840b0cba0b8c0e7848305f61272171c307094a151c17184bd04da33746a38c248cbb130c14481cf05c612f432e826d007634e2261c4c31c2d206604a81108efb053c368466789861976646865d0cce0a8c171821705ca05740bf470591ae11cc46f43e187c218e2283c16f02fd0f862c881d08223256c239897c821f12f41f08e2a8043122c0108cf708c5025604a88191b5e05fc078883306661c1204ac8190a8a043c6d7817f01e2044404a8506822336bc0bf809709161514088840702de1df240cc0830e090fa61f48e768b9b16142d0885b0ad62fda20ec5851bd910362c4857c8673041419c841c85f3173417c840d1d8d1f2e5b58b8d040a291a206ce5117d610346ab84348f93206444d81d310a91d4e0208d0309751c7603c8d348ceb113c311464183c6272c2b6c56d1311186632081e08adb15b445f8f3f108515b641888bf10e50dfe2c485cb1e910c9e1938927029e0c9c493888f06fe232c151856d039e39d471c891b0886111c436456d86fe232c193888f00da249c3a9804d0c32))) (q (ReplayFast.packedGroup 6 0x2acc0438b6302b612bc20b83650f8e363c3e2401380722acc5ae803d000a021c1ad805b0bd61aac5b184af1b79001e1b9800715b20014246803500722acc00980ed15f6066c00d86f702e5004e0038ad9005e2d545f38b3d014e02745ae8005031a00d45af808700822d4413281b716d2004c1d1862d095606b2020c00715b200bc5aa8257010201045b4826b16b606846244041806a2d7c00283c1024a0e8c0cd84ab0cea2bea017c00904ba096412f8b5b16a22da40408ce6800f00d45af8039156604740038a29028e31fc53b400797fe17ac30a862b013a095c01c8ab316ba00f4002818d010e002402d805906b60f241fd84ab000e06c200dc07f0012095c06183cd16d209ac132811116b5001e18b82851a8e2d52002c03516be00e45598b6516c600141e18b69000e006c514802f066a17943088433021d006e5b2803516be00141dd8b6106e62d74219800d80722acc5b18417006a2d7c0438ad902aa03ac72a80d314ed001e5b1803900120d6c0728a2916ba0d8c5b38e510866006c0aa806a800b2d8c00280e514522d9401a8b5f019a29dc2198148800b001c5b4800516b6062c5b18b65006a2d7c03d8039156600240208a29005e033c00682630d42067c05b8afa8083001c5b4800516b62d8c5b2803516be00e45598009139e010402880a504ba098c5aa86a1044e067c59e8afb01da018c16b8b6716ba137419882750e021a24307406380722acc5b2800716d200240028b5b0082014405282630d42067c57d80ed03162d8c5b081f116b901465b2805100c501065b283d916c600e45598087139e035c06480d516c229dc5aa807d008204946188d03033e068c5b38d4902aa1d4c59e84f116ba377426e85df082e1f52052c00716d200145ad8b63031600d45af807b0bfa17cc363862701c629dc6388685010e02945ea8b5516c230c45b380ab16b9038e0c580391566021c0078b6d014a06ac1188b55062e0a5a003c00716b900360278c390669001e0028b5b04d6062c5b1803516be01ec01c8ab3010e105c0458a29001a001c0698a77019a038c1ca8b611b2a0dcc3a740e3806a2d7c1988039156600f404383470d0e183408440d387323a22006c03516be01ec5b1800516b6062c135808b145200e4559800d019a29dc06483991dc217f2066c35b18f9003601a8b5f00f62d8c0028b5b031609ac0458a2900722acc20b8b65001a035c06480d516c229dc5aa80411862340c5b3837317ce0ea459e84f10856286a055c03516be0cc401c8ab3082e00f4380834709ba0e4c1238b3c801b00d45af807b031609ac0458a29066200e45598417007a021c63885fd1ad6182c3428c730c4e0d1c1c9839914ee010404c8231014a34445aa800d1ba608745a8408b809e0d940678c39008500165b18b65006a2d7c01c8ab30012069405583cb1b7e2d445ae803d082e0cc40028a29009e0d9406780430bca179c2f486810d060d1c1cc8a7700fa34a45b4871d1d92061c0c4844d15f62b641848172800b00e45598b6316ba105c5b2803516be021c004800516d2022c6948a7700fe0e6474480ed15f5001601c8b65034a002405583cb1b7e00147128d2a800b00d45af8b510a562d740048b55019a0ddc6358b3d1b6e192c3488ce3000903365b18b5d16ce0d8c1b9832681572d8c01c8ab3010e2d8425980ab145200bc51140ab801e29dc5b080d716ca02ac004807d1a522da40d2803516be0f546df8b5104522d72055c03906b6052c72a403596ba0ccc1e780d315f602ac5b2819300722acc076803514ee2d8c0438d110c0e18840b1844d07160e945b081f1162d02ae5ae8b1700722acc5b180d315f603b40438d110c16061c0f88b61019a068c05540d381a62d845b18b5d00722acc20b803d01c62b6458b84b30d7d038e0718b6508be0f44041800902e60a9436f40e381a62d845b18b1716ba035c2568087031a06b4318869d06ba1b9a069c0350d6629da01ac0390012021458b8035001e2d940698afb033e319c74b8d650181034e58b803516ca003c5b180ab0346033430580e2819b18ac069403586f6033401c8ab3006a2d8c0438009019206342578d25001e0e4c1b9811e819b28a406380cc823f0f3c1fb40cd96c62d7c01c8ab3145200bc04380cd12322d82066cb63145200241e380cd07f200e4559802f010e0e4c1d28a7716ba0d9408f40cd945212ac5b18039156600bc0438b5d06ca105c1d0409187263c62007cb6116ba003c1ae8b62801f2d845ae808700722acc5b188a50bea182c06684171a22003c048414b886605520a4cad9028f00e4559811d0c2617cc747839916b9043e08e8ad881c700e455980ed010e2d8c6888b5c81a7002463383c700722acc3128ced01a62d5466e827105b9034e0c3808701aa06b45b180ab095e038a05bc1ed16b902ae01c8ad9156603b40438b5d1a22333c30340a581aa33a2044c97f19821baa021c033066900e605b8b5d007229dc58b817515f6061c02184ab010e02245148033019e06b431585e900b60d945b14089807229dc0ba8afb008e010c00483c906e601ac0a58ad907ee03bc25589cf074a0eac5af84bb16ca113c1e0862280732d7401c80c9162d00e65b18009014a2b6404480ab0072010c0438365023e166c1c98b5f08f2301a055cc571451022658b80a515b200e402184ab010e) (q (ReplayFast.packedGroup 6 0x51201ac035091210ac01ace390042200c0538837103e1bd42c2814f0b321bb4377869f0d6202ac73588250b46176c6eb8035020502ae41b814f0b321bb432f88031016107464581cf0156013429e40ab900620dc0a7880b0986146a053c81f100638e441585c70b3a203425a83510f3d02962388450805f082c017404386ca010a04ec039118902663ac8020812315ec40d408b8ae21822044c0fd120d021e19f832680e315fc194406f80621454411406b8d3e1ac401a40698a723822032c5c704f1018e0e9867b1ea1017e16c858280b7171c798830d054a206a02cce1f09fa3ada029c76f0e621d743a084711051007e293801e80a328b42094041829e165201cc8c31e9a38e4112814f114e00f4457846f0b4615fc2cc86ed0dba00e431f403d9c72230c2d0803d0cae053c7a688a7113211dc1128c90807b3d34453803d044a110424a87b4807b00f40208095020d01060a785990dda1b5c33488831186168423e803d1e9a229c04a8039108208643d2837b0a6615742b581b905ca0ecc45b403d917a36ac020832706a6230478f88bd007a22dc6d58041064e0d4c46084c91e9a229c37686cb030a0a4444c40419e9a229c21e85990dda1b2c71988c2807b3d3445384730872053c4618ed1109100e64618ed1012a21ea007cccd001d00d62008180805f03446db80310c8d00b603780708057077c289401f8f521ecc0e9879c8037078c14c801b0f4221c441788bd03a600ba00dc01f00360754015884113160a22015c01b003e00ac0ea81e3053200b4443868f005f1b641a986d4805b006c00f8edc805707cc401401f829e006e43c82990bfe078c2b686d90daa2d1416c801b0e4236b44e188b3193214bc00f846b070600aa00fc83717a23ccc414821705ea36c4474401b8532078c2ff856d13861b5436c88b3003e263400d846b0f260e0a00fc29903c617fc2b68b4505b200ac00f898c80571094010401f8532078c2ff856d138622cc00dc2db118900567a78982802320b447b898510de237c3f488b8801f172c14d83051a7d00160078009000e3b1c2c4835b0cb6001400d802d0022053c3848035002a20140178a7913ea338400f8c5d00521794015804b00be36540018105104100d6007865b0012006c0088709106606f41168c0b1d7900be007865b0012006c003835300221c24419814f1d8e2004002899109ea00bc5178a3f069e08d41018a30805f004400780051d8e0d4c0a7899109ea196c004801b0e1220cc1ad802f16ee0d3c1018b6f0f1217fa00fc1bf003d0046016800f000a001c1ad8a3d002a0044545802f16e900b600780090036196c2c480491b0e325c61981e10fa2007e1b48bf4802300540038a3d001e002400284db06b632bc5458b9b005a153c11f8e6f0bca179c5c28b9f18ba1a0c12d81ef002202441a44015803e00242c4801508622fd200ac01b06a6002400a81df0ec6325a00ac00f06a6001c00a83f4803f003c00485e30596325c15388890b6e186200dc00f000a001c03f808100e601f40418721151628f45ba8b9f161e031c130801f00362ba45d2818f01de1762017cd0d0a9d007e0958007001e0014040872116ea098451e807d1516031c03f8b0f01062e7c0298ec700361e3475684330e262e845d18447058d006e05d80b906a61552007c353001230d405c81bb001e13ac2db85451a960784024815712d1003e0048007186a02e40dd8c371bc2377c763835b0af21d8c6c680490096077c6ca800f029e259446287f910f204140018ab5046a2ada007ca8b147a2af471186e302822e82004cf63009a3b1c41b83531cca003c2a480091d8e3d8c026800f0a923994003876b128e170415e83030bfe28c45c2820f1689003e003801b0ed612e4007401b9cca005614c8ccd04063aea007c00f002a29341058b4e802b08441068a24801f2e4c51c820f1695002675d8298800f3b1c0038f63009a0024040807d001e1514129400f8e4201f40408de3002a1c9a004c00f1d8e002416c80071ec6399427885b7013206cc0074009801e0b44004400f800e002403284ed122a134c3b140099906001c27885b71029001e007800901b20d4c02285890036361c0038c9703c22fd40df83d70aaa09fc7bd401b808a036400f80811bfe15144468d1905a21c7a003c589008a00246c38c9709d616bc003401390ea16344084007800e16fa007c009008a01a40588d8709d616dc6a5800d99061b12004c0d90cb6103c012801d004603640228ec7069e04b43e88237059e06940048067061500266418c0905b2008c492812110ed001e3dd81e0800b2c5c5ae8009000e003c53b800516c212c401a8b5f010e022443f4009800a001c5b084b101ae00d45af83c100722acc1ad8b5d007a0cc41ca83df0d321a146bd8b62800f001c01a8b5f16ba00141e0818d00f62d8c0458a2917be2d8c5ae803516be00e45598417000a004c57d801b00f60f040c68007011628a40068009089a05cc6ca802f06c62d9c6188d64805f021c4a487c4803700d45af807b16ba00141e0818d000e022c070400996ba00145b180391566105c257808700361aa4004835b089500265b1803516be00145ae83c10662002410f86bb0d1a0e041e48ce2803700d45af80050d72087a009c0ed089e09d47458d80800f02740038a29002628a45ae80050072) (ReplayFast.packedGroup 6 0x19c2e38053012e01dc03d80790116024422d82451ee62c12048c02100ee01e404c80910eae1cec356872c812301dc03d85a3012235b204cc07700f21d5439c86ad0e5502462c086b5012236a439440918d6e19bc35a85811aea36a439b408b80ce171c04b807700f6022c39f87770eda1cbc7608d751ade19b422d86b51ada1d92045c06700a6025c20385c700ee01ec03c8f7304ee2c12033cf4300a7171c029405f864e0d4c3c3405382ea05e42c385b9085600846b740458cd635d201ec59d0f2100a62c7814f1dba0272013c2a7055224ba00cc3151459005e0ea8870802704b4154802300be1eb2008c895027603aa004cc910ace00f2003ce11110900164a18005139237bc00482f506061cf469780990ec2001c3a587350e8e0b842a280b68013001405c80091e961fd45034009928600146f789c90f26001e3b0835301321cf4390804d039e0cbc2c68052800b001c18185cb1d76001448a83eb04060caa003c005122a250c00982d9000e00240818005122a004c4a182d9000e00242c480110d9a13bc2d785430b8619dc24f80e7016a38b2008c005122a004c4a182d9000e16242bb84d309a2022c00b8341025a1f7c2e085c50b62127c07381c6801302b42a281f7002d001e0098005122a250c17a830d000e15142038456800f002428582d90022349c010800700321d3409440198f36005464a863280230a6402680110bfe001c5a284750f91001e47382990bfe275c0034013800a24540958013004e16bc27781f900322fba013c005122a004c2e182790033001448a8013004e0bec3e9800912860d34602837106ea10b4070801910ae00a4277840d0a6a150c15085ab009a199404e82af006a074c43c402985f61f4c004850b0256250c26385790a1a3e0c2d881eb075a013443a89910e0616ac369866509ee15840b888c4804f02b42a2857903ee3e0a009c12b069e001448a89430b120c3418983150186155403380090a160d3401485bb085a004c0e48027053100a65f787b70b7d004e17d830d0fa60c4c17a812b0b1216ec21681c91dea006400980278a8a101c3dc4019821a0d82009c0e110ae001c0a9810100263dfc00a851b08720e1a009c32f19220c042c684e4800f3d542ff81070636203a002c029061a0c0c17a81cf128616247a6802110ae011400c80270382101c0dd88b105320d4c04887f7000e00143e98875057e041c0a78013021220ea048c0450b122fd421884e90a1601140dd835300520c3418184070b1200640e0802711620a9c4a18f4d10ae008418a831305ea073c16582d9069e030c03383ef02a6040443a87d3020e14b418080130fcd012e06988b6808b01144a18f4d10ae00840148303062a0c4c18682f5039e012c04880af0fa6030407481df05b2001443a850b0a3a04a408340e98b121b346e740c187d21f5a057c5890816127c6918434809700a418a831302560d3c0b240458b12012c07a8045069a042a022cf4d00520c0c4a18589012203ca014c589005215dc2bc84cf09a201146a58d950b621264096850c808b011401484cf0af2250c04885cb1c5e10cc2864091839e024404e8103004202bc06080d99efe21443cd40c1804220a41af84e0815f008447389651eaa20a446e82c30f7d024626784d303be0b643b140458052139c26884cf09a615e40958f830a9a30d43ef80d90b820de42d880c10386012433181e0805300a400c80450096365407485cb1d760f944918943039e16241a987df012215f41508113013a02bc3fc8965056625e2089c2a1029e1e642cc86ed0cbe0abc3da86f1057604ca074c04b1b2a077c00c85890d9a073c4a1835b06a603a40a7811b05b204743cc8112823b22d448f87df0b89046e02580450fb103a614c804b008a012400c85ff02360bec08e8f83186a37843ef80bd01d217042d88c84823b04ac097857b054a362c0738965023a28d45408ae308422c3208ec11f11f6105c08e411f80062a4454d842113fd04765848a3314fe2b7c0c88e630aa1046e16c8b8316fe2adc518841702821f72089c5990dda197c15081128053250c1a68028807b0abc01e4113855e00e2088c3eb0b96104a014c5890d9a1f44014857d037622d4167842f1c5d043e1558102820f17fc083410980e21f9a083c7030636193c37d884a81df242c50f80951ea903b60dd86bc81d7282c0a18ad681af0e1c09f80d6805b1a8c2db802c81cb095402284a081c73ae46e240e188d6108c01040d784020db410582051559035613987ae81a7322c46e4057850e015c0d482150bc2327a067c0210e0503367b8838c8193025402640c781561ed205bc585033220a42d58281039e19bc476824e8157075c01a40a7890a0ee204fc01f105100d605580a7101638e404f8817006a0404401830d1e4e3b0c6eb82170a92173441a40ab9c72027c40b80350202200c41b814f1bae0c02053ce39013e205c01a8101100616941518dd717ed027e04f80a7106e171c04f80a7106e161c40180350202202c15185a51c72349c0108bdd0a362fda053c80b006a04044018e39105635640a7881f1c2e044c223879e813f00d408088031c7220ac04f80a707c61a6c2c3881f0042381c41b40a79c72172c053809b106d029e401880d006a040471c882b0b1e356440f81130f3e0b6422381a9063a0bd4152814f0236)))) (q (q (ReplayFast.packedGroup 6 0x29c4b540399e9a00e42358deb004100e645780271e9a25341a1803912d631543f1843f01560ce201cc0270072146401a4039915e3d344a68027086e0d0c26d80390946107c431859101f100e61a185630b4e1062013c02712f20c9c01c88af062225cc4a18971104a38f446d850f052203e201cc59d12d63d344a688f30b8e22bc5f584b505aa1f8a013c03900be0c9c2ab88db115e01cc01380f880e724d44b584751052073c02689710a2e00d202fc03900be22bc46d8075029e3d344a684c30872057a02fc039115e236c1938f4b12e6053c2c685950dda197c64581cf00be001201cc07700e6025403b807300da1dd41528f27044200e203bc07700eb053c03a40779d2a01ca03ac8af10c63b744b84073864e01cc71e814f12e225ac49a82b5125901ce71e800480cf0b3c0a6818280bf17242c480cb009a15e426883e71de61b9201ec2a509ad00e617783e8804f155c0024025820a0ac2005c9bd0cfd000e0f38dc480031e2c0008e391e9a01ec03c80211da900063c080030f0e000437686d70c9a01ec03c878b0e66026c26687250a6614e404a875e80070004376800b0f0219a401380031e860a946fa83ff0d6201dc03d8025091a117422c8772804b0a946fa80730d6219a47578103021e0b240124003800600e418b858f0116017c6fa82d90f4e3b6c01e405f800600e418b858f00f60a9c02f85fb1e7609b42e282d900ce127c602405f800600e418b858f05b200f603b807500f22c0453c817516362ad4641813d145d009e26785890cd201dc03a8079061a0c4c04580271bea34e469182b714f22c040ba8c8311e1009e1898315061a133c013840b0121009e0018039062e163c03b80790196102462d82d91601009603b807b0ed21ccc6b68d750ee6397c3a2400b80021bb400582a5061a3e0c0128027093e12e46f440278d6201dc03d803d0ee500962c584031f89002e00086ed0cd202642128589099e002c039807500f20244010840b093e106c6b7835709d613f44d585c50b620c5418982b705ce118c0618a791e32152c612400b9c6e38f424080908003000c0a780410b3216343c38e39001600041528353004a1a9c221402580060c9c3bb8bcb0e2d002e2c789410891000600180410b1a1e1c0128001039a002c0138003029e01ec03c8c051cc22dea013c0030082163403d8079015a05cc6028add01422d4a005c003008216343c3807700f601e405e831303f602fc02f40019db6000400580bd062602fa005c1731db608bc2fd8023110a0b3a000cedb004a000c020858d004e08ac602823100160004051807700f603fc57b8afd048207d4585863703fe076a013c003008216343c3807700f60c4c2a985c5180a2bf40508433159900960138025037a3b6c4458c5b10be090c05e80bf180a03fa012c003008216343c3814f00e601ec03c80250b5a02b41aa8c0516f6167c27d84fd009202243f740ad80ee01ec03c805f980a2c12012c003008216343c3807700f601d403c8239004a26dc5378b05049630cc1c840258006053c020858d0f0e08e403d80790abe03ec012840f180a0d4c4e98bfd16f5009e71c8003008216343c3814f0b32163c2d885b50cf2316c013855f0d9a12241a984cf11c1009e2da8003008216343c3807300ee01ec03a807914de2c1402483a7004e18ea01cce39006a00e400187791796195402f40398e921bb436b8039053d02663978d750e7d0246358866900ee01ec04880ad1aea0262056c6b10cd21ce46ba8090807300e4376864d0b1201cc1528db305fa1ccc3c5809b0e4a088c05681df12520bc2056c0c90005026e03a80790a76011411e40398e8a1bb43348d750072000a04ccd6d0e75024603b807b0e5635b4396408b8f6a35d43de404583a600d201ecd6d0ed1000e3c8803d1c72000c081804480cf2e5459383191701014e0828954808b000c2e380451ee2014c0338f0d121a07a418a8073018601dc03c85251602036c06e82bf057a1812033c067008a186c602406780a6000c02280670a4a3dc403981a5093e3dcc047830a80cf171c0f440538b8e000c0f480451ee2014c033845f033e1442033cf710b8e161c786819d1cd21442029c04500a616dc6b7802100ce117c07380f10855019e7b8858700e601d403c8f0d1dca24340ce84610a2205b453c82b71c8a033424382830aa9011600185c700ee01ec03c804503d22c12022c00300a6171c03d807500f207a453d400380f601d403c804500ce000c045809114f603fc786890d190e2212048cf710006019c02280910a4a301c7158cb1185e00940788daf07150246045800300ce1564772408b80ce0114045819f01fe05fc603408b80ce000c0228591109e01ec03a807914f603fc61780230b8e09da001c09b008a01ec03a800301160b54543400380ce301c02280750122000c033807b00f229ec07f82e900ee01ec03a80791e1a3b0c246854914e60264387870d0a621c4204cc07b00ea2a32048c0450b0e01ec03a8079011629ec07f82eb05d2088404885c709aa19da048c08b008a03fc0bb807b00ea01e453d82e90446161c03982f1022e00846b785c70b71022e60380678b0e3d3401085c71ade39a2022c58700ee01ec03c809700a6171c033808b08fe39a41228d6f0e662c14010854b1ee22c1c6cb8b0302020e6c02287368117) (q (ReplayFast.packedGroup 6 0x269c02189ee807f00fc025c04b0b12161c1d8404b934e27bc1a9804380960c9a020c03b016500fe004841513be269c00189cb041603444f289e9006216242d68587137e0cac01f85ed0bba0a2c118801a807f01740218040806300c44d1803f133500ce0048209040e267a001c0030b12161c791835300b1000e02c835b00a200242da85890b5a162c2d983711d7e269c4ef803300ca02cc6b489d100ce000c118846680cf00244ef814d136a16246b489d10dc226fa032c05906e2282202fc6db03c50166262832700ae269c025804080af16242c381a680a316242c389a100a20ec44f1405180122764026c2110069012e1b7836513d101064f3836713dd00c60198031138d004e2c389448013004c00485890b0e356a009c013025600242da85ad0b0e162c1a984330982111401ec03d13dd004e02080130aea32a41654041801214040f58013062e0a042c3804b06420b44160804d13ca26fc4da818b00a21fe401a812300821854379862b0c86174c10940518b6a16b42d981370262269c62780b2809b161c00485890935012e00485890b0e126c4f1403d8b12161c24d40138aea161c009827104de22d2009c0091a8e3aac1a985870b120c9c29481a713da26644d340098b12161c29185890b0e3c8c01e89e3064216b4516803d0012012c4f18321002616b40288c0c809716242c38640807b004c2c485871e4632c44f182d9025e04ac4da89bf0312048c5ff85eb009609cc0928eab19f600f44d389af06b61542025c5ad13e217042df83af057a336425389d113da031413483bf00ad00262c58008802716d42c485750b0e162c0408083017202ec3908de7117626544ea89eb0aaa1e0c4f8852b0f0a1e3c3b388c30e861dc43bf858d0546004a01ec9ed134e26641934029876a198a00acf4d0011004e200803c801f0c3445a400980821bb471c8021001e15fc0148059012a002400984a90ca1002602c8029012a01340e780410dda197c0a78e39004200546c1804b00d210e4004401580b200a404a804d039e0104376865f029e38e40108073061a01640148095009a077400a8e391e4e0a9402f833d1ba2090c13c81fd0b62019a02cc0291c7201646c18065127a38e401080410dda15fc79486dc80cb38e401480591e4e37446c182a505de272402086ed0d3e00842bf83e900da0194794806b00e23c544b040718d3e1b2c7ac8e3312e901ae4aa832512d5019671c802900b227247938dd1054a0bbc1f48d8300821bb4010858f0afe3d4c47080650dba3b64035897080cb2564035896e80b3163c02c8065013a053c4ad88e300e225f2032c059029e163c3a68065013a14dc4b0898311ca01c621c84c280cb010437680211ee9016602086ed029e00842bf893d00b21b740e285a50b4212a41a288cc80b31b0c36e40298afe38e401080410dda040c02c802913161b72014c71b00521b0a02cce3902061d3471c857f0042010437686dd1c72040c2c7802100821bb404e80590cbe019464581cf000a219a032c071108d005671c80650206010437680210b1e005404e80410dda1a7c0a780d9192215942548f2d0b2d0056010849d002a10741af40659c721e64007858f00ca01d402f85d680eb38e401080410dda1a7c0328d8300ee053c03a8c9080ef168c2b285a1129622b479687e080eb163c04e826710a21fea032ce39004201d403b85a700c901de02086ed0afe1ff203ac0751c720104376865f029e008404a804d039e01a400440759c720104376865f029e008403a8095009a073c039c06900e501d63e98e390042019602086ed029e163c2bf86dd013a24f413380250986235202cc0410dda197c0a7804d039e019402c40738afe1b7402c867080d3195c645863c807b11bc2b7401d896e0bfc7b5803d0205003e2e58073001e0c0c7a68a2d02221a2c03f801d00d1003e1bf800e80e7003c1f2807308aa1f4c1818ebb1aee00142a18d2700ea0b4416640758042053c2c787cd1922036404e4015802a10e47bf407387ca003c02684551c0230cc43b8e2f0d16039c0348489190a1be2034c00f009a37142c9824702f501462e183d90b81003e1f285cb07d60c0c7178ebb00a237942e88e3d069601a4606800f02cd0146039868b06060fac2e58d4d00a101ce7a68e2f0d163aec18183eb07ca172c0b38103091638641958069001f122c662800f1826023c65080e680d309cc0b040659072322c2a04013854a1624009833b0835004e2a2801303be049c00981df009a01cc35880690ad23d0c032815d1262258c5e6894e80d3085c00981df009a252c36b80688027004c4e480771b0e131c152894b0dae05ac179821700d301d4249802100d2161432840699126230c034889c8027272403b8d8709a2134c039858f0c02004a03bc2a513921624203842680e701cc0ef864880e70a9403984cf1392162436040759262258c034894e80bf01cc26782a51392162402f842680e707743cb40718a762392020cf4d1c7201040a7859906a6110a020ce39008216340a787230b31017e0ef8cd500990166038855b0ace194a000c0010cf9015e0008658807306740cf8f0c804f167447988af0b8e209401c886303a60d443f1802706b601644b58f8d00ad01662c38ec51a7a125c6268e15057e016417c4039915e0d443f1803912e2171c7a6894d096a) (ReplayFast.packedGroup 6 0x1b402b40019c72037c02483f900d20002039c03b06b1005e1c2801680e306a401b406f916e10ec450405191b20c8c26488c0802303f407d8010808f025c3ed402989fa01440218357056e00a2002c047000901b606a8004807300e4002406b8a3e001202dc05b0009005600a8cfa80d316440024067802a1f0a032c0150c8901863ca800480bf00546584059802a3aaa02bc0151a8d014e781800480a33b94002404f9e1a0012025cec700090116271800480873b0c002403f85aa001201dc5c7000900de00a88ee8067005414c402f8a420012015c015118d004e01781830026024c124402792860012012cad3166a04d409c8aa6803f0054443401d994e001200dc053116d00562ce8004801b041401280a880131ed400f87f2800b3d3402c8065000a003404e800900ce012c04e8065001a0164414809d008a0142006c02108de010a002c00d0036169402f809d000a005403282ad00f201fc01f8d8a802b001400684ab013a006c03b805f0b4a0a8c5fb8101009d001600684ab013a006c03b805f0b4a0a8c6ce806d1e9a019400e800501560052002c00d09560012006c069004e00346f540279aee01a200dc00900cd003e28981e4801b0034007853900ad003604585a308d6122442b86fd0d5e00340078065014a015a007c48b00d90036245806d0916017c246800d00361224007808a803b021c019400f801e0074032401b890a01a2006c485001a001400a400d88d6022c2d185b10b860bd42db800d09b601c400d809d016e019a00ec08712ed00260048454801f025c032400d801200ec0814009801e005402b8f431e4e05740048217001a00742d884891e3a1234015401d801e005402b8f4302ba00247938217001a007400980270a9237a42468f4d005500760068f4300120574186800f002a015c26585af003a3c72015c537005500362a3848b006e0032019c09712ed00ae030808900dd009e2e4800f002a015c29b84cb0b020024035885a803b170424685490101003e2a2800f004e022c00e8dfc801f151401d809d012a016404c801d001e3c9c6f482170056192403a402b8a9201ac2c2870700ad003e2a2803b001e374479a400f83be077404c801d0056003c26782a50065003e0ee81fd054a003a015c545016202e41288dfd0539007600e805701420df404a8545007601ac2d080590056021403e8093011a0244039839f0d263d3404140918076129c6e8830f069a209a015c0a1012a02442a2803b0056026a050c09500d900ae2038545112202841528f430c9205ac01540a1865a0b6204dc5450c5e0fcc710833c813300247a1409187a20242040c31f00d9013e0278081085101ae236847100d5025e21b8326812311341c7408f889a30ba004c16f0011022e23f8008810311ec004403f88160022014c029007d011e0408046811311c4282408390ae033a03fc49f001100de2a3803680f70f741934015802a263203cc0150ff101de00a861e80eb00544c84073802a14fa038c015120101be00a893080db00544a2406b802a24ea034c015130d019e00a88e880cb00544b2405f802a287a02ec1051b25016600a80ee80af00544c94051802a21e2027c40500110136020811880970c1c4144047818636fc7a240439c6e0022000c0011e8d010600086e8807f0004409403d80021fb201dc0010eb500de00083da806700042134031800213e2017c00117b900a60008d54804f00046004013800216e2008c0010af9003600082a50206025c6c180288013009c00a8978800300042da858b001a00240008375000200440a880090b12161c7c3801280230044004c5890b0e13140d38009000200bc2488013802616d42d685b3008100be19380130b12161c26281a713d20d744f640138b12161c00983fd098a004e00083750b0e27bc2c4803d1e4500462298f9313c500262c485870a52161c2c482b880070d741934001806a000c00085890b0e0024008899d0066356c4d340118b12161c10882051ab62742004c0090b1200040018587139a00cc6ad89de8007000400485890b0e148c79189a713be27441028034800300242c485870b6600042918f231bc2269c4ef80030022272c127820b0ffd004600485890b6606ec02f40038b1208c40f1800913be272c11989d48003004c00880030b12140428489a713da27c402780350416278c4e5883d01da0af416089e9135e27944da839d032a0002009c011001214044ef4011800600242da85890b66004c4ee802f01da276c1db8011135900be0048013133e270410780348027013400189a50b6a16242d98035041a266c07683b7132e268c008c39d029e004a001c00306a60042001c057000500467c280038792010c001837113dd000e01d804b00860d6c01f800300120dc44ef89cb0062082c068805d0bca179c3088c5d0be63cbc4e8801113aa00bc25c803713e214ac4f5401184f6272c00489df0022037c5ec89ae802302046a18469136a004462f89b8806f00241b889df1e321acc1c98037135d00ee021835b000600c40258371139600244ef820b01a201742f385f309e600fc2da85ad0b6600ec0598059008e014202cc9cb0012277c2c485870b6609544d7801b0ada059c1c9803680a3014403789d080a315cc41f8023057a056472c404b8b0e16244d3804b0a45010e2c485870a52))) (q (ReplayFast.packedGroup 4 0xfc0078c831d2e006c43a801f803a001c01f8d9500ea016464183c5005a009c072401b800e36540048e39003623740d4802a803700846c9805d00e2006a007c0071c4a01e4099803100ee05ec00780d70069003e00e82bf009e0aec0074001803e0002007c049025a00f4007401f9c7222dc0d4801e8003007471c88b70012001c025850b007e00d444188c10b4a000401c8c831b2a05ec74b88a700622264012807b0822009c45e4039803a001c09982bf0866013a000c01d000e01e4025803f0c2e015c09981b5057e00c4029804f02f610bc0004031803a00e400482bf01ee392c0274017803a002401f87bd0b4a1f3c330400980f2012c152830d00b6014c021857700620a3c7934007803a3d3401f8081004e038c01d806b1e0a34cc03c84d90082016c5ed8277001201a41268f1704a601b403e80070ced002600e803f00f20204013803b00d63d346998f0509b2016c71c80210202262c00b85970011005e00e8081004e3d3401f803b00d60134019807901c600d41c3898b1a663c1426c805b1c720084080804b0a161d3400b80510fe601ba040c01d007e3d347828073803a012c014807280fb00547b44079803a0af4025804304fa13fc01d8676803300ec00c407780da00540bd4075803a00fc64185b70d890166036805880af) (q (ReplayFast.packedGroup 3 0xfcc45187cb008e38e43f5400b803a38e47a68021007e00043da8585002d001600e8e391e9a008401f80010f6a00243de8585001601a40028027002e322c06387f0800b002c01d80450a8a00643d8824f011a0454002400b8096002c01782ed0012001c01d804500320454039806110d601fc2db808f02f9002e00e8e391e9a0084004803f00021ef43da836b013d000e0f18c33005e01ca000c01d000e012c71c803f000216140078f4d0042006c01c8c830c2e016400f817b0062009401a800312aa00dc42e80670015000e02a8105001a2a8c1ba8002803700e400e8007007e320c00f8e9710e9003e00e8001000e) (ReplayFast.packedGroup 2 0xe803b000201ac014804a80030074004804b0a1600fc00087b5006a1ef415180050006015400f806500c61eaa002c009000e012c01d803300be01b400a80770e16004c045808f0046004440e88648007012c0028003003a00fc00087b500121ef400281cf191638e47a6803500f2012c034800b005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22863 : (runProg 6 (evenMask 217) (s22863,get4 s22863 0) p22863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5071 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R Z6738 u28 28),Z973,Z973⟩,(R u57 Z2089 57),Z3386⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5336 u90 90) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z6988 u108 108),Z1182,Z1182⟩,(R u126 Z2386 126),Z3620⟩,⟨⟨Z440,(R (R Z5650 u56 56) u120 120),Z440,Z440⟩,⟨(R u91 Z1584 91),(R Z7333 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u99 Z2649 99),Z3875⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5844 u56 56) u120 120),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1893,(R Z7691 u28 28),Z1893,Z1893⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5155 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z6802 u108 108),Z1051,Z1051⟩,Z2162,Z3441⟩,⟨⟨(R u7 Z308 7),(R Z5376 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R Z7073 u80 80),Z1235,Z1235⟩,(R u107 Z2440 107),Z3710⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5696,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1637,(R (R Z7436 u80 80) u98 98),Z1637,Z1637⟩,Z2706,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z5990 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1950,(R (R Z7764 u28 28) u108 108),Z1950,Z1950⟩,(R u62 (R u57 Z3129 57) 62),(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z6858 u98 98),Z1105,Z1105⟩,Z2258,Z3510⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1375 91),(R Z7141 u108 108),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R Z2503 u80 80) u108 108),Z3757⟩,⟨⟨Z561,(R (R (R Z5747 u56 56) u117 117) u120 120),Z561,Z561⟩,⟨Z1724,Z7499,Z1724,Z1724⟩,(R u62 Z2792 62),Z4404⟩,⟨⟨(R u65 Z847 65),Z6358,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),(R Z7845 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4830⟩⟩,⟨⟨⟨Z166,(R Z5288 u117 117),Z166,Z166⟩,⟨(R u7 Z1141 7),(R Z6893 u98 98),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2339,Z3566⟩,⟨⟨(R u71 Z366 71),(R Z5573 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u30 30),Z7242,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2582,Z3823⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1831,(R Z7592 u28 28),Z1831,Z1831⟩,(R u57 Z2941 57),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6550 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2053 u56 56),Z3333,(R Z4879 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5111 u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R Z6760 u108 108),Z980,Z980⟩,(R u121 Z2119 121),Z3413⟩,⟨⟨(R Z269 u14 14),(R Z5350 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1196,(R Z6996 u28 28),Z1196,Z1196⟩,(R u126 (R u78 Z2393 78) 126),Z3641⟩,⟨⟨(R Z462 u14 14),Z5657,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1590 91),(R Z7345 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u99 Z2658 99),Z3879⟩,⟨⟨(R u7 Z710 7),(R (R Z5854 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1899,(R Z7701 u108 108),Z1899,Z1899⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5173 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1072 u117 117),(R Z6808 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2187 u98 98),Z3470⟩,⟨⟨(R u7 Z314 7),(R Z5380 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7078 u80 80) u108 108),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u127 (R u107 Z2446 107) 127),Z3725⟩,⟨⟨(R u107 Z526 107),Z5709,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R (R Z2718 u84 84) u120 120),(R Z4271 u90 90)⟩,⟨⟨Z777,Z6030,Z777,Z777⟩,⟨Z1965,(R Z7775 u98 98),Z1965,Z1965⟩,(R u62 Z3191 62),Z4778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5244 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,Z6876,Z1118,Z1118⟩,Z2262,Z3524⟩,⟨⟨(R u7 Z336 7),Z5519,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z7169 u108 108),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u57 Z2509 57),Z3775⟩,⟨⟨(R Z572 u28 28),Z5762,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1735,Z7520,Z1735,Z1735⟩,Z2825,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),Z6382,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u99 (R u71 Z2010 71) 99),(R u127 (R u126 Z3293 126) 127),Z4843⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5293,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1148 7),Z6898,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2347 u125 125),Z3591⟩,⟨⟨Z387,(R (R Z5584 u56 56) u120 120),Z387,Z387⟩,⟨Z1487,(R Z7255 u28 28),Z1487,Z1487⟩,Z2599,Z3833⟩,⟨⟨(R u78 Z629 78),(R Z5819 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1835,(R Z7596 u28 28),Z1835,Z1835⟩,(R u57 Z2945 57),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6622 u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2057,Z3353,(R Z4885 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5131 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R Z6780 u80 80),Z989,Z989⟩,(R u121 Z2128 121),Z3422⟩,⟨⟨Z289,(R Z5361 u90 90),Z289,Z289⟩,⟨(R Z1207 u56 56),Z7042,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2426 u43 43) u63 63),Z3670⟩,⟨⟨(R u78 Z477 78),(R (R Z5669 u56 56) u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u127 Z1595 127),(R Z7398 u80 80),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2674,(R Z4035 u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z5866 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1923 u117 117),(R Z7729 u108 108),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3079,(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5181 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z6829 u28 28),Z1076,Z1076⟩,(R u107 (R u99 Z2230 99) 107),Z3475⟩,⟨⟨(R u71 Z318 71),(R Z5397 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7096,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2463,Z3735⟩,⟨⟨Z547,Z5715,Z547,Z547⟩,⟨(R u1 Z1666 1),(R (R Z7467 u80 80) u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2743,(R Z4296 u90 90)⟩,⟨⟨Z783,Z6162,Z783,Z783⟩,⟨(R Z1973 u98 98),(R (R Z7808 u98 98) u108 108),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u126 Z3202 126),(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5261,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),Z6885,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2316,Z3545⟩,⟨⟨(R u7 Z340 7),Z5544,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1426 91),(R (R Z7194 u80 80) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2541 121),Z3782⟩,⟨⟨Z586,Z5768,Z586,Z586⟩,⟨(R u99 Z1797 99),(R Z7568 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u127 Z2868 127),Z4485⟩,⟨⟨Z869,Z6442,Z869,Z869⟩,(R u71 Z2018 71),(R u126 Z3306 126),Z4857⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z5300 u56 56) u120 120),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1163 71),Z6926,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2356 62),Z3606⟩,⟨⟨(R u65 Z418 65),(R Z5628 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7270 u98 98),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2612 u98 98),Z3861⟩,⟨⟨Z641,(R (R Z5825 u56 56) u120 120),Z641,Z641⟩,⟨(R u99 Z1850 99),Z7638,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u121 Z2951 121),(R Z4636 u117 117)⟩,⟨⟨Z940,Z6710,Z940,Z940⟩,Z2074,Z3372,(R (R Z4891 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5146 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z6791 u80 80),Z1032,Z1032⟩,Z2157,Z3428⟩,⟨⟨Z296,(R (R (R Z5370 u56 56) u90 90) u120 120),Z296,Z296⟩,⟨(R (R Z1230 u84 84) u120 120),Z7051,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u107 Z2434 107),Z3691⟩,⟨⟨(R Z490 u90 90),(R Z5689 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1614,(R Z7418 u80 80),Z1614,Z1614⟩,Z2682,(R Z4172 u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z5970 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1931,(R (R Z7743 u28 28) u98 98),Z1931,Z1931⟩,(R (R Z3097 u28 28) u64 64),(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5197 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z6838,Z1088,Z1088⟩,Z2254,Z3501⟩,⟨⟨(R u71 Z325 71),(R Z5401 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1369 91),Z7119,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2482,Z3750⟩,⟨⟨Z553,(R (R Z5735 u56 56) u120 120),Z553,Z553⟩,⟨(R u65 Z1703 65),(R Z7488 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2780 62),Z4383⟩,⟨⟨(R u1 Z823 1),Z6286,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,(R (R Z7814 u98 98) u108 108),Z1977,Z1977⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126),Z4819⟩⟩,⟨⟨⟨Z162,Z5272,Z162,Z162⟩,⟨(R u7 Z1132 7),Z6889,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2321,Z3550⟩,⟨⟨(R u7 Z344 7),(R Z5562 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z7217 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2556 u117 117),Z3805⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5775 u117 117),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7586,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z2936 57),Z4524⟩,⟨⟨Z882,(R Z6494 u28 28),Z882,Z882⟩,(R u71 Z2023 71),Z3322,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5310 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6972 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2377 126),Z3613⟩,⟨⟨(R u65 Z428 65),(R (R Z5640 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1578 u27 27) u63 63),Z7320,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,Z2640,Z3866⟩,⟨⟨(R u78 Z687 78),(R (R Z5835 u56 56) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z7674 u108 108),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u121 Z2962 121),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u91 Z958 91),(R Z6733 u80 80),(R u91 Z958 91),(R u91 Z958 91)⟩,(R Z2080 u120 120),Z3380,(R (R Z4901 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R Z6744 u108 108),Z974,Z974⟩,(R u121 (R u107 Z2112 107) 121),Z3388⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,Z6990,Z1184,Z1184⟩,(R u126 Z2388 126),Z3633⟩,⟨⟨Z450,Z5653,Z450,Z450⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z7335 u98 98),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,(R u99 Z2651 99),Z3876⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1894,(R (R Z7693 u28 28) u108 108),Z1894,Z1894⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5165 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z6804,Z1054,Z1054⟩,(R (R Z2183 u98 98) u108 108),Z3443⟩,⟨⟨(R u7 Z309 7),(R Z5377 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),(R (R Z7074 u80 80) u98 98),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u127 Z2441 127),Z3712⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5699 u56 56) u120 120),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1650,(R (R Z7440 u80 80) u108 108),Z1650,Z1650⟩,(R (R Z2714 u84 84) u120 120),Z4212⟩,⟨⟨(R u71 Z749 71),(R Z5998 u98 98),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1953,(R Z7766 u28 28),Z1953,Z1953⟩,(R u62 (R u57 Z3130 57) 62),Z4771⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5206 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z6859 u98 98) u108 108),Z1108,Z1108⟩,Z2259,Z3512⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1378 91),Z7144,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2505 u80 80) u108 108),Z3759⟩,⟨⟨Z564,(R Z5748 u117 117),Z564,Z564⟩,⟨Z1726,Z7510,Z1726,Z1726⟩,(R u126 Z2815 126),(R Z4408 u117 117)⟩,⟨⟨(R u65 Z849 65),Z6359,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z7848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z4835 u56 56) u120 120)⟩⟩,⟨⟨⟨Z180,(R (R Z5289 u56 56) u120 120),Z180,Z180⟩,⟨(R u7 Z1143 7),Z6895,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2342 u125 125),Z3568⟩,⟨⟨(R u71 Z367 71),(R (R Z5574 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1470 u30 30),(R Z7244 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2585,Z3824⟩,⟨⟨(R Z621 u14 14),(R Z5784 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1832,(R (R Z7593 u28 28) u108 108),Z1832,Z1832⟩,(R u57 Z2942 57),Z4565⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6562 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2054 u56 56),Z3337,(R (R Z4880 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,Z6762,Z982,Z982⟩,(R u121 (R u107 Z2121 107) 121),Z3415⟩,⟨⟨Z270,(R Z5353 u90 90),Z270,Z270⟩,⟨Z1203,(R Z6999 u28 28),Z1203,Z1203⟩,(R u126 (R u78 Z2394 78) 126),Z3661⟩,⟨⟨(R u78 Z467 78),(R (R Z5660 u56 56) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1591 91),Z7347,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2666,Z3881⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1919,Z7718,Z1919,Z1919⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5175 u56 56) u84 84) u120 120),Z35,Z35⟩,⟨(R Z1073 u117 117),(R Z6814 u108 108),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R (R Z2188 u98 98) u108 108),Z3471⟩,⟨⟨(R u7 Z315 7),(R Z5390 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),(R Z7081 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2454,Z3729⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5710,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z7453 u80 80) u98 98),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2735,(R Z4275 u90 90)⟩,⟨⟨(R Z779 u14 14),Z6046,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1966,(R Z7787 u108 108),Z1966,Z1966⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4781 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5245,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R Z6879 u108 108),Z1121,Z1121⟩,(R Z2264 u43 43),Z3525⟩,⟨⟨(R u7 Z337 7),(R (R Z5529 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7176,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u57 Z2512 57),Z3776⟩,⟨⟨Z574,(R Z5764 u117 117),Z574,Z574⟩,⟨Z1736,Z7521,Z1736,Z1736⟩,(R (R Z2847 u56 56) u63 63),Z4464⟩,⟨⟨(R u65 Z856 65),Z6394,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2012 71),(R u127 (R u126 Z3294 126) 127),(R (R Z4846 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5294 u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z1149 7),Z6899,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2348,Z3593⟩,⟨⟨(R u1 Z389 1),(R (R Z5595 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,(R Z7257 u98 98),Z1490,Z1490⟩,(R Z2607 u98 98),Z3854⟩,⟨⟨(R u78 Z631 78),(R (R Z5820 u56 56) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1836,(R Z7623 u108 108),Z1836,Z1836⟩,(R u57 Z2946 57),Z4624⟩,⟨⟨Z917,Z6666,Z917,Z917⟩,Z2061,Z3355,(R (R Z4886 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z995 u28 28),(R Z6782 u80 80),(R Z995 u28 28),(R Z995 u28 28)⟩,Z2140,Z3424⟩,⟨⟨(R u78 Z290 78),(R Z5363 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1210,(R Z7043 u28 28),Z1210,Z1210⟩,(R (R Z2427 u43 43) u63 63),Z3675⟩,⟨⟨(R u78 Z479 78),Z5670,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z7400 u80 80),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,Z2675,(R Z4036 u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z7732,Z1924,Z1924⟩,(R Z3092 u64 64),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z6831 u98 98),Z1077,Z1077⟩,(R u107 (R u99 Z2233 99) 107),Z3489⟩,⟨⟨(R u71 Z320 71),(R Z5398 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1312 u28 28),(R Z7097 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2472,Z3738⟩,⟨⟨Z548,Z5725,Z548,Z548⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z7475 u80 80) u108 108),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2744,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨Z811,Z6178,Z811,Z811⟩,⟨Z1974,(R Z7810 u98 98),Z1974,Z1974⟩,(R u126 Z3204 126),(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5265 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z6886 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2318,Z3546⟩,⟨⟨(R u7 Z341 7),(R Z5547 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1427 91),(R Z7197 u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2542 121),Z3789⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5769,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z7572,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R u127 Z2869 127),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨Z875,Z6470,Z875,Z875⟩,(R u71 Z2019 71),Z3318,Z4861⟩⟩,⟨⟨⟨Z194,Z5301,Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z6940 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2360 62),Z3609⟩,⟨⟨(R u65 Z421 65),(R (R Z5629 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7288 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2613,Z3862⟩,⟨⟨Z651,(R (R Z5829 u56 56) u120 120),Z651,Z651⟩,⟨(R u99 Z1851 99),Z7641,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u121 Z2952 121),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨(R Z942 u27 27),Z6713,(R Z942 u27 27),(R Z942 u27 27)⟩,(R Z2077 u120 120),Z3373,(R (R Z4895 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5149 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z6793,Z1044,Z1044⟩,Z2159,Z3430⟩,⟨⟨(R u7 Z304 7),(R Z5371 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7057,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u127 Z2437 127),Z3694⟩,⟨⟨Z493,(R (R Z5690 u56 56) u120 120),Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7424 u28 28) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2686,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u71 Z742 71),Z5974,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1935,(R (R Z7746 u28 28) u98 98),Z1935,Z1935⟩,(R (R Z3118 u108 108) u123 123),(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5201 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),(R (R Z6844 u28 28) u108 108),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2255,Z3503⟩,⟨⟨(R u71 Z326 71),(R (R Z5404 u90 90) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1370 91),(R (R Z7133 u28 28) u108 108),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2488,Z3752⟩,⟨⟨Z555,Z5736,Z555,Z555⟩,⟨(R u65 Z1704 65),Z7490,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2781 62),Z4391⟩,⟨⟨(R u65 Z840 65),(R Z6294 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z7836,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z3247 127),(R Z4822 u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5273 u117 117),Z163,Z163⟩,⟨(R u7 Z1135 7),Z6890,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2332,Z3551⟩,⟨⟨(R u71 Z361 71),(R (R Z5563 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z7227,Z1447,Z1447⟩,Z2560,Z3806⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5776 u56 56) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1818,(R Z7588 u28 28),Z1818,Z1818⟩,(R u57 Z2938 57),Z4528⟩,⟨⟨Z887,(R Z6502 u98 98),Z887,Z887⟩,Z2030,Z3323,(R (R Z4865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5330 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z6976,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2380 126),Z3615⟩,⟨⟨(R u65 Z430 65),(R (R Z5644 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z7322 u28 28),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R u99 Z2642 99),Z3868⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z5839 u117 117),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1871,Z7676,Z1871,Z1871⟩,(R u121 Z2963 121),Z4665⟩,⟨⟨(R u91 Z961 91),Z6734,(R u91 Z961 91),(R u91 Z961 91)⟩,(R Z2081 u120 120),Z3382,(R Z5066 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5086 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R Z6749 u80 80),Z976,Z976⟩,(R u121 Z2115 121),Z3390⟩,⟨⟨Z247,(R Z5344 u90 90),Z247,Z247⟩,⟨Z1187,(R (R Z6993 u28 28) u98 98),Z1187,Z1187⟩,(R u126 (R u78 Z2390 78) 126),Z3635⟩,⟨⟨Z456,Z5655,Z456,Z456⟩,⟨(R u127 Z1588 127),Z7337,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2652,Z3877⟩,⟨⟨Z705,(R Z5848 u117 117),Z705,Z705⟩,⟨Z1895,(R Z7695 u28 28),Z1895,Z1895⟩,(R u62 (R u57 Z2972 57) 62),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z6805,Z1060,Z1060⟩,(R Z2185 u108 108),Z3445⟩,⟨⟨(R u7 Z310 7),(R (R Z5378 u90 90) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7076 u80 80),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u127 Z2443 127),Z3713⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7442 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),Z6010,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1954,(R Z7768 u28 28),Z1954,Z1954⟩,(R u62 (R u57 Z3131 57) 62),Z4776⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5231 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z6861 u98 98),Z1112,Z1112⟩,Z2260,Z3519⟩,⟨⟨Z334,(R (R (R Z5415 u56 56) u90 90) u120 120),Z334,Z334⟩,⟨(R u91 Z1379 91),Z7158,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2506 u80 80) u108 108),Z3762⟩,⟨⟨(R Z569 u28 28),(R (R Z5750 u56 56) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1729,(R Z7512 u28 28),Z1729,Z1729⟩,(R u126 Z2816 126),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u65 Z851 65),(R Z6362 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R Z7850 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z4839⟩⟩,⟨⟨⟨Z182,Z5290,Z182,Z182⟩,⟨(R u7 Z1145 7),Z6896,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2344 u125 125),Z3570⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1472 u30 30),Z7246,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2586,Z3825⟩,⟨⟨Z625,(R (R Z5786 u56 56) u120 120),Z625,Z625⟩,⟨Z1833,(R Z7594 u28 28),Z1833,Z1833⟩,(R u57 Z2943 57),Z4567⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6594,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2055 u56 56),Z3351,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z6767,Z983,Z983⟩,(R u121 (R u107 Z2123 107) 121),Z3417⟩,⟨⟨(R u78 Z287 78),(R Z5356 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1205 u56 56),(R Z7023 u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2401,Z3663⟩,⟨⟨Z470,Z5665,Z470,Z470⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z7349 u108 108),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,Z2668,Z4007⟩,⟨⟨(R u7 Z714 7),(R (R Z5860 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u117 117),(R Z7723 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3020 57),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5176 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),Z6816,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u107 (R u99 Z2226 99) 107),Z3472⟩,⟨⟨(R u7 Z316 7),(R (R Z5393 u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z7082,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2459,Z3732⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5713 u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z7457 u80 80) u108 108),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2740,(R Z4283 u90 90)⟩,⟨⟨(R Z780 u14 14),Z6058,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1971 u98 98),(R Z7793 u108 108),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u126 Z3200 126),Z4782⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5255 u56 56) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1123 u94 94),Z6883,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2295,Z3528⟩,⟨⟨(R u7 Z338 7),(R Z5538 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u91 Z1392 91) u123 123),Z7182,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u57 Z2518 57),Z3778⟩,⟨⟨Z575,(R (R Z5765 u56 56) u120 120),Z575,Z575⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z7529 u28 28),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R (R Z2849 u56 56) u63 63),Z4469⟩,⟨⟨Z859,Z6406,Z859,Z859⟩,(R u71 Z2013 71),(R u126 Z3302 126),Z4847⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5295 u56 56) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),Z6900,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2351 62),Z3595⟩,⟨⟨(R u1 Z392 1),Z5611,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7261 u108 108),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2610 u98 98),Z3859⟩,⟨⟨(R u78 Z632 78),Z5821,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1837,(R Z7628 u108 108),Z1837,Z1837⟩,(R u57 Z2947 57),Z4627⟩,⟨⟨Z924,Z6682,Z924,Z924⟩,Z2067,Z3357,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5141 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z996 u28 28),(R (R Z6783 u28 28) u80 80),(R Z996 u28 28),(R Z996 u28 28)⟩,Z2149,Z3425⟩,⟨⟨(R u78 Z291 78),(R Z5366 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1222,Z7044,Z1222,Z1222⟩,(R u107 Z2428 107),Z3689⟩,⟨⟨Z481,(R (R Z5684 u56 56) u120 120),Z481,Z481⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z7412 u80 80),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,Z2680,(R Z4161 u84 84)⟩,⟨⟨(R u7 Z722 7),Z5947,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,(R Z7735 u28 28),Z1925,Z1925⟩,(R (R Z3093 u28 28) u64 64),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z6835 u108 108),Z1079,Z1079⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3498⟩,⟨⟨(R u71 Z321 71),(R (R Z5399 u90 90) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7108 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2477 u64 64),Z3739⟩,⟨⟨Z550,(R (R Z5729 u56 56) u120 120),Z550,Z550⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z7479 u80 80) u108 108),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2772,(R Z4308 u90 90)⟩,⟨⟨(R u1 Z814 1),Z6226,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1975 u98 98),(R Z7811 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u126 Z3205 126),(R (R (R Z4796 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z141,Z5266,Z141,Z141⟩,⟨(R Z1128 u94 94),Z6887,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2319,Z3547⟩,⟨⟨(R u7 Z342 7),(R (R Z5548 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1430 91),(R (R Z7198 u80 80) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2547 121),Z3801⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5771 u56 56) u120 120),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z7578 u28 28),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R (R Z2874 u117 117) u120 120),Z4515⟩,⟨⟨Z877,Z6486,Z877,Z877⟩,(R u99 (R u71 Z2021 71) 99),Z3319,Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z6957,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2362 62),Z3610⟩,⟨⟨(R u65 Z422 65),(R (R Z5635 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z7295 u80 80),Z1553,Z1553⟩,Z2620,Z3863⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u99 Z1854 99),(R Z7650 u28 28),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u121 Z2953 121),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R Z943 u27 27),(R Z6721 u28 28),(R Z943 u27 27),(R Z943 u27 27)⟩,Z2078,Z3375,(R (R (R Z4898 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5150 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z6795,Z1046,Z1046⟩,Z2160,Z3433⟩,⟨⟨(R u7 Z305 7),(R Z5374 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7071 u80 80),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u107 Z2438 107),Z3696⟩,⟨⟨(R Z514 u27 27),Z5691,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7429 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2695,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z745 71),Z5978,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1937,(R Z7754 u28 28),Z1937,Z1937⟩,(R (R Z3120 u108 108) u123 123),(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5202 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1101 u30 30),(R Z6846 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2256,Z3505⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1372 91),(R Z7135 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2501 u108 108),Z3754⟩,⟨⟨Z557,(R (R Z5740 u56 56) u120 120),Z557,Z557⟩,⟨Z1717,(R Z7491 u28 28),Z1717,Z1717⟩,(R u62 Z2789 62),Z4392⟩,⟨⟨(R u65 Z843 65),(R Z6307 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R Z7839 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z3257 127),(R (R Z4823 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z5274 u56 56) u120 120),Z164,Z164⟩,⟨(R u7 Z1137 7),(R Z6891 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2334,Z3563⟩,⟨⟨(R u71 Z363 71),(R (R Z5569 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,Z7232,Z1461,Z1461⟩,Z2576,Z3818⟩,⟨⟨Z599,Z5777,Z599,Z599⟩,⟨Z1829,(R (R Z7589 u28 28) u98 98),Z1829,Z1829⟩,(R u57 Z2939 57),Z4536⟩,⟨⟨Z897,Z6514,Z897,Z897⟩,Z2041,Z3326,Z4866⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5332 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z6980,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2382 126),Z3616⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1580 91),Z7326,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u99 Z2645 99),Z3873⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z5840 u56 56) u120 120),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1879,(R Z7684 u108 108),Z1879,Z1879⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4667⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6735,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2082 u120 120),Z3384,(R Z5067 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5108 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z977,(R Z6754 u28 28),Z977,Z977⟩,(R u121 Z2117 121),Z3412⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1193,(R Z6995 u28 28),Z1193,Z1193⟩,(R u126 Z2391 126),Z3637⟩,⟨⟨Z460,Z5656,Z460,Z460⟩,⟨(R u127 Z1589 127),Z7338,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u99 Z2655 99),Z3878⟩,⟨⟨(R u7 Z707 7),(R (R Z5850 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,(R Z7697 u98 98),Z1897,Z1897⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5172 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z6807,Z1070,Z1070⟩,(R (R Z2186 u98 98) u108 108),Z3469⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7077 u80 80),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u127 (R u107 Z2444 107) 127),Z3715⟩,⟨⟨(R u91 Z522 91),(R (R Z5705 u56 56) u120 120),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1654 u94 94),(R (R Z7447 u28 28) u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2717 u84 84) u120 120),Z4248⟩,⟨⟨Z768,Z6022,Z768,Z768⟩,⟨Z1959,(R Z7771 u98 98),Z1959,Z1959⟩,(R u62 Z3181 62),Z4777⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5232 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z6874 u108 108),Z1114,Z1114⟩,Z2261,Z3521⟩,⟨⟨(R u7 Z335 7),(R (R Z5518 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u91 Z1389 91) u123 123),Z7166,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2507,Z3763⟩,⟨⟨(R Z571 u28 28),Z5761,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1734,(R Z7518 u108 108),Z1734,Z1734⟩,(R u126 Z2818 126),Z4416⟩,⟨⟨(R u65 Z853 65),(R Z6370 u98 98),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),(R Z7851 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u126 Z3291 126) 127),Z4842⟩⟩,⟨⟨⟨Z185,Z5292,Z185,Z185⟩,⟨(R u7 Z1146 7),(R Z6897 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2346 u125 125),Z3589⟩,⟨⟨(R Z386 u80 80),(R Z5582 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1484,Z7247,Z1484,Z1484⟩,Z2590,Z3830⟩,⟨⟨(R u78 Z628 78),Z5817,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1834,(R Z7595 u28 28),Z1834,Z1834⟩,(R u57 Z2944 57),(R Z4576 u117 117)⟩,⟨⟨(R Z915 u90 90),(R (R Z6614 u98 98) u108 108),(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2056 u56 56),Z3352,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5125 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,(R Z6779 u80 80),Z986,Z986⟩,(R u121 (R u107 Z2125 107) 121),Z3420⟩,⟨⟨(R u78 Z288 78),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1206 u56 56),(R Z7038 u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2423 u43 43),Z3665⟩,⟨⟨(R u78 Z473 78),Z5666,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u127 Z1594 127),(R Z7360 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2670,Z4019⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1921 u117 117),(R Z7728 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3071,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u117 117),(R Z6819 u28 28),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u107 Z2228 107),Z3473⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7084,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2461,Z3733⟩,⟨⟨Z546,(R (R Z5714 u56 56) u120 120),Z546,Z546⟩,⟨Z1659,(R (R Z7462 u80 80) u98 98),Z1659,Z1659⟩,Z2741,(R Z4291 u90 90)⟩,⟨⟨(R Z782 u14 14),Z6094,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1972 u98 98),Z7796,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u126 Z3201 126),(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5258,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),Z6884,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2310,Z3531⟩,⟨⟨(R u7 Z339 7),(R (R Z5539 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z7192 u28 28) u80 80),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u121 Z2535 121),Z3780⟩,⟨⟨Z580,Z5766,Z580,Z580⟩,⟨(R u107 (R u99 Z1796 99) 107),Z7566,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,(R (R Z2850 u56 56) u63 63),Z4473⟩,⟨⟨Z864,(R Z6410 u28 28),Z864,Z864⟩,(R u99 (R u71 Z2016 71) 99),(R u126 Z3303 126),(R (R Z4856 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z5296,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),Z6920,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2354 62),Z3596⟩,⟨⟨(R u1 Z398 1),(R (R Z5614 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7263,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2611 u98 98),Z3860⟩,⟨⟨(R u78 Z635 78),(R Z5824 u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1838,(R Z7633 u28 28),Z1838,Z1838⟩,(R u57 Z2948 57),Z4632⟩,⟨⟨(R Z938 u27 27),(R Z6694 u108 108),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2069,Z3359,(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z6789 u80 80) u108 108),Z1023,Z1023⟩,Z2151,Z3427⟩,⟨⟨(R u78 Z293 78),(R (R Z5369 u90 90) u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1229 u84 84),(R Z7049 u108 108),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u127 (R u107 Z2433 107) 127),Z3690⟩,⟨⟨(R u78 Z484 78),Z5687,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1606,(R (R Z7413 u28 28) u80 80),Z1606,Z1606⟩,Z2681,(R Z4167 u84 84)⟩,⟨⟨(R u7 Z723 7),Z5954,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1928,(R (R Z7742 u28 28) u98 98),Z1928,Z1928⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z6837,Z1082,Z1082⟩,Z2253,Z3500⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1368 91),(R Z7118 u28 28),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R Z2480 u64 64),Z3741⟩,⟨⟨Z551,(R Z5734 u117 117),Z551,Z551⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z7484 u80 80) u108 108),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u62 Z2777 62),Z4379⟩,⟨⟨(R u1 Z817 1),Z6246,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1976 u98 98),(R (R Z7813 u98 98) u108 108),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u126 Z3207 126),Z4816⟩⟩,⟨⟨⟨Z161,Z5271,Z161,Z161⟩,⟨Z1129,Z6888,Z1129,Z1129⟩,Z2320,Z3548⟩,⟨⟨(R u7 Z343 7),Z5549,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1439,(R Z7200 u80 80),Z1439,Z1439⟩,(R u121 Z2548 121),Z3803⟩,⟨⟨(R Z596 u108 108),Z5772,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z7584 u108 108),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,(R u57 Z2935 57),Z4523⟩,⟨⟨Z879,(R Z6493 u28 28),Z879,Z879⟩,(R u99 (R u71 Z2022 71) 99),Z3321,Z4863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5308 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6961 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2365 62),Z3611⟩,⟨⟨(R u65 Z424 65),Z5636,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1574 u27 27),Z7314,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2637 u35 35),Z3864⟩,⟨⟨(R u78 Z685 78),(R Z5833 u117 117),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1863,(R Z7651 u28 28),Z1863,Z1863⟩,(R u121 Z2961 121),Z4651⟩,⟨⟨(R u91 Z954 91),Z6731,(R u91 Z954 91),(R u91 Z954 91)⟩,(R Z2079 u120 120),Z3376,(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z6796 u28 28),Z1049,Z1049⟩,Z2161,Z3437⟩,⟨⟨(R u7 Z306 7),(R Z5375 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z7072 u28 28) u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u127 (R u107 Z2439 107) 127),Z3708⟩,⟨⟨(R Z515 u43 43),(R (R Z5695 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7430 u80 80) u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2700,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z746 71),Z5986,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1948,(R Z7757 u28 28),Z1948,Z1948⟩,(R (R Z3121 u108 108) u123 123),(R (R (R Z4765 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5204 u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R Z6847 u28 28),Z1103,Z1103⟩,Z2257,Z3506⟩,⟨⟨(R u71 Z331 71),(R Z5406 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1373 91),Z7140,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2502 u80 80) u108 108),Z3756⟩,⟨⟨Z559,(R (R Z5744 u56 56) u120 120),Z559,Z559⟩,⟨Z1723,(R Z7497 u108 108),Z1723,Z1723⟩,(R u62 Z2790 62),Z4399⟩,⟨⟨(R u65 Z845 65),(R Z6342 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z7844 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4824⟩⟩,⟨⟨⟨Z165,Z5285,Z165,Z165⟩,⟨(R u7 Z1139 7),Z6892,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2336,Z3564⟩,⟨⟨(R u71 Z364 71),Z5570,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1464,(R Z7240 u98 98),Z1464,Z1464⟩,Z2581,Z3821⟩,⟨⟨Z615,(R (R Z5780 u56 56) u120 120),Z615,Z615⟩,⟨Z1830,(R Z7591 u28 28),Z1830,Z1830⟩,(R u57 Z2940 57),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨Z909,Z6526,Z909,Z909⟩,Z2052,Z3328,Z4876⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5333 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z6984 u98 98),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 (R u78 Z2384 78) 126),Z3619⟩,⟨⟨Z436,(R Z5648 u117 117),Z436,Z436⟩,⟨(R u127 Z1583 127),Z7332,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2646,Z3874⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5841,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1885,(R (R Z7689 u28 28) u98 98),Z1885,Z1885⟩,(R u62 (R u57 Z2966 57) 62),(R Z4680 u117 117)⟩,⟨⟨Z971,Z6737,Z971,Z971⟩,Z2083,Z3385,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22863 ok22863)
