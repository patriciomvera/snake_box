import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s29916 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9371765728147973521432) (lf 286725) (lf 286725)) (node (lf 1387172460461588500) (lf 1144008871808679980) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 1130525562596212762) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 909817289648668694) (lf 3309863) (lf 3309863))) (node (node (lf 1695883) (lf 14630469684) (lf 1695883) (lf 1695883)) (node (lf 141300197744817) (lf 918834386655871030) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911015) (lf 1103490773108179006) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 828755800930730020) (lf 3440993) (lf 3440993))) (node (node (lf 6510092321) (lf 125358956118106) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453641) (lf 9371981927318366765128) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 738678302235164680) (lf 811091) (lf 811091)) (lf 12214951990)) (node (node (lf 783720904639398026) (lf 1026932871938015272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308438262509879364) (lf 16845832200) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105565) (lf 76971182833676) (lf 2105565) (lf 2105565)) (lf 981896878281670732))) (node (node (node (lf 1597587) (lf 8486421091800106762264) (lf 1597587) (lf 1597587)) (node (lf 1107989974287311026) (lf 954868679756480564) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 53332689952801) (lf 137999447359520) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 891817184522125334) (lf 3424565) (lf 3424565))) (node (node (lf 14161191059) (lf 12214681654) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 109958276907066) (lf 5033730115) (lf 5033730115)) (node (lf 61030211084363) (lf 1103512764146368586) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244397) (lf 882806693175001126) (lf 3244397) (lf 3244397))) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (node (lf 981896882577490058) (lf 1144026463994724428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 765703198936973320) (lf 1728691) (lf 1728691)) (lf 16644137080)) (node (node (lf 103915460059277) (lf 1117018059967332392) (lf 103915460059277) (lf 103915460059277)) (node (lf 1843413) (lf 1130491476795719692) (lf 1843413) (lf 1843413)) (node (lf 140203773386943) (lf 81369229344788) (lf 140203773386943) (lf 140203773386943)) (lf 1035951068658057312))) (node (node (node (lf 13221666949) (lf 475176) (lf 13221666949) (lf 13221666949)) (node (lf 12953559213) (lf 1117004865827602484) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 1130507971215212582) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 7453277323980437848090) (lf 3408193) (lf 3408193))) (node (node (lf 116558434312324) (lf 119859653066816) (lf 116558434312324) (lf 116558434312324)) (node (lf 55530505150531) (lf 1144039658134208570) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315497005) (lf 765693303332175880) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 909828291610361904) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 1144008871808172072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886822541) (lf 9150621008329054142554) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114800375) (lf 882809985133166600) (lf 17114800375) (lf 17114800375)) (lf 105562444922932)) (node (node (lf 12819243183) (lf 7822239236948668891180) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 138001058529300) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 747678907372978196) (lf 3195139) (lf 3195139)) (lf 109961363914776))) (node (node (node (lf 147339658502148) (lf 109962706092076) (lf 147339658502148) (lf 147339658502148)) (node (lf 139650863194286) (lf 1117018059967332404) (lf 139650863194286) (lf 139650863194286)) (node (lf 15369789637) (lf 1103490772168654896) (lf 15369789637) (lf 15369789637)) (node (lf 3490125) (lf 7305703374689027883040) (lf 3490125) (lf 3490125))) (node (node (lf 6107389979) (lf 116561923440716) (lf 6107389979) (lf 6107389979)) (node (lf 7822338331541218279556) (lf 8265060189303468556360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718383) (lf 104457765568520) (lf 17114718383) (lf 17114718383)) (node (lf 10201686040) (lf 909835988728627270) (lf 10201686040) (lf 10201686040))) (node (node (lf 1035923583015338118) (lf 112155286781992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 184724396580936) (lf 81371712356360) (lf 184724396580936) (lf 184724396580936)) (node (lf 2056315) (lf 6124985642184786214924) (lf 2056315) (lf 2056315)) (lf 9329000506)) (node (node (lf 12953460909) (lf 8486457131592242069548) (lf 12953460909) (lf 12953460909)) (node (lf 1810525) (lf 16844980246) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 999880487445594132) (lf 3178765) (lf 3178765)) (lf 1026904284635398168)))) (node (node (node (node (lf 1106053) (lf 7379562404179991855128) (lf 1106053) (lf 1106053)) (node (lf 65425170161687) (lf 1035927976698888244) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025195727) (lf 1103473178908606496) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 909818389160312854) (lf 3244331) (lf 3244331))) (node (node (lf 927837190414745734) (lf 868404) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 106115557105825) (lf 9150593966940080570422) (lf 106115557105825) (lf 106115557105825)) (node (lf 127008828350631) (lf 138001460625470) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 7453277329477995986980) (lf 3375461) (lf 3375461))) (node (node (lf 123708011454609) (lf 139652607492186) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646791) (lf 8412670172889455689804) (lf 1646791) (lf 1646791)) (node (lf 2023669) (lf 855771894291628040) (lf 2023669) (lf 2023669)) (lf 13422911560)) (node (node (lf 1417261) (lf 1008922871206674472) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509764628) (lf 134703462531080) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007229) (lf 828753600296828940) (lf 2007229) (lf 2007229)) (lf 112159515033676))) (node (node (node (lf 1409359877) (lf 9371900836136794882072) (lf 1409359877) (lf 1409359877)) (node (lf 106115288719513) (lf 105560230330420) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457250336) (lf 134702523777060) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 107757508788246) (lf 3359031) (lf 3359031))) (node (node (lf 1220629) (lf 13422362682) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 1026932871938015290) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801067) (lf 666609712007053320) (lf 61030076801067) (lf 61030076801067)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 94561490010152) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 9150593983432754987092) (lf 44535388921869) (lf 44535388921869)) (node (lf 958549) (lf 792726996127137800) (lf 958549) (lf 958549)) (lf 116557292929064)) (node (node (lf 103915728511117) (lf 819749693805723692) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843401) (lf 1130507969470382092) (lf 1843401) (lf 1843401)) (node (lf 9445881521099197104318) (lf 6493974571253223391252) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1144037459715145824))) (node (node (node (lf 1630343) (lf 14227767336) (lf 1630343) (lf 1630343)) (node (lf 69823350956091) (lf 1026937269984591924) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 134701315129382) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 12885770304) (lf 1253401) (lf 1253401)) (node (lf 55531042086981) (lf 1144050653250650170) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941677) (lf 882786895388639240) (lf 1941677) (lf 1941677)) (node (lf 3441021) (lf 882802289357127728) (lf 3441021) (lf 3441021))) (node (node (lf 125355869642914) (lf 109955995041832) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472097464460) (lf 1026943867457142880) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2089207) (lf 999903577189629960) (lf 2089207) (lf 2089207)) (lf 126452897726516)) (node (node (lf 16040452267) (lf 1026915279751823404) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278171) (lf 134700912082966) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 891813891221798932) (lf 3293443) (lf 3293443)) (lf 123155503644696))) (node (node (node (lf 112711552868493) (lf 123156845821996) (lf 112711552868493) (lf 112711552868493)) (node (lf 35738356162593) (lf 136347495776308) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369543845) (lf 138000521101360) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 891813892027105312) (lf 3342673) (lf 3342673))) (node (node (lf 270363) (lf 126457528238156) (lf 270363) (lf 270363)) (node (lf 8412670172896167501956) (lf 9371864833728054919240) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2105583) (lf 5368889352) (lf 2105583) (lf 2105583)) (node (lf 1008889888475185176) (lf 111063023091786) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 22542605918217) (lf 7114014760) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745107) (lf 16441851912) (lf 1745107) (lf 1745107)) (node (lf 1007675) (lf 7231790286609372577804) (lf 1007675) (lf 1007675)) (lf 954868683447631936)) (node (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 1130491477735243802) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 84667764260886) (lf 3326221) (lf 3326221)) (lf 774702702281457688)))) (node (node (node (node (lf 1597573) (lf 9371810764144247308312) (lf 1597573) (lf 1597573)) (node (lf 11437512780695877238806) (lf 112155286782004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862863) (lf 101165808181280) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457325) (lf 93463857414166) (lf 3457325) (lf 3457325))) (node (node (lf 96767761850508) (lf 105565330604086) (lf 96767761850508) (lf 96767761850508)) (node (lf 7121298999747529801888) (lf 9371981917422762115126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16711999717) (lf 134703328395332) (lf 16711999717) (lf 16711999717)) (node (lf 3506533) (lf 101166076264484) (lf 3506533) (lf 3506533))) (node (node (lf 123158188531856) (lf 136354475212896) (lf 123158188531856) (lf 123158188531856)) (node (lf 1486237360156401730) (lf 9150566957436944203852) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2056439) (lf 87966299193352) (lf 2056439) (lf 2056439)) (lf 14228217940)) (node (node (lf 59926403964965) (lf 1144030862041055272) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295802005) (lf 16442327048) (lf 14295802005) (lf 14295802005)) (node (lf 9445858999802391134396) (lf 891813890684928012) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 1035944471856726100))) (node (node (node (lf 2483134469) (lf 9371954879332323426328) (lf 2483134469) (lf 2483134469)) (node (lf 1116998273120780440) (lf 1026930672914726964) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321377) (lf 1103492970386636836) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 6272613645666841002010) (lf 3522871) (lf 3522871))) (node (node (lf 10182981044251920580612) (lf 15033172026) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 1144026463994478650) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261412394) (lf 792710503452475400) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375481) (lf 909818389563260966) (lf 3375481) (lf 3375481))) (node (node (lf 8338730055520019054755) (lf 918828887084204072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 9372062998708729348180) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 891809487940616200) (lf 2007253) (lf 2007253)) (lf 136348502523944)) (node (node (lf 6936768500368374268044) (lf 981879282806980652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646745) (lf 134699570298892) (lf 1646745) (lf 1646745)) (node (lf 17249067201) (lf 6125057704176870785044) (lf 17249067201) (lf 17249067201)) (lf 136348770959466))) (node (node (node (lf 1188989886728839172) (lf 15435874344) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 8523341883) (lf 1008926169741606964) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 138001058709546) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227975) (lf 7231862355198526914592) (lf 3227975) (lf 3227975))) (node (node (lf 18143619751945) (lf 116561655005256) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840311491) (lf 8412724209487914467392) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 999880487445102600) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 882809992917844030) (lf 3359103) (lf 3359103))) (node (node (lf 125355869642884) (lf 125351036878888) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 1117015860944126048) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 111056043720712) (lf 2023607) (lf 2023607)) (lf 1008906381149601846)) (node (node (lf 1450033) (lf 7527172396562072010796) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 138000118136854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 7305793440084505690132) (lf 3514795) (lf 3514795)) (lf 136349643374616))) (node (node (node (lf 7527046280383705464964) (lf 136350985551916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 175926222913568) (lf 1008906378532044854) (lf 175926222913568) (lf 175926222913568)) (node (lf 65427854647335) (lf 134703463465030) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 882793493264105504) (lf 3473749) (lf 3473749))) (node (node (lf 221207) (lf 119860995244116) (lf 221207) (lf 221207)) (node (lf 1468229558448218178) (lf 8412697192288196706376) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 140753462198448) (lf 747682203089190920) (lf 140753462198448) (lf 140753462198448)) (node (lf 1116976279532273688) (lf 882809985938522174) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 1333091880732508168) (lf 1026926274868150312) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1794259) (lf 137999446966280) (lf 1794259) (lf 1794259)) (node (lf 893021) (lf 8191020978444014092300) (lf 893021) (lf 893021)) (lf 1116998270033264704)) (node (node (lf 3959873587) (lf 1008900881645305900) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 1130500273828397082) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 909815090625380374) (lf 3277079) (lf 3277079)) (lf 900803493190074392)))) (node (node (node (node (lf 1204363) (lf 900803495471939608) (lf 1204363) (lf 1204363)) (node (lf 135802102669479) (lf 7114014772) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587343) (lf 1103489671583268896) (lf 17114587343) (lf 17114587343)) (node (lf 3309873) (lf 107764488110102) (lf 3309873) (lf 3309873))) (node (node (lf 5570207763) (lf 119858981978166) (lf 5570207763) (lf 5570207763)) (node (lf 9445602264933327044768) (lf 1026926274868150330) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2040037) (lf 1130525565549002822) (lf 2040037) (lf 2040037)) (node (lf 3359083) (lf 7231889380094826070054) (lf 3359083) (lf 3359083))) (node (node (lf 2885984291) (lf 136354743648356) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 9371972922318135263308) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 765702099425329160) (lf 2056403) (lf 2056403)) (lf 15301927012)) (node (node (lf 97318390292645) (lf 1144034160575987752) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827015) (lf 1103463281961631756) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902529086) (lf 792714901499068436) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1008926172627337306))) (node (node (node (lf 10000375941) (lf 1143997876692402200) (lf 10000375941) (lf 10000375941)) (node (lf 11585104751532957909034) (lf 981896874993221684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1103478676869480486) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7453223280784909303834) (lf 3506491) (lf 3506491))) (node (node (lf 954846693886673028) (lf 16643981370) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1613893) (lf 1035947767908483130) (lf 1613893) (lf 1613893)) (node (lf 7315742797) (lf 81365337014280) (lf 7315742797) (lf 7315742797)) (node (lf 3473785) (lf 882798990822244394) (lf 3473785) (lf 3473785))) (node (node (lf 55528357437477) (lf 1026915279751708712) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886871749) (lf 9371954915616207143002) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 108863999754248) (lf 8121147447) (lf 8121147447)) (lf 1035922481355735084)) (node (node (lf 8707709974640019669132) (lf 94565113954348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295834777) (lf 1130488178797658132) (lf 14295834777) (lf 14295834777)) (node (lf 2105537) (lf 738671708118220820) (lf 2105537) (lf 2105537)) (lf 10200973336))) (node (node (node (lf 1400971) (lf 11543150636) (lf 1400971) (lf 1400971)) (node (lf 140200686117039) (lf 1144034160575987764) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134604257418382426148) (lf 134701583564842) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457353) (lf 7305658338692754096160) (lf 3457353) (lf 3457353))) (node (node (lf 12416393365) (lf 126457259802696) (lf 12416393365) (lf 12416393365)) (node (lf 117111747289221) (lf 1144019866924957760) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718439) (lf 90162369576968) (lf 17114718439) (lf 17114718439)) (node (lf 3473791) (lf 891820490707484740) (lf 3473791) (lf 3473791))) (node (node (lf 1324114368224616482) (lf 1026920777309929512) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 16040845519) (lf 1144050653250650218) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 666609712141336588) (lf 206716307161204) (lf 206716307161204)) (lf 112159246352442)) (node (node (lf 167130062790696) (lf 8412634126500250615852) (lf 167130062790696) (lf 167130062790696)) (node (lf 9224371956933029675162) (lf 138001460477974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 891794095449096212) (lf 3211529) (lf 3211529)) (lf 819738698689347608))) (node (node (node (lf 1187975) (lf 12885426228) (lf 1187975) (lf 1187975)) (node (lf 106115691389105) (lf 864791191127326774) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007367) (lf 16443179088) (lf 15504007367) (lf 15504007367)) (node (lf 3391835) (lf 6272640672762163413028) (lf 3391835) (lf 3391835))) (node (node (lf 778263) (lf 14227947604) (lf 778263) (lf 778263)) (node (lf 8486430125394151096454) (lf 8486511190180933402696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974899) (lf 891797393312530440) (lf 974899) (lf 974899)) (node (lf 11543830572) (lf 999906875724660804) (lf 11543830572) (lf 11543830572))) (node (node (lf 1342104577746755618) (lf 1026930672914726952) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14698569875) (lf 137999849668616) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 792710503452557324) (lf 2056413) (lf 2056413)) (lf 1026930675263766600)) (node (node (lf 29140480991253) (lf 9150611975841031946284) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305037) (lf 1103490770692259866) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 792723697592205334) (lf 3195173) (lf 3195173)) (lf 83569997676568))))) (node (node (node (node (node (lf 548869) (lf 864774695634288664) (lf 548869) (lf 548869)) (node (lf 1499191) (lf 9372062976718496792620) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 1130534358689366042) (lf 6510338139) (lf 6510338139)) (node (lf 3457321) (lf 90165322481686) (lf 3457321) (lf 3457321))) (node (node (lf 1433735) (lf 15033172020) (lf 1433735) (lf 1433735)) (node (lf 141300197744801) (lf 9150503894947532996662) (lf 141300197744801) (lf 141300197744801)) (node (lf 16577781959) (lf 1130512370872401982) (lf 16577781959) (lf 16577781959)) (node (lf 3490145) (lf 7010528450110397169700) (lf 3490145) (lf 3490145))) (node (node (lf 53330676293657) (lf 126458467762266) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 1117002666804592712) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 747685501624123400) (lf 811059) (lf 811059)) (lf 1138746)) (node (node (lf 95669055742090) (lf 112157300195368) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544308438262509879316) (lf 134702925594632) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105533) (lf 7453178237092054122508) (lf 2105533) (lf 2105533)) (lf 1008918476045942860))) (node (node (node (lf 1597603) (lf 918817893981454360) (lf 1597603) (lf 1597603)) (node (lf 1107986675685277862) (lf 981890277923356724) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555735073) (lf 1103473179177041956) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473717) (lf 909831583300042774) (lf 3473717) (lf 3473717))) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (node (lf 5570601027) (lf 1117002666804314170) (lf 5570601027) (lf 5570601027)) (node (lf 61030211084331) (lf 134705073340496) (lf 61030211084331) (lf 61030211084331)) (node (lf 3162479) (lf 891813892429758502) (lf 3162479) (lf 3162479))) (node (node (lf 12013838499) (lf 16643981418) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 9372062994310682837068) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056518695862450) (lf 101166210138120) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 17046790270)) (node (node (lf 103915728511141) (lf 1144039658134208552) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745097) (lf 1103472078054785036) (lf 1745097) (lf 1745097)) (node (lf 9445881521099734106334) (lf 999880487445118996) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 123154362876000))) (node (node (node (lf 13221798021) (lf 12885426216) (lf 13221798021) (lf 13221798021)) (node (lf 12886450348) (lf 1144026463994478644) (lf 12886450348) (lf 12886450348)) (node (lf 15504023779) (lf 1103489671985922086) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 909828290133966874) (lf 3440961) (lf 3440961))) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (node (lf 46734412161093) (lf 126450951569466) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429720636300764741676) (lf 792714901499052040) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3375485) (lf 101166881570864) (lf 3375485) (lf 3375485))) (node (node (lf 125905692565667) (lf 100059182432296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472097464516) (lf 9371981937213971415130) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2040055) (lf 891817184522125320) (lf 2040055) (lf 2040055)) (lf 109960223064116)) (node (node (lf 16040468655) (lf 8412535047308448284716) (lf 16040468655) (lf 16040468655)) (node (lf 52233044189259) (lf 1103486372243030036) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227907) (lf 828759098391920660) (lf 3227907) (lf 3227907)) (lf 112160387203096))) (node (node (node (lf 1207006484530044932) (lf 112161729380396) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1144019871287656622) (lf 1144039658134208564) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369789605) (lf 1130512369932877872) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 7453277327278972731424) (lf 3178833) (lf 3178833))) (node (node (lf 10403070090) (lf 119860458373196) (lf 10403070090) (lf 10403070090)) (node (lf 8412634141899923931268) (lf 8486421118188385828936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773452495) (lf 107756703105032) (lf 140203773452495) (lf 140203773452495)) (node (lf 83571943735320) (lf 108863999836230) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 1035927981061849222) (lf 119852807700520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 134700106678280) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 6272559594774731063308) (lf 1040507) (lf 1040507)) (lf 136348770959418)) (node (node (lf 11879686289) (lf 954857686116761644) (lf 11879686289) (lf 11879686289)) (node (lf 6510321755) (lf 138003608223766) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 765696601867108374) (lf 3195149) (lf 3195149)) (lf 83569997578264)))) (node (node (node (node (lf 1138821) (lf 7822284261949826400280) (lf 1138821) (lf 1138821)) (node (lf 65424633159703) (lf 100062672109620) (lf 65424633159703) (lf 65424633159703)) (node (lf 140202833862875) (lf 1130494776672829472) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309867) (lf 91264834125846) (lf 3309867) (lf 3309867))) (node (node (lf 10805715085) (lf 16643981364) (lf 10805715085) (lf 10805715085)) (node (lf 106115288670369) (lf 8486529194683838267446) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805189808295) (lf 1130525565012131902) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 855785095276511268) (lf 3391845) (lf 3391845))) (node (node (lf 105563922038928) (lf 125359358771296) (lf 105563922038928) (lf 105563922038928)) (node (lf 1646789) (lf 954875278302806092) (lf 1646789) (lf 1646789)) (node (lf 2007267) (lf 882793492458504200) (lf 2007267) (lf 2007267)) (lf 13691314252)) (node (node (lf 26941055131685) (lf 1026937269984591912) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916741) (lf 138001997414408) (lf 14295916741) (lf 14295916741)) (node (lf 1941725) (lf 828755799320117260) (lf 1941725) (lf 1941725)) (lf 1117004867103031372))) (node (node (node (lf 2483101701) (lf 9150566928849641881624) (lf 2483101701) (lf 2483101701)) (node (lf 136902151184567) (lf 1116998268757737524) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401323032608) (lf 1103486373316771876) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408183) (lf 108857020432406) (lf 3408183) (lf 3408183))) (node (node (lf 46732801122323) (lf 13690830906) (lf 46732801122323) (lf 46732801122323)) (node (lf 14161584323) (lf 1035940071326974010) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 720652908340805640) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 7305766428382346068006) (lf 3359091) (lf 3359091))) (node (node (lf 15235080355) (lf 819749693805658152) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1026937270387376212) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 93463857414152) (lf 958517) (lf 958517)) (lf 116557561364520)) (node (node (lf 130304007577741) (lf 94561892728876) (lf 130304007577741) (lf 130304007577741)) (node (lf 2040033) (lf 1103489670241091596) (lf 2040033) (lf 2040033)) (node (lf 17249067257) (lf 828750302298767380) (lf 17249067257) (lf 17249067257)) (lf 126452897759334))) (node (node (node (lf 40134926082057) (lf 14630469672) (lf 40134926082057) (lf 40134926082057)) (node (lf 69823350956087) (lf 1035944469373550644) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 137999850012710) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 891797393983979546) (lf 3195205) (lf 3195205))) (node (node (lf 18143619768341) (lf 136352327729216) (lf 18143619768341) (lf 18143619768341)) (node (lf 97926090784102505085681668) (lf 9150485886046581620800) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676941) (lf 891794094777597960) (lf 15906676941) (lf 15906676941)) (node (lf 3473789) (lf 891809488611885104) (lf 3473789) (lf 3473789))) (node (node (lf 1026915284114751620) (lf 112155286732840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 9371972933313251541088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783927) (lf 909834881834975240) (lf 17114783927) (lf 17114783927)) (lf 126453166161972)) (node (node (lf 12819226791) (lf 94565114003500) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905947) (lf 137999446966294) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 909828289731313684) (lf 3318163) (lf 3318163)) (lf 125354526933016))) (node (node (node (lf 112711552835717) (lf 125355869110316) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028272) (lf 139646433312820) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 134702926594110) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277139) (lf 909828290536620064) (lf 3277139) (lf 3277139))) (node (node (lf 270359) (lf 13691076684) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 8412670170690432434248) (lf 1630279) (lf 1630279)) (node (lf 1958065) (lf 122052099096584) (lf 1958065) (lf 1958065)) (node (lf 1026904286984699928) (lf 999910180299456586) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 26940786663433) (lf 136347495383080) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 16844505096) (lf 14698586323) (lf 14698586323)) (node (lf 2089211) (lf 7305577262904345001996) (lf 2089211) (lf 2089211)) (lf 1008911878707740736)) (node (node (lf 3691421747) (lf 8412697176895033917484) (lf 3691421747) (lf 3691421747)) (node (lf 6510321741) (lf 1103472078994309146) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 792721498568917014) (lf 3195157) (lf 3195157)) (lf 8264916047727113371672)))) (node (node (node (node (lf 1204359) (lf 7527172385566955733016) (lf 1204359) (lf 1204359)) (node (lf 105015777091763) (lf 119852807700532) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070927) (lf 138001058627616) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 891809487940616214) (lf 3178801) (lf 3178801))) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (node (lf 9445602264933595545776) (lf 1116992771199942710) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023753) (lf 1103512763743715396) (lf 15504023753) (lf 15504023753)) (node (lf 3539301) (lf 1071957877390688292) (lf 3539301) (lf 3539301))) (node (node (lf 1008911880453030032) (lf 139653010145376) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1486246156249423938) (lf 9150593979034708475980) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2023651) (lf 999887084514967560) (lf 2023651) (lf 2023651)) (lf 14630871130)) (node (node (lf 26941055082509) (lf 1008926169741606952) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 16844980232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 909828289194442764) (lf 2089087) (lf 2089087)) (lf 1117009264881107028))) (node (node (node (lf 4630618117) (lf 1026904285038542872) (lf 4630618117) (lf 4630618117)) (node (lf 136351858475160) (lf 1117002666804314164) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101304993) (lf 134701180911652) (lf 15101304993) (lf 15101304993)) (node (lf 3359035) (lf 828750302701420570) (lf 3359035) (lf 3359035))) (node (node (lf 117108257235091) (lf 15301640250) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235342531) (lf 116555346772026) (lf 15235342531) (lf 15235342531)) (node (lf 109412288167125515646877738) (lf 882782497342062600) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408249) (lf 828759099868315690) (lf 3408249) (lf 3408249))) (node (node (lf 1351717) (lf 954857684640038952) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 8412724223781565628506) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023543) (lf 96762392346632) (lf 2023543) (lf 2023543)) (lf 136348770959400)) (node (node (lf 8707709976289488486564) (lf 1008900880973856812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2039961) (lf 1103503963892465676) (lf 2039961) (lf 2039961)) (node (lf 2105593) (lf 6493992585651732906004) (lf 2105593) (lf 2105593)) (lf 1144050654123114616))) (node (node (node (lf 1188989886728962057) (lf 868392) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8523341879) (lf 1026940568519524404) (lf 8523341879) (lf 8523341879)) (node (lf 55531981545509) (lf 1130507971483648042) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260743) (lf 7305649331493499338784) (lf 3260743) (lf 3260743))) (node (node (lf 1261025489527685140) (lf 119860189937736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125908377182403) (lf 9150593972437638709312) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 1071938082556772360) (lf 69826438324327) (lf 69826438324327)) (node (lf 3383707) (lf 891817192172601406) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 126450682724392) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 999910174259494920) (lf 2039929) (lf 2039929)) (lf 1035927978913873974)) (node (node (lf 35737416605737) (lf 9150485875051465343020) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 134701985955862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 7453367392674450538516) (lf 3547567) (lf 3547567)) (lf 139648178307096))) (node (node (node (lf 918828891648401546) (lf 139649520484396) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106115691421881) (lf 1026920777309962294) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219142) (lf 138001998348358) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 891800692518862880) (lf 3490133) (lf 3490133))) (node (node (lf 516123) (lf 123159530176596) (lf 516123) (lf 516123)) (node (lf 179227241021511) (lf 981894677043822664) (lf 179227241021511) (lf 179227241021511)) (node (lf 1007735) (lf 101165404733448) (lf 1007735) (lf 1007735)) (node (lf 1116976279800709144) (lf 891817185193279550) (lf 1116976279800709144) (lf 1116976279800709144))) (node (node (lf 1333091880732491784) (lf 105560230330408) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1728707) (lf 134701180551176) (lf 1728707) (lf 1728707)) (node (lf 1711434936395595868) (lf 8781316788803793485836) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1144019867529101376)) (node (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 134702523695130) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 87966299193366) (lf 3490073) (lf 3490073)) (lf 954846689523826712)))) (node (node (node (node (lf 1335435) (lf 9150485864056349065240) (lf 1335435) (lf 1335435)) (node (lf 105015642841255) (lf 136347495383092) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465621479630) (lf 1103490771094913056) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326257) (lf 108863999754262) (lf 3326257) (lf 3326257))) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (node (lf 9445602263833815416992) (lf 105560230330426) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876169) (lf 1103512763877933126) (lf 1876169) (lf 1876169)) (node (lf 3391851) (lf 828759099599880230) (lf 3391851) (lf 3391851))) (node (node (lf 6644080675) (lf 139653278580836) (lf 6644080675) (lf 6644080675)) (node (lf 8043708269824413548682) (lf 1035940071595622476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056371) (lf 792723697592205320) (lf 2056371) (lf 2056371)) (lf 15436177510)) (node (node (lf 103915728511147) (lf 1026943867054456872) (lf 103915728511147) (lf 103915728511147)) (node (lf 2023647) (lf 1130484879725854732) (lf 2023647) (lf 2023647)) (node (lf 14093884496544902398014) (lf 101165002047508) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1035947770391609434))) (node (node (node (lf 11074117765) (lf 11543085096) (lf 11074117765) (lf 11074117765)) (node (lf 11585104751532957909018) (lf 1008918473160097844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 134702523793446) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 828753601236353050) (lf 3522875) (lf 3522875))) (node (node (lf 116558434312338) (lf 17046683706) (lf 116558434312338) (lf 116558434312338)) (node (lf 42336097181763) (lf 119853881704506) (lf 42336097181763) (lf 42336097181763)) (node (lf 7315742765) (lf 720657306387382280) (lf 7315742765) (lf 7315742765)) (node (lf 3506553) (lf 855785096081817648) (lf 3506553) (lf 3506553))) (node (node (lf 55528894308389) (lf 1035922479140667432) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713566560397) (lf 1026940568922259546) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 12348686344) (lf 8523800679) (lf 8523800679)) (lf 94567328989228)) (node (node (lf 8707709976289488437388) (lf 1116987273641361452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711852185) (lf 1103472078591655956) (lf 16711852185) (lf 16711852185)) (node (lf 17248821441) (lf 6494001592850987663380) (lf 17248821441) (lf 17248821441)) (lf 100065759117336))) (node (node (node (lf 1663115) (lf 100067101294636) (lf 1663115) (lf 1663115)) (node (lf 140200551833775) (lf 1026943867054456884) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134604253569890156580) (lf 138001058758704) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195211) (lf 747685504442744864) (lf 3195211) (lf 3195211))) (node (node (lf 12416458905) (lf 13422641224) (lf 12416458905) (lf 12416458905)) (node (lf 125907840311429) (lf 9372062987713613070400) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911055) (lf 91262015422472) (lf 16040911055) (lf 16040911055)) (node (lf 3506559) (lf 909834889216999492) (lf 3506559) (lf 3506559))) (node (node (lf 1324114369164148775) (lf 1035927976698888232) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 53331750395977) (lf 137999045009434) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924212) (lf 5682263784414951669772) (lf 25233924212) (lf 25233924212)) (lf 119856096297018)) (node (node (lf 11879702701) (lf 918828889097732140) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029609626) (lf 134703328296982) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 8191246162823429537812) (lf 3227913) (lf 3227913)) (lf 83566776352792))) (node (node (node (lf 1433745) (lf 13422362676) (lf 1433745) (lf 1433745)) (node (lf 106115691389089) (lf 9150449851752004452406) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007335) (lf 16845832272) (lf 15504007335) (lf 15504007335)) (node (lf 3342685) (lf 828753601907441700) (lf 3342685) (lf 3342685))) (node (node (lf 778303) (lf 136353669906516) (lf 778303) (lf 778303)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 1007715) (lf 909811792090447880) (lf 1007715) (lf 1007715)) (node (lf 11543863340) (lf 999910174259544138) (lf 11543863340) (lf 11543863340))) (node (node (lf 1342130966025822242) (lf 1117002666804314152) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1744981) (lf 134701985955848) (lf 1744981) (lf 1744981)) (node (lf 2056381) (lf 882782497342144524) (lf 2056381) (lf 2056381)) (lf 1117002667811340360)) (node (node (lf 1387172460461703204) (lf 9371972904725949218860) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832804045) (lf 1130512368456482842) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 101166075904022) (lf 3227941) (lf 3227941)) (lf 1143997876691959832))))) (node (node (node (node (node (lf 548899) (lf 83569997725720) (lf 548899) (lf 548899)) (node (lf 34638307680279) (lf 100059450884148) (lf 34638307680279) (lf 34638307680279)) (node (lf 8523620447) (lf 738678307671015456) (lf 8523620447) (lf 8523620447)) (node (lf 3162411) (lf 101166210138134) (lf 3162411) (lf 3162411))) (node (node (lf 1695879) (lf 15301640244) (lf 1695879) (lf 1695879)) (node (lf 106115557171377) (lf 9371864823832450269238) (lf 106115557171377) (lf 106115557171377)) (node (lf 15503777959) (lf 1130514569895690302) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 106113677861009) (lf 14630600794) (lf 106113677861009) (lf 106113677861009)) (node (lf 1477224663142137864) (lf 1144024264971468872) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 679987) (lf 792721498568917000) (lf 679987) (lf 679987)) (lf 12886040640)) (node (node (lf 94569476931722) (lf 1117004865827602472) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308434414017740820) (lf 134703328296968) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007277) (lf 828750301761896460) (lf 2007277) (lf 2007277)) (lf 1026932874287022156))) (node (node (node (lf 7158066364012550996100) (lf 9150503878454858579992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107989974287311014) (lf 1026926274868150324) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1585320401457348688) (lf 1103475378200330276) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506485) (lf 891820483057057814) (lf 3506485) (lf 3506485))) (node (node (lf 14161240211) (lf 139650191573046) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 954875276826345530) (lf 5033746499) (lf 5033746499)) (node (lf 59930565173291) (lf 134706147213392) (lf 59930565173291) (lf 59930565173291)) (node (lf 3285391) (lf 909828290939273254) (lf 3285391) (lf 3285391))) (node (node (lf 15235063971) (lf 17046683754) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 9371927890719907987540) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 891803990382395400) (lf 991349) (lf 991349)) (lf 9060122664)) (node (node (lf 97318390243469) (lf 136347495776296) (lf 97318390243469) (lf 97318390243469)) (node (lf 2040021) (lf 1103473177566429196) (lf 2040021) (lf 2040021)) (node (lf 9445881521099734106302) (lf 6272586620770541846548) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1117015861950873696))) (node (node (node (lf 882795696851353733) (lf 13422362664) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1564735) (lf 981901273039798324) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1130512369261789222) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 7453340374375221149722) (lf 3506497) (lf 3506497))) (node (node (lf 3691192343) (lf 125357211287616) (lf 3691192343) (lf 3691192343)) (node (lf 55530505183301) (lf 136347495776314) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941733) (lf 101165002031112) (lf 1941733) (lf 1941733)) (node (lf 3391869) (lf 7305766433879904206896) (lf 3391869) (lf 3391869))) (node (node (lf 125905692565637) (lf 3892740136) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 1117012562409242714) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 909831583300042760) (lf 16712130743) (lf 16712130743)) (lf 123154362794036)) (node (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 52233044189211) (lf 1103489670777962516) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 855785094202769428) (lf 3252619) (lf 3252619)) (lf 116558433779736))) (node (node (node (lf 95117487743109) (lf 116559775957036) (lf 95117487743109) (lf 95117487743109)) (node (lf 139650796011694) (lf 126450951569460) (lf 139650796011694) (lf 139650796011694)) (node (lf 125909316706469) (lf 1103492971191943216) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 855785095008075808) (lf 3211601) (lf 3211601))) (node (node (lf 14631002250) (lf 123158993305676) (lf 14631002250) (lf 14631002250)) (node (lf 8412670170696942895236) (lf 918844282260521032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712428351662) (lf 108856348950536) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 918817895927611416) (lf 999907981276201030) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 1035927981531652230) (lf 123151745237032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 81372115009544) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 6493920523659648335884) (lf 1007723) (lf 1007723)) (lf 900825487650652224)) (node (node (lf 12953460881) (lf 9150539918246993887276) (lf 12953460881) (lf 12953460881)) (node (lf 6241869909) (lf 134706147213334) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 101165404733462) (lf 3244301) (lf 3244301)) (lf 1116976278524985368)))) (node (node (node (node (lf 1204357) (lf 8412580072309605793816) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578662) (lf 1116992771199516724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321423) (lf 1130496975696117792) (lf 15101321423) (lf 15101321423)) (node (lf 3391789) (lf 792726996127137814) (lf 3391789) (lf 3391789))) (node (node (lf 11879456909) (lf 17046683700) (lf 11879456909) (lf 11879456909)) (node (lf 141300197695665) (lf 1026920777712959542) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 1103490773510832196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 891813892295540772) (lf 3424613) (lf 3424613))) (node (node (lf 123156108083344) (lf 126458870415456) (lf 123156108083344) (lf 123156108083344)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 891800691847462920) (lf 2007251) (lf 2007251)) (lf 13691347020)) (node (node (lf 26941055131661) (lf 1035944469373550632) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832804037) (lf 134703730999304) (lf 14832804037) (lf 14832804037)) (node (lf 1941693) (lf 855785093665898508) (lf 1941693) (lf 1941693)) (lf 1008922873824018516))) (node (node (node (lf 4630585349) (lf 8486511163792654336024) (lf 4630585349) (lf 4630585349)) (node (lf 105565532897432) (lf 1144019866924613684) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101321437) (lf 1103489671851704356) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 999907975236206614) (lf 3424567) (lf 3424567))) (node (node (lf 46732801155093) (lf 14227767354) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235326147) (lf 112157300195386) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261609034) (lf 738667307118723080) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391859) (lf 7453367402570055188518) (lf 3391859) (lf 3391859))) (node (node (lf 12013887651) (lf 94561892663336) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140421) (lf 9150611997831264501844) (lf 51132727140421) (lf 51132727140421)) (node (lf 2040053) (lf 101166881308680) (lf 2040053) (lf 2040053)) (lf 123154362794024)) (node (node (lf 103915460010125) (lf 864785690750517292) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843353) (lf 1103490769752735756) (lf 1843353) (lf 1843353)) (node (lf 2105599) (lf 7305631310497920057364) (lf 2105599) (lf 2105599)) (lf 1117019160485757030))) (node (node (node (lf 1188972293469052932) (lf 15033172008) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8523358271) (lf 1117009263874179124) (lf 8523358271) (lf 8523358271)) (node (lf 1035953273856082082) (lf 1103503965637296166) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 909811792493494298) (lf 3162439) (lf 3162439))) (node (node (lf 13745439023113) (lf 139650862661696) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115943860034904068) (lf 9150503900445091135552) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906676909) (lf 909808493555515400) (lf 15906676909) (lf 15906676909)) (node (lf 3506557) (lf 8191246178216592326704) (lf 3506557) (lf 3506557))) (node (node (lf 125355399856260) (lf 119852807651368) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097415308) (lf 1035951066711900256) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023655) (lf 107757508788232) (lf 2023655) (lf 2023655)) (lf 136348502523956)) (node (node (lf 16040452263) (lf 1116987273641410604) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 134701180551190) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 101165002522644) (lf 3326211) (lf 3326211)) (lf 126454038577176))) (node (node (node (lf 774698310208405636) (lf 126455380754476) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 175926223028256) (lf 918834384642457654) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 138001461477438) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 101165807829024) (lf 3391829) (lf 3391829))) (node (node (lf 516129) (lf 136353133035596) (lf 516129) (lf 516129)) (node (lf 56629748359235) (lf 9150539933640156676168) (lf 56629748359235) (lf 56629748359235)) (node (lf 1941681) (lf 130849265860616) (lf 1941681) (lf 1941681)) (node (lf 1035911486239457304) (lf 130854232637520) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 26940786647049) (lf 139646432919592) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 137999044263944) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 7453151215494289850380) (lf 2056411) (lf 2056411)) (lf 1035933476740448320)) (node (node (lf 3959857203) (lf 981879283881033772) (lf 3959857203) (lf 3959857203)) (node (lf 6241820749) (lf 1130494776270176282) (lf 6241820749) (lf 6241820749)) (node (lf 3227925) (lf 101165807435798) (lf 3227925) (lf 3227925)) (lf 8412490000317058220056)))) (node (node (node (node (lf 1335431) (lf 8043681219631762702360) (lf 1335431) (lf 1335431)) (node (lf 101717107957927) (lf 125351036928052) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587355) (lf 1103486373048336416) (lf 17114587355) (lf 17114587355)) (node (lf 3211569) (lf 96762392346646) (lf 3211569) (lf 3211569))) (node (node (lf 1543675923) (lf 112162400469046) (lf 1543675923) (lf 1543675923)) (node (lf 9445602264933595545760) (lf 1144014369366818870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2040039) (lf 1103492972668338246) (lf 2040039) (lf 2040039)) (node (lf 3359079) (lf 891802891542118436) (lf 3359079) (lf 3359079))) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 1026932872340865100) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 1071944679626637320) (lf 2023603) (lf 2023603)) (lf 15033491552)) (node (node (lf 59926403915789) (lf 119853881704488) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827027) (lf 138003608223752) (lf 1827027) (lf 1827027)) (node (lf 69826438225983) (lf 101164465651724) (lf 69826438225983) (lf 69826438225983)) (lf 1117009265149542484))) (node (node (node (lf 2483200005) (lf 1035911484293300248) (lf 2483200005) (lf 2483200005)) (node (lf 1116998273120780440) (lf 1144024264971190324) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17248821409) (lf 1103503965503078436) (lf 17248821409) (lf 17248821409)) (node (lf 3391803) (lf 7453205266386399789082) (lf 3391803) (lf 3391803))) (node (node (lf 117108257235077) (lf 15435874362) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235375299) (lf 1144030862041055290) (lf 15235375299) (lf 15235375299)) (node (lf 1941613) (lf 909804095508938760) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 909828291207708714) (lf 3424633) (lf 3424633))) (node (node (lf 55528894275619) (lf 981879282806915112) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939107644646129676) (lf 8486511200076538052698) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523817079) (lf 104465953177608) (lf 8523817079) (lf 8523817079)) (lf 918828891312324652)) (node (node (lf 8707655931444491223180) (lf 1026915279751774252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101239497) (lf 1103512759985618956) (lf 15101239497) (lf 15101239497)) (node (lf 17249018049) (lf 828752501322055700) (lf 17249018049) (lf 17249018049)) (lf 10200875032))) (node (node (node (lf 1155211) (lf 16643981352) (lf 1155211) (lf 1155211)) (node (lf 106115691372719) (lf 1035947767908483124) (lf 106115691372719) (lf 106115691372719)) (node (lf 59930162274341) (lf 1103489672254357546) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293511) (lf 738678305187987488) (lf 3293511) (lf 3293511))) (node (node (lf 1261025489527668744) (lf 123158724870216) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 125908377215173) (lf 9371972915721065496640) (lf 125908377215173) (lf 125908377215173)) (node (lf 201218077835366) (lf 84664140349448) (lf 201218077835366) (lf 201218077835366)) (node (lf 3408255) (lf 909831590682116158) (lf 3408255) (lf 3408255))) (node (node (lf 56628540153895) (lf 136347495333928) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972615) (lf 1117018059967381604) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161204) (lf 130849266335752) (lf 206716307161204) (lf 206716307161204)) (lf 1116992772475125814)) (node (node (lf 1369129474381414440) (lf 7822338316140471222316) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122610245001371) (lf 16443179030) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 882786896194338836) (lf 3383707) (lf 3383707)) (lf 774702701744554008))) (node (node (node (lf 918828891447050372) (lf 12214255668) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115691421873) (lf 1116992771199549494) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219110) (lf 134703731900490) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 8191246169420499304480) (lf 3539285) (lf 3539285))) (node (node (lf 778267) (lf 125358553464916) (lf 778267) (lf 778267)) (node (lf 179227241013314) (lf 9150566955237920948296) (lf 179227241013314) (lf 179227241013314)) (node (lf 974947) (lf 855768595756695560) (lf 974947) (lf 974947)) (node (lf 1143997877296545816) (lf 909834882237677636) (lf 1143997877296545816) (lf 1143997877296545816))) (node (node (lf 1400875) (lf 918844280247222312) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 137999715434504) (lf 1728659) (lf 1728659)) (node (lf 2105595) (lf 738667307118805004) (lf 2105595) (lf 2105595)) (lf 918844284206678088)) (node (node (lf 12282388627) (lf 8486529189186280128556) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 138001058578458) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 999887084514967574) (lf 3522841) (lf 3522841)) (lf 1026904284635496472)))) (node (node (node (node (lf 1597579) (lf 9371846792941266337816) (lf 1597579) (lf 1597579)) (node (lf 855785096552530086) (lf 139646432919604) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1843297) (lf 1130514567882424352) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 12348686358) (lf 3375413) (lf 3375413))) (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 1116998268757737530) (lf 1597507) (lf 1597507)) (node (lf 2040009) (lf 134703731048522) (lf 2040009) (lf 2040009)) (node (lf 3441003) (lf 7305703377987562766374) (lf 3441003) (lf 3441003))) (node (node (lf 2886000675) (lf 15435907174) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 9371981929517390020684) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 101166075904008) (lf 1859795) (lf 1859795)) (lf 1138794)) (node (node (lf 97318390292621) (lf 123152416636968) (lf 97318390292621) (lf 97318390292621)) (node (lf 2023623) (lf 134699569823756) (lf 2023623) (lf 2023623)) (node (lf 14093884496544365527102) (lf 891794094777614356) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1117012563684425818))) (node (node (node (lf 13221601413) (lf 426024) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751532957843482) (lf 1026932871938015284) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 138001058676774) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 112163071557696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 46734143692867) (lf 1117012562409111610) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315693645) (lf 738671705165299720) (lf 7315693645) (lf 7315693645)) (node (lf 3539321) (lf 882806693846089776) (lf 3539321) (lf 3539321))) (node (node (lf 55528894341157) (lf 94565113888808) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849485) (lf 9371972930014716657754) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800631) (lf 122058139484168) (lf 8523800631) (lf 8523800631)) (lf 1116987274916986924)) (node (node (lf 11879702699) (lf 1144008871808237612) (lf 11879702699) (lf 11879702699)) (node (lf 15101141145) (lf 134702523645972) (lf 15101141145) (lf 15101141145)) (node (lf 3162371) (lf 828753600833699860) (lf 3162371) (lf 3162371)) (lf 10201022488))) (node (node (node (lf 1155085) (lf 11543199788) (lf 1155085) (lf 1155085)) (node (lf 105565935550638) (lf 123152416636980) (lf 105565935550638) (lf 105565935550638)) (node (lf 107598678076771388835266596) (lf 1103486374122078256) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 828755800662294560) (lf 3293515) (lf 3293515))) (node (node (lf 101165808427156) (lf 136352864600136) (lf 101165808427156) (lf 101165808427156)) (node (lf 125908377182341) (lf 7822338331533634011208) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 96760244649992) (lf 16040911023) (lf 16040911023)) (node (lf 3539327) (lf 107764488208452) (lf 3539327) (lf 3539327))) (node (node (lf 127005875364007) (lf 1116992771199516712) (lf 127005875364007) (lf 127005875364007)) (node (lf 184723389907016) (lf 138001460928574) (lf 184723389907016) (lf 184723389907016)) (node (lf 17249018041) (lf 5903624713299868942348) (lf 17249018041) (lf 17249018041)) (lf 126453166161978)) (node (node (lf 12953460911) (lf 9150503889449974857772) (lf 12953460911) (lf 12953460911)) (node (lf 9224362949183415074970) (lf 134703462531094) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 909808493958610964) (lf 3293449) (lf 3293449)) (lf 900803493189976088))) (node (node (node (lf 1695889) (lf 13690830900) (lf 1695889) (lf 1695889)) (node (lf 141300197744825) (lf 9150485880549023481910) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 134705074077790) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 9150611991234194735176) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007699) (lf 999883785980035080) (lf 1007699) (lf 1007699)) (lf 1105972)) (node (node (lf 1342130966965346338) (lf 954875276826345512) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 51132995625029) (lf 138000520839176) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105589) (lf 891789696731103244) (lf 2105589) (lf 2105589)) (lf 1117002668079775816)) (node (node (lf 1387172460461703188) (lf 9371981911925203976236) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008927827197329612) (lf 1130514567479771162) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3162407) (lf 882795691481792534) (lf 3162407) (lf 3162407)) (lf 819738698957897752))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1143997876692008984) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 34638307581975) (lf 1026920777309929524) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321435) (lf 1103472079396962336) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 891803990382395414) (lf 3195179) (lf 3195179))) (node (node (lf 1695919) (lf 15435874356) (lf 1695919) (lf 1695919)) (node (lf 106115557171361) (lf 8486457137089800208438) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143526599) (lf 134702925742142) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539297) (lf 7305703376888051138596) (lf 3539297) (lf 3539297))) (node (node (lf 123708011454617) (lf 136354072559706) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512069) (lf 9372062992111659581512) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 101165807435784) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13422878792)) (node (node (lf 95668988559498) (lf 1144026463994478632) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726246480931749908) (lf 138001863180296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007261) (lf 7305631306099873546252) (lf 2007261) (lf 2007261)) (lf 1035940073810214988))) (node (node (node (lf 872488965) (lf 9371864807339775852568) (lf 872488965) (lf 872488965)) (node (lf 1107989974220161190) (lf 1035933474257109044) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348640) (lf 1103478676735262756) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522869) (lf 909834881834975254) (lf 3522869) (lf 3522869))) (node (node (lf 945853788618653843) (lf 12885426234) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 13356277955) (lf 981896874993221690) (lf 13356277955) (lf 13356277955)) (node (lf 59930564976683) (lf 1103512765488545886) (lf 59930564976683) (lf 59930564976683)) (node (lf 3309935) (lf 101166210482214) (lf 3309935) (lf 3309935))) (node (node (lf 11476983971) (lf 139654620758136) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 8412724220483030745172) (lf 44535388921925) (lf 44535388921925)) (node (lf 958565) (lf 91264834125832) (lf 958565) (lf 958565)) (lf 112159246352424)) (node (node (lf 130304007577765) (lf 139646433312808) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745049) (lf 134702523580428) (lf 1745049) (lf 1745049)) (node (lf 9445881521099733975230) (lf 7453178241490100633620) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1117015862219309152))) (node (node (node (lf 1368199) (lf 13690830888) (lf 1368199) (lf 1368199)) (node (lf 35738356244535) (lf 1008922871206674484) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1103492970520854566) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 7453367395972985421850) (lf 3522881) (lf 3522881))) (node (node (lf 1252030384833749010) (lf 126456722931776) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 55531042054213) (lf 139646433312826) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941709) (lf 855765297221763080) (lf 1941709) (lf 1941709)) (node (lf 3416479) (lf 7305793455477668479024) (lf 3416479) (lf 3416479))) (node (node (lf 94569074278532) (lf 105557411659816) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062962225558880396) (lf 1144034160576118874) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783975) (lf 104458973855752) (lf 17114783975) (lf 17114783975)) (lf 125353654517812)) (node (node (lf 12819226795) (lf 918828887084318764) (lf 12819226795) (lf 12819226795)) (node (lf 51133398278219) (lf 137999044263958) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 882806691967041556) (lf 3260675) (lf 3260675)) (lf 119856968712216))) (node (node (node (lf 112709673787525) (lf 119858310889516) (lf 112709673787525) (lf 112709673787525)) (node (lf 1581121) (lf 1144040757645852724) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 134701986218032) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 882806692772347936) (lf 3244369) (lf 3244369))) (node (node (lf 119857170497674) (lf 125358016593996) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670172895966150788) (lf 9150503904843137646664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958125) (lf 111055640641544) (lf 1958125) (lf 1958125)) (node (lf 954846692946640920) (lf 1071965575314260038) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 26940786663461) (lf 125351036928040) (lf 26940786663461) (lf 26940786663461)) (node (lf 12470404363979179180050) (lf 137998641561608) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1007707) (lf 7010429357724455305228) (lf 1007707) (lf 1007707)) (lf 918839886160166976)) (node (node (lf 864788446912544912) (lf 9371900847131911159852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869901) (lf 138004682096662) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 909811792090447894) (lf 3293453) (lf 3293453)) (lf 1143997876691861528)))) (node (node (node (node (lf 1335429) (lf 864774698452910104) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503578646) (lf 1144014369366392884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114603743) (lf 134702523744288) (lf 17114603743) (lf 17114603743)) (node (lf 3440941) (lf 909820588183601174) (lf 3440941) (lf 3440941))) (node (node (lf 11879587985) (lf 12214288438) (lf 11879587985) (lf 11879587985)) (node (lf 141300197630113) (lf 9371972910223507357750) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892581) (lf 1103492972534120516) (lf 1892581) (lf 1892581)) (node (lf 3457381) (lf 909828290805055524) (lf 3457381) (lf 3457381))) (node (node (lf 123158188531864) (lf 15033253984) (lf 123158188531864) (lf 123158188531864)) (node (lf 58829979623499) (lf 981896876067078220) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 909815090625380360) (lf 2007219) (lf 2007219)) (lf 14228185172)) (node (node (lf 24741897609229) (lf 1117009263874179112) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803989) (lf 138002265882632) (lf 14832803989) (lf 14832803989)) (node (lf 1810621) (lf 882806691430170636) (lf 1810621) (lf 1810621)) (lf 1035944471588290644))) (node (node (node (lf 1409392645) (lf 1008889886529028120) (lf 1409392645) (lf 1409392645)) (node (lf 136352328261814) (lf 981894675969933364) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212065) (lf 1103490771363348516) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506487) (lf 111056043720726) (lf 3506487) (lf 3506487))) (node (node (lf 46732801122309) (lf 14630469690) (lf 46732801122309) (lf 46732801122309)) (node (lf 13624729795) (lf 1117004865827602490) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609002) (lf 765688905285599240) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3252619) (lf 8191246172719034187814) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 864785690750451752) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162629) (lf 9371981933915436531796) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007269) (lf 882802288551657480) (lf 2007269) (lf 2007269)) (lf 126452897726504)) (node (node (lf 130303739076749) (lf 918828887084269612) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040009) (lf 1103492968776024076) (lf 2040009) (lf 2040009)) (node (lf 17249067233) (lf 720657309608706068) (lf 17249067233) (lf 17249067233)) (lf 1117019160754192486))) (node (node (node (lf 1188989885655097348) (lf 15301640232) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 69823216705591) (lf 1144030862041055284) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1103512761730449446) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 828752502127362080) (lf 3211591) (lf 3211591))) (node (node (lf 18143619768329) (lf 112163608428616) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747289283) (lf 8486457142587358347328) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906480301) (lf 81369229328392) (lf 15906480301) (lf 15906480301)) (node (lf 3539325) (lf 909823887121399856) (lf 3539325) (lf 3539325))) (node (node (lf 1026915284114751620) (lf 123151745187880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 9150621011627589025888) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 999906875724562440) (lf 16577781943) (lf 16577781943)) (lf 136348770959412)) (node (node (lf 16040583343) (lf 8412580083304722071596) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357961290) (lf 134701314785302) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 999900282278887444) (lf 3449251) (lf 3449251)) (lf 10201415704))) (node (node (node (lf 918813498284261508) (lf 11543593004) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1441187619047604256) (lf 954863182198292534) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 134703329247300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 7305793446681575456800) (lf 3424597) (lf 3424597))) (node (node (lf 778273) (lf 139651667968076) (lf 778273) (lf 778273)) (node (lf 179225227747394) (lf 8265123239698251857992) (lf 179225227747394) (lf 179225227747394)) (node (lf 2105521) (lf 720660604922314760) (lf 2105521) (lf 2105521)) (node (lf 83571944275992) (lf 7305793463174249873470) (lf 83571944275992) (lf 83571944275992))) (node (node (lf 1333091880732508196) (lf 954868679756480552) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 134700912082952) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 666609716033650700) (lf 1007725) (lf 1007725)) (lf 1116998269764829248)) (node (node (lf 3557187619) (lf 8412724198492798189612) (lf 3557187619) (lf 3557187619)) (node (lf 12839366271999406669900) (lf 1130496975293464602) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3211543) (lf 891800691847462934) (lf 3211543) (lf 3211543)) (lf 774702705905336344)))) (node (node (node (node (lf 1597575) (lf 8265042148516679974936) (lf 1597575) (lf 1597575)) (node (lf 105015777091751) (lf 126450682773556) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612367) (lf 1130507970812559392) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244337) (lf 104465953177622) (lf 3244337) (lf 3244337))) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (node (lf 9445602264933595480224) (lf 9372062982216054931510) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892553) (lf 134703462613062) (lf 1892553) (lf 1892553)) (node (lf 3457383) (lf 909817290051633188) (lf 3457383) (lf 3457383))) (node (node (lf 2617548835) (lf 15301689444) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 747687700647411720) (lf 2056419) (lf 2056419)) (lf 15033524320)) (node (node (lf 11068532859376786292772) (lf 1117012562409111592) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728711) (lf 134706147213320) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902529118) (lf 891789697402585100) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1008926172358901850))) (node (node (node (lf 4630814725) (lf 1116976278525526040) (lf 4630814725) (lf 4630814725)) (node (lf 136352328261784) (lf 954875276826345524) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564941984) (lf 1103512761596231716) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 8191075029336124031002) (lf 3440955) (lf 3440955))) (node (node (lf 83572884127876) (lf 868410) (lf 83572884127876) (lf 83572884127876)) (node (lf 8338874188302428700867) (lf 1026940568519524410) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742821) (lf 76971182751752) (lf 7315742821) (lf 7315742821)) (node (lf 3449251) (lf 101166478917674) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 1008900880973791272) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849541) (lf 9150593986731289870426) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 107764488110088) (lf 8121147495) (lf 8121147495)) (lf 954857688331354156)) (node (node (lf 8707709976289488486540) (lf 1035922479140732972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101239449) (lf 134700106694676) (lf 15101239449) (lf 15101239449)) (node (lf 2105569) (lf 7305649324896429572116) (lf 2105569) (lf 2105569)) (lf 94568200896536))) (node (node (node (lf 1269899) (lf 17046683688) (lf 1269899) (lf 1269899)) (node (lf 140200686117047) (lf 119853881704500) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134604257418382426180) (lf 1130514568553513002) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342663) (lf 828753601639006240) (lf 3342663) (lf 3342663))) (node (node (lf 10805780629) (lf 125357748158536) (lf 10805780629) (lf 10805780629)) (node (lf 125908377247941) (lf 1116998268758081600) (lf 125908377247941) (lf 125908377247941)) (node (lf 201219084509286) (lf 87963077885960) (lf 201219084509286) (lf 201219084509286)) (node (lf 3441023) (lf 104465953325118) (lf 3441023) (lf 3441023))) (node (node (lf 1324087979945549858) (lf 139646432870440) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 16040714439) (lf 1144039658134257764) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 1071978764487606280) (lf 206716307161204) (lf 206716307161204)) (lf 105562444922938)) (node (node (lf 167129056116776) (lf 8043699245025388494892) (lf 167129056116776) (lf 167129056116776)) (node (lf 9224371956933029675210) (lf 134702925594646) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 7453376399873705295892) (lf 3178761) (lf 3178761)) (lf 83566373699608))) (node (node (node (lf 1187979) (lf 475188) (lf 1187979) (lf 1187979)) (node (lf 106115691421857) (lf 8412580088802280210486) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400238163494748198) (lf 138002266783818) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359067) (lf 909815091028377632) (lf 3359067) (lf 3359067))) (node (node (lf 516119) (lf 126458065109076) (lf 516119) (lf 516119)) (node (lf 15503843527) (lf 9371927884122838220872) (lf 15503843527) (lf 15503843527)) (node (lf 974931) (lf 882790193923571720) (lf 974931) (lf 974931)) (node (lf 1138728) (lf 8191264203610218119236) (lf 1138728) (lf 1138728))) (node (node (lf 58827831877675) (lf 954873077803057192) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 134701314785288) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 765688905285681164) (lf 2056429) (lf 2056429)) (lf 918844284475113544)) (node (node (lf 100067571941522) (lf 1026915280154820652) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101305045) (lf 1130507970409906202) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 765702099425329174) (lf 3178789) (lf 3178789)) (lf 1035911484024455192)))) (node (node (node (node (lf 1335443) (lf 8412634115505134338072) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925158) (lf 918839882200645684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690051105) (lf 134700912476192) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391797) (lf 122058139484182) (lf 3391797) (lf 3391797))) (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 981894675969933370) (lf 4765294659) (lf 4765294659)) (node (lf 136354878750920) (lf 138002265931850) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457387) (lf 855785095410728998) (lf 3457387) (lf 3457387))) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (node (lf 981897982156300426) (lf 1117004865827848268) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 90165322481672) (lf 1859763) (lf 1859763)) (lf 16644104312)) (node (node (lf 95119232770189) (lf 1117015860944044072) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254830104774) (lf 1103469879031496716) (lf 135254830104774) (lf 135254830104774)) (node (lf 140204310257855) (lf 909808493555531796) (lf 140204310257855) (lf 140204310257855)) (lf 1026943869403299936))) (node (node (node (lf 11074183301) (lf 12214255656) (lf 11074183301) (lf 11074183301)) (node (lf 11585104749883086422042) (lf 112157300195380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6778806339) (lf 1103486373450989606) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 7453250302382673575962) (lf 3375425) (lf 3375425))) (node (node (lf 116558232961156) (lf 116561118134336) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530236715075) (lf 125351439925306) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315693613) (lf 747678904554258440) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 891813893100847152) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275589) (lf 1116987273641295912) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793800333) (lf 1035947768177016922) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 130854232637448) (lf 7986798647) (lf 7986798647)) (lf 100064886702132)) (node (node (lf 11879702695) (lf 7527091331768779194412) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867118911640) (lf 101165002874900) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3187075) (lf 7305658332095684329492) (lf 3187075) (lf 3187075)) (lf 105563317338136))) (node (node (node (lf 147337511018500) (lf 105564659515436) (lf 147337511018500) (lf 147337511018500)) (node (lf 139650863194294) (lf 1035953265466703924) (lf 139650863194294) (lf 139650863194294)) (node (lf 13134604257418382180388) (lf 1103489672657010736) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457357) (lf 828759099197227040) (lf 3457357) (lf 3457357))) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 8043699260418551283784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114718415) (lf 12348211208) (lf 17114718415) (lf 17114718415)) (node (lf 10201653272) (lf 999906881764573252) (lf 10201653272) (lf 10201653272))) (node (node (lf 819750800901554310) (lf 105557411708968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 184724396580940) (lf 134699569741832) (lf 184724396580940) (lf 184724396580940)) (node (lf 2039993) (lf 6051198665889813790732) (lf 2039993) (lf 2039993)) (lf 9060565050)) (node (node (lf 106114751766673) (lf 9371864818334892130348) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956382669815962) (lf 16442327062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 8191264177221939052564) (lf 3326217) (lf 3326217)) (lf 954846689523728408))) (node (node (node (lf 1433739) (lf 14227767348) (lf 1433739) (lf 1433739)) (node (lf 106115691323553) (lf 8412634131997808754742) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911047) (lf 134706147819630) (lf 16040911047) (lf 16040911047)) (node (lf 3408225) (lf 6494019616045590200356) (lf 3408225) (lf 3408225))) (node (node (lf 4362346521) (lf 123159932829786) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 9150620998433449492552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007667) (lf 1071941381091704840) (lf 1007667) (lf 1007667)) (lf 1138740)) (node (node (lf 96218878664867) (lf 981896874993221672) (lf 96218878664867) (lf 96218878664867)) (node (lf 51132995624981) (lf 16443179016) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105581) (lf 909804095509020684) (lf 2105581) (lf 2105581)) (lf 1144024265575612488)) (node (node (lf 11363716796102272647188) (lf 1116987273641803820) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 137999044706330) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 891802890870751254) (lf 3227943) (lf 3227943)) (lf 7084369463003828371480))))))
set_option maxRecDepth 524288 in
private def p29916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9461288bf501b618fa546c2171f122a3231fcc6d17ea156412882290ac215ac44488c9124a22dc0f682490c7d31b65f4855904a22fd411488530ac2222446488b704d230345fb8167042e2fb262dc055011a06947c04b5d9f92190a5a4c839100a0924407425184a22fd459fc55f046d09461288b6c9527049c0e2818684a315645fa822b16b615ac5498839100a1fe441b82510d8e1acc35a425183da158431a825104752a4e0668bc6951b2fb40b58bf094f32224532c7cf015a23e22abc55714bb15cc35986c70d89295e35486028ab322842ac88b7049e15ac4924a0b8a2214641cf46338a4a0d941f28f608ba31744339459b9e6a109a2acc8b70c6615642cd8fad14f209e450581cf1f5d282e2b582648c6731b42cd8a0b16ba166c2b58a950ac207b411d86330da61ac435a855f15251ad629a85568cf31b1c33c459b8d6a14f40f888530ac2316c52b852b047618cc31b863b0da61adc324861d0c5a1b740fd820d027605a40aa8a5d0b362a341198b8094bb15847ab8a5d092215b459f840107562d3252ec56d167610041d58b4894af1ad462d8a690ac2295c7ab8a650da9295e2b68a5708020eac52e4c5b8a7a158429285570d66299636386351ee11ad60f885610ad61ad45ac85250a723d8a35ac1f10ad629ac295856b10a6158411d86330da618742af8c6d04ca072c0e08a6b187a316c0b381fa8ab3214c2b0856b04ce097c5ae855903e208ec319863b0da6192430e86b10dba1ad477f8fcb14ca29ac0fd813b09322d5a532c56103e208ec31b86b70c5a18cc369861d16ba214c7df8f3302ce05540fd849514c93f2e2b0856b16b23d5c546c56b16b215b45a28401075a2d4235ac56b04ce097c1168c6c8ab315ac54a826704be2f645ae8a8d152614d47e586430d6e1ad42ac4fcb81d609b2546c56b04ce097c4298b5d0ac2282c0f6823b0c661b4c30e81fb027612645464fc98d6e1ad2336c6c70cd93f1e29581ed03f93f1613c8bf48c7f18fc11d4fbf9ee218fe135863f0c653eee0f681fa9ee307c4127823a8da31b4c3688f5c97fb2fbc2558bfc9ecb3efc7dd851b0a2215ac0e782650446073c2b58fbb1ee21204272816106b2007c7b28c009f8702747b24fc18ad63f02606c52b18193f06132822904c13eee7df81cf1f063ede2b680e5179530360f68fba97973edc5e380e917952f4660680eb17a13efe0e88fae8c0b1afc30245ff8d5e17fa7dec16702d62dd22edc6af0bb53e960b58fa49f7707ec7a7823a9f731b4c3194fa78a5607ec7ad85568bc73e9c2f14fb781d603c45f446078c0e3e9e7d381d69f4b00a402646018d82178a2fec56d17da2ff42378f2f17f5172e0c981d68b7f17f430085bf0b96175c32a8fa500a1194635786509f6b180433e86549f6704740ac4fb188de0a9417a4faf8aee15d42784fad9eee2fd27d5c05f03aa3ea62f18fa78d82185230cc5cb0c3130065f18c0101f22f1a5f1c0f101ea2f8a7d2c00305e13e8e26989b69ee701547b94fa18396011c10b815e9f3f15ac13c821704bd3e7610182671f293e6e30981d49f3307042b5851b0a220994130827904453dfe7bf85fc97cf3ddc60180f117cd3e5e0e582229f2b075430981569f271afc2fe4f918af615dc7c7c1b7037601640e38f8d8242061a7c5c6bf0c9917162e2865105dd3e262b581c11f0f09fc1304f718a36144402382231ee13e1613c82609f0715ac13d82609f0300ec0364f7f8d7e175a2f5c6c10bd5054602c81509e3f016c78f4f7d8b9618027bdcf2f073d3de636a869b8d8e1a6a0a8c1c7030505260a4800f02a13dde2b680e580ae03927bac11d02ad3dce01c806c9ee315ac04182649edf0e4405e4f6d808e072c08f81609ed714d42cc8f699e0a15527b3c0110046051a2eac5990da21754361c6c30ae53d962b680e780ae039a783c5351e0d18c62d684d90b49174e2e986309ec708ec31985d50d62155a7a7cf4f0c6504a6094812b0a453d861c186730ab217462e886ba9ebf14dc2aa4f5d8a6a3d4a7a2cf450c653d6e359861f8d8e187a2e7c6b50b9e190c1354f5983a209aa31fc5d50c7d3d5e29e859a9eab040c13646298da618a27a9c5630b351886310826d0b9e190a7a8c6d11e9f1b4c30e4f4d83fa04962b981250c413d2e26385909e9307ac0aa820c8cdf1adc3374f478ad615042d245f38ba217ca7a2c6d30d613d0e04781e69e83173c316820e9e7b3cf42914f3f8d6e18820eec1e503ba0222273c4e70b213cf600f802108993cee0e281809e730fec26582d706853cde2128f358d6a1adc3404f338a7a092c1064f31801a00841704f2f80b60d3c15783229e5b02dc00f814c8c2717f435f86129e5715ac2d88f2984821642793c07d021917c635285f0890701241a7847985f211e424185229e4b020404280249e47149c22f8f218ae61a34092c6b70d91048e09181250a453c7e1a883229e3b157c06d83be9e370d640444f1987f20d2278bc0d7077d3c561fc834c9e27042c08685bb085e1642788c57304d61b1436386408cef0f9c2b3830f09720f3c2b986770da61b0a787c1c9030512c62b384b9061e12c2786c5250aae1164785c6b30d171b1c3454f0987f216421e8c3e307a13c1e2ab85991e0b1ac4781c6d30da1156e292855a9e03149477fc5390ab13bf62b481f1048e08e22aac5250aa9) (ReplayFast.packedGroup 6 0x11c0b04165808e05920c3c059030d060602c8180830701640c1418580b206122d4c56b0b5116962b585a48b4715ac2d145a78ad6169a1ecc56d07b10f6e2b683da87bb15b41ee43d78ada0f5a17cc04905f101be02a806e80db0154036407380aa01ca235c52f08d50e4e298839281c7015c07143df8ada0f7a5cac11517292e4e08a8b92971704545c54b87822a2e1a5bcc11516f12dd608a8b7496e304545b84b6b822a2daa5b3c11516cd2f662d7859097a3132c2c846118c461aa43084bcb848206ca5c7c08b00aa01bc036810d0216133c0d685bb1e112e0626781b296fb2df472280f11c452df607980f71bcd2db60c686078c0e05ea578c41b06e20f7214cc5810b1e0a4a148c2990b060a42561cac31f5a0942561c51b0a22088c12881c10ad63e12555c11501ee2daa128cf7704a1282e08a8b809073047c0e6804709020582326c115171d184e02c8f0e8bfb04545b645c583921392191c11516f9094608a8aa116d9056e447824b114d045632681151f123eda08ac15b107204520adcf77022a2a4c6008a0b04a104567bb811500b62aac326815b0ada15ac5f68bf10b8a2fbc0e3826104ca061c13382030046184c19145c59556056c5f88bed02d615b408a8f2f17f60c342e28be70bfa3ecc2df830117fd1716326856b0b8904567bb8aab0c9a056c2b58bed17e205ac561805902a2071c0c3818904c2099408a8f9c9587056c326856b04a217145f74aab9f321932505c3591f7d19360ad864d1eee2fda41ccfaf06a63efa326cf7702b620e2128c15b04a1186e7c585d68c2705ac5e5415b82b603c45f045c5839e0994101826104ce184a2b0c0411edd056e56185750aee13c42b0856b1542073c132815b1f7e085c555415b9586056c1ac835701ea32622b0cac30aea15dc2788a0b060217142b685610ad6134430d8245039e139424b848f092a2bdc5788af50a4e3c1a30dca0b0ada15ac079861b083610743264a0b958615d42bb84f106b2282a5e5c0870102061c0c1811503123e52561c0f301e22f2c7c48bd895570d5c6394aa181e603c45ec464f8c9e196e360865a837b01640de8088863f016c18f465783c6022230dc0f301ea322a2e2c5c50c363efc7d786571f122f2a30dc5750aee186c32b8f9909e1186e2e284eb0c36195c0adc56b039e098413284e504ce080c236847f18c631140b5815a8caf186c5f180f31f95186e2e28aa10c363efc7d7461b95423ebc5558aa10ad617140798c89039e0984272826708da2b0c6258c6905ea05ac32b81d90c7a186a561c29d054a2ea464f4aab954215b45f1856b0b8a106c20e80f31f5e19361808aab039e1934177829d054a2ea46424aa181e62b0c5508fda9797037c5e54aa1958615b45f1856b0b8a106c7ee80f3154232147c480e918392aae2b584e508da2aaa561c0f3158603a45e88c21182d2f467c48c88975315b45d0c05b06452b0e07984eb17ce2b0c2378c411f1203a46054ac38b8a2f8c2b6856b083610741808aab8c9a0bca550c3010b8a15b45f1856b0836107415282ef0c9b193435f866306c117165f185750aee0d64278856b010e03cc5f1835519062f8c1ac85750aee13c42b5808701e61714644826104f231ea2e2cbe306b215d42bb84f101e62f8c1a88ac30b8a32147cf8c768b8b03845618be306b22f9c5558301010e021415284ab1542058408a817d0b8a1822550c301092e2a82561c0f317c62aac1a880870ad603845618c8504c209e463b4ac397c60d6428883550a2e12340798be7010e15ac2558ac308de3f62555cbe306b215d42bb84f101e62aac5498bfd18a52aae0798be306b22f9c1a88355010e020428b8511091a038462b8aab174231b46298f8917a12e860798ba91f1203a45d04aab8af215dc02e832906922aaa62bc56b18ae32140c181e104c12aae2b58aad1562134c5554fdd80b615b419182a9002e0c7c2bb81bf0112023478a4fbf8ad607347df4c6d837a31b27edcc891f3e31ea610cf891841320e641826104f231ca7eccc4104c209e461e4fd7864a0d727bac02700c531462ed86088c2705ac3094c0386020bc2309c6131ee92ff67cf8c5084a309445fe8c0294170bac5054c6388fe318a0adc15b0c27184c0ec4fd58abe08c2356c6c70d5a141a7e9c24911493f4606c80b69f9f05a4015804c9f9b176c30b4fcb8732320a7e2c42106c13efe24084e49f5b15ac0e082648c1719f43054f8d80b23e327d0c121036d3e0614b82369ec718f432b4c6d80aa06740c14bf58076067c090814697d30a2c11b4a9380b22a4a5e3cb5d04e12ee613c822696b7047c7d04b4980be013c546c5db0bc91ad629286b482df05bc35c47f983a609c2301c24904d505be354860302dd09467bb82508c6b1b542acc6c70c6909462ac88530af615d43fc8bf104a22a345f48b6d02d62fd45f6821717ee0a5c5e380cf16912a365b688530ab22fd45468bf7107303dc5e3425184a22ee406c8bf48ff32db46368fc518da09445ad85590a3614442b58bc7044208a4115828b17d2033c41c8805106e1fe40f681fd0c4e192435e86b49ec300fc08f8eff83c2051a636ceff18da03245e380cf17d23cce047810a8bd319a431e85e89dff15ac0e0826098db09445dc85590a3614445fb8b4901b208825a4c56b1691179e305867d0bcd18fe04681a503cd)) (q (ReplayFast.packedGroup 6 0x35162c6858f068533ee1fa83dc99eb00f40374ce1863e2e841548f14993f327c67080f319a9327e07880f719e9322e178861b00a13226297814c80670cac019806298f700b417f82f118eb186c0274c578026039a629c41318a30dc41eb4c1d8a921692600c46906160b8a367c37107e2101c1eb46c1813a038a35fc0330662018a0d1c5d700a105f60d186bf02fa1b0471a80cf1bcd1b3601580508d831b340bec1a3019205f43608c7b1e651b060be81a3011e032436780c91e660a2c0798ed48d7f1b0435f4b7d83521642360c17d011e068c0648cfb021609fc36046cf84fe042a158c2b30562148a2f3c3f906850a3e14782890b21068e0d18c00885f137c2d1422586ca0f3a0dac39105c9069e08b8fcf1efe055a0d1c6cf02fa04740da8b7d0382068c0d38d83085e05a471c8e4304f208946c18027011e079c0c48c8902f63144027442f804e01342eb8e43038209e462941a7834607040d381691c72390c13c863e834f068c72181c104f218fc71c8c1d1f9d068e0e0811501d203d462b81690bce31d47478e6b1dd6023c13f81e70346069c2778591085e04422f3c6cd04f203c462b81691916070404781e7031204742f38d7e9917327c6454c578d9a369c6a281c104fe315a6d3cd45191603a40e08fcf0bae314c13f8e6a9a8b03c40e0827918a6175c7e7804d004e35fc64fc279038218fc7004c99860e0be262bcc530bae315a645cc5b1d1d322672682fb06020c0c7248e47054e010c23482e505c60e342768348990b0a142c84c838a9216bc20785a686c3177c33483608d9b03a436641b5836a33ea63dc28b1c8531de1f185cc98e7070c0f34c6d88661642620c5b10b4930861fd85908c0f0a7c177417d82fa3b040be86071d69305e0e78f1a967f17b42f2460782fa305c721417d96fa05f47208c6d01b609ec59f45e7804e179a0bec17d0d9e181c0748e3f1b0604740c6817b0c12176c6f38cfb02d6009c067804c8da707b411c46078d9e05f43698e3f1b0604740c68cfb02d6181a369cc210da505f65be817d1c823104636c0e91cc531a6011814c98c7048c0a64c4184f6022c06d810a82fb05f4600ce3f0da703c470741af835e06b42c8427d84fa08da0bec6cf1802022c0be816b0d7f33ec0748d0e8d4709f42c8462d8b4213920becc0101161b3c08e8b7d0d7e305c67d817d1b4e00e46f380cf0da6181c71c81890d4505f608e824501a23e942eb8f930c0a055c7d9817d0a7e07c411d86370c5a03ac1074c1d98a6175a35fc6bf1c6930063678c63183a1b3c08e8c69182e33ec6208da700723002634c6bf01b638d260ec6cf183a318e0b58c1719f5307660e8c1719f6379c06787e2988304740688fa50da6175c71c86050076310260ecb7d0d7e307471a46cf8d9e38f260bc0e91841097660b825c98431b3c35f816b03692db600a81468d7f1afc367811d16da308262bc04d004e364a629c11d1f26055c101825c984303c46bf4c0180da062430346bf8d7e1b360788df08d7f06d43678b7d0d9a3084064811518ea300435f8e8e9897176c0284c4586ae2e3e15382f88d9b1b3406b86cd01b62e3c01d808b023a372c7d285d70c0a3106606817a971f1b4c0788e008d9b1b34620803b022a31d45c74c418d9a3a3c369c18b0da5308604580c9183b09ec0854c17839e168a606c18900d9302e2a485a2836b03c467341b1836a16340d84c01823a062c3034bff854e0c1c1724bfd8076022c0d6806c97f73c8422e46a38d46052400f80bf1e7201d25fbc46905c92fc615382e48da70464015817b18a201322f3c05f0bce05ea156c5730c8e09b2155c2ad0556148a367c0f11c111b3613d808b02151b2e2d78549081e168a364c6290c391b1e350868308491b1601881931f551b060798d448d7f00ec5c746b78aa2089a112ce3501d6379a10ec21d0a2a0892357cfb505e111e6024847889070abc24146ab8ac63c1a354c03f1e591a9e2b48c0c8d4b15a47b846a3807e051a34fc5631ed51a362b18f568967159425944af8aca12ba256c56509590f3e2b383ce88b7149c22d445d8a4e11720ffc52b03fd07f629581fc840314ac10043858a520e121c4c52907110e1e2948386870714a41c141fb8a5607ea2cbc5630b2d08e62b4823887a7159c1e943d18ace0f4211fc569047d08f62b4823c847715a411d43818a520e022ccc5630b3116762b1859c88bf149c22f44578a4e115a22cc52708b118b635b862c8d0b1adc346467b8d8e19ea306c6c70c19170e35785c28bf71abc2fd45ed8d5e17b22dec6bf0b79192635f86a28c8f1924323463b8c9218ea313c6490c4d17d632485f48d071a1434146738d0a19ca330c6850cc11a66354869e8d2f1aa434b465f8d52197a32cc6a90cb11a3e354868e8a0f1b4c28346958da61a6231ec6d30d290fbe31e83ee8cd318f4334467d8cfa1a9a1b3c6a506cd170636085c08c971b0432545f98d8217e22b9c6cf0ae51a8636685728cf71b142b9466b8d9615ca2e6c6c90ae5141e355850689871a8426143ef8cf60fba1b3c66b06cd001e2e680068b93172400345c78b8e001a2e1c5c3000d17062e080068b7b16f40034bef838e061a5f6c52b1f7518c62b5863097c3016479d431b80b60c6a03ac05500e901c602a807082bf011c0af431d80b60c72190c05b0641058e023816282c3) (ReplayFast.packedGroup 6 0x7ea7e6cfcd03ad1cbe0248ce519b233b466e846f02ce1cba392c725015a1ca283bd07701920e9470f855f20f641f683e907f198a032c66f507f9a0e41f683e80cf01a2366a83ecdab019a37b283dc013001202f283cc0cd1c39387e03c810c9a9333ac1038d489b9f34f470f80cd1b9d41de1d986dea0eb09ac36ec6470db941ce00480150996133c0a75071819e03446d05049a0921b7a837d0291f8d41b60258d06a0d7012470d8d39019e39a2742c16b02d23a12834c16b0dc5419e0248d3902d63afa832c009002a053280ec5892039000e001804e8b7f16fc0ac5063822e0562625cc4b0ccd3c9679282f8a0c30d5c17c442f8b5a10ba82fc08f04fe10c4088505d8a96169232ec31309aa19f432e505b811601b282cc373056a148a629c3f5062e314a82bc2dd007e11aa82ace350ab5414e0848436a0a30d4c15a831ca09f338478c504d8d2a1872825c8850f9602b447a50498dfa02b438750478d661a2c22b504589b2151c2d1503b86d240ce2a885228e1312f43844f298b763ca2816c2c7204310f422b50078aa20ec46c54eb589ee13e48164da58a96095c8104d8b86e20f5c7cf839e8e130b1422b470187c610041e746fb807a01d237bc52b20751b1e73f817c832b15943b0417d8e0605f41d581950e4118c62a386308cef09142d2417d832a05f439043cd8326362a1d7c13908bd05f61d2817d0ad21c5c1d7871107d214a437d90470d8e1c2402d8055003a002c1ad870d0932131c172834682fb19dc3808eb50e261bdc02d805700b205f403b801900160f341d283b3021a02e437d8da50dc13ad62a18713074a1bec2da81f107fe1c5c38883e3080214a439185a7048a3fc26bdceb51b020c9c6bd4eb586520cac71446f780fe006c0af46778b6a1bdc03f8077200e403c1d9858f04ca043414a45a99fb6109a0cac1950e0112c61fc9044832b1bec0ca84b1204e1c5c38983f7208e14e42928569208a1c341f3855689631bec0ca8eb50e2e1c442dc84b1208a1c32258d04703e214942b483ed0d861a5438e81771fe20914127872320661c4c1b2867709620ffc26885a89d6b1bdc37d819500b6016438b83f107f21c740bb87130e1a0c3c75a4fe58ce60e020cac6fb0e020654813871307c614942b48fe5208f12ec38e41958dee1c0429c85250ad2015402c871107d21bfc2aa86b30c3e19ec5f681950322362a3c4c4c10f11410e359861f1f8d1bde37b9042a08b131c81b473b89721cea821ce7f0df5410626885a4a07f01540058059003605340dc503180aa01640db81b1099a404280dc4591d071a3c3114e7f8482015402c81e1203538c60f581fc8def1bdc3814de39e7e2fb26d2c05900ae1c740bb8de31b4a032c71846f7a0621bdc00d81890016051c81f807f0036057c02c8e791d0639fc0b58d189d07016403f801b02be09e4741503f826e1bfa81ec1d109e11aae292824f0d5540ee0928bec9d073a0c38050398d66187c5f6503780b601541a45035887a1162819c05b00ae102c1ed503182ee1c723c4c4bb0f113a0e7418df7040e39e2817c3650705409e02d805707e6409a259c30f096540b61c1902b83fa40a63138674a04f0dac1ee50258016006c0a35023804e0132810c5b10b4d407e12080550016016400d8f2b203b32240dc501b899206da80cc66b0d1e115a80bc699095d40562218522a02706e4808c00b00360532707ce0f095d403e02d8057201b0dc420a83dea01715a433d4ff18ad23fc2804c53920113d067a086d6a013083c2e9c5550ba61af2803c05b00ae40161b883dca00707f47fbc6271fed4006013804f1fff2a347ba4ffd8482078414d4f719ee20e027fdc58f05353fe629285550d661a2c33d84fb08b13fde35e85549feb071409381609fe706fc7f74977931625f416289769fe312ec0bb86c31f7208e2097c12d025e148a7f7c11f02c116f608b85bc99330a9c64c4fed811e0a2c0f34feb88de0bca7f4c3f51c7d3f9e29d85989e17023c0444ec59b9a0c0c6e34785851609ec76246d18da21ac23bccf0b0aa91dd63bc8775058e1e123bcc2c905861de26b4c329064e35a277ac2c5061e3bd27f2ca5d1e013f8e1ab85a29fc30e6415985a3090e0be27efc03f01793f760e081e69fb71a0c3504fd988d205327e5c5af0b45077e0ef8241099e01a40db45e38326178c0314f9f869e3e7a6d1cda307323672724c3e91c9210927dfc3a107520b827ddc08d00e13ed679f86429f67093c7808f051ea53ebe21d84589f5b16d42c840c187ee164205dc0c1001a02ea7d5c2b907013e7e15782f89f3b1a1434e4f99898a1642174c4c90b210b7e16f801105d116ce2d985909f2b00f419d82a905c13e160f5862703f53dc633986a09edf10041f184269ed719b434584570a020e027abc36b07253cee16b83929e5f15441cf4f2d83d6092c1074f1b85ae11aa787c55104413c1e1ff83d89dd719cc35d85549d83071c1304e638d661552726c5b90b21392633f86810cda3f241c184f70aa9390e72181fc9c8f0ae422b4e45888e11140124e4389f21552720c36b07ad38fe1b883d89c7b076c32b43d387ca0f4a71cc4e1011138d65ae826c9c4715242d34e0f8d3219aa704c57309e61552700c4150b4d08fe0f6823e9bcf15547e4869c9b9710f425943d386ca0f4a6d3c055011602226c1c00d028d))) (q (q (ReplayFast.packedGroup 6 0x10543d4472d8ece0bec00b80091b6e1c9c3b38cd10e5a36fc6e0cd3705fa34ea6dfccff0ecd1cb617d801700121cb46dbc3911b5f123c1724da382d23a42396c3010e5933f606c8da28e5b0124396804b0dd203646764cd18ece1be46688727074e368a668c767009236ba663c6b30c3e38c23b3ccc70ece012466587271b461c9c3b380491bb2331c1d38049199642240238dbf05f62fdc6688db6998f1d9c0248ddb1b3a10c40758dac8ecf1d9c3938cc719f936e60b5872c99fb0bfc1808cfd1ba9368e374804b0e5933f667e87ad1b7133f60238dc119a305a43964cc78ece0c046f08da1086233f265dc3ab20ed1d9e6688767075a32e466282fb074e3c7465d476799721d9c2188cbb81d632ea3b3ccc5197201e407b80eb198e1d9c65d47a38aaa141c358479f857210e4230879f0f4612dc22b4727883a11dc3938ccf083a368a6d7ccff1a71368e85084770e4e036469d4d57887a12dc22c4d4f8ab61bc26a4c4ed19cf13bc2c88285046d1c9e3938ce719ff036485047298c3e0802393c4770092376423b82ff1baa1ca43938cff20ca36e267fc0471b8205a46d090770e62156c35d868301d610a267ec0eb1b5d1d4e03c87528e4f011c6e0907705ae11a46dc81690e621c9c2ad83eb1e6d1ca617d82ff1baa011c6e0907717ee36e40b4872899ef036c70f4cf181d63562673c4771b9a339c06b8e1e99cf0bec83b8ce7019241ac17f83bf19df0e4470c80cf1ccd339e67386de99db3b8c675c2ff1db9339e1d386f8993f3a840b58ebc97ef005c0048bf68e531cc472487288df3004c00480be88ef0bec83b804908461be469c8e1b210e11dc6e483911e2e03ac73444778df201242118d39210e3b9470d835b0152327c2ec85dd0c02186407b8ed319ce3644675847720be037223bc42300921be469c8e1b019a02a423b4ceb8092011c751807900123afc8338c0d03ad339e0248d390052018264fc0491a72386c06680471d463f3c74687ad88d2419237cc76f0606108c17d907700921eb40648c9f1c3e1be471280cf1cdd33562978f98993f1eb4064876f084601e464f810d1915327e06880cf1b45322e0248def019a36b262bc43d16c3411c2ad47ad8ede0c0c21182fb0092005c00487ad08ee0e9c5b082e518ad2d865b083030092315e71280db01d639ba5b0d0430092011c06d8b611c0e03ac72c4b65867e2df25b0c0db08d211842978049002600545b08def1c5a0e6c1ca852301da388410981f696c314bc06d8049002600540758e531cea05a41cd8395034e148c10181f688ef0c0c211835b05f641dc37886e50ab61acc35c86b10d161a5c78184770dd60efc37ac3690ddf0fec79d447788ee1bb437784d109b21bd429a859688ef14dc21d847708b605a437146ef8092011c2a6848d0872115c25b86ee8f5b036436f47ab8a9a127a3b7c42300921eac06d876f1a191eae024842300f21eac0868d0c8f57108c3b7c04901d633923b3c27b02251cbe06d810c8df303641c883be88470d6c18086f90b7213a417d857f0b0216b462b872f0ede108c3b3476f80f2011c6918cdb01d6340c3a9c0db0225108e1b883c10ea60f542118ced0ede339a3a9c0830092355c1cf846f0aa215341318d490ea5108e83b80170012108c1d382e5091e03ac3d5846f1a7e036c68a47ab8f5a1e3c645855a88470f0483b8079077e044c1c884231a2a343c3b7c2a51f62193c188442388461dbc36f477384923d723b7c10301961dbc3b98b6516c2334c666853508de0a9432e84a10aad1d9e17e830106b601e469b8d4f213e0f541d3834302261b943b381031a151cbe17d830105fa1be42bf85810b0616e42d684e909de315c8219077010a38fc578872f19c603c467b472f80f21cbc1d381130e72335c0748cd48e7303c40758cee8e5f011c00b800905ca3e54247846903761ce43978cdb01e233c2397c72f08de03c467f47398f561e3c3d687390aca14a41f4855b0976297262bc085083633ac62b80f119f91be617e830100261be469b909f2146327c0788ce2a147004c004836b07e63f441c950a18026002405b509f85fa0c0467182fb1e3a03ac6854cf3854a0c4264fc0e719ed1be618082fb0df2327c84f8d3d19be105462b8cf2a13f1be417d8301193e3c7484f841518ae428466b80f119dd428618080eb002603a40738cd4a13f427c6754c9f993e34f46758f1d213f03ac6894c9fa0ee0efc00b800905ca14bc170909520860214041801308360fd42c88c9f04c209cc13b80bf01b9327e042841b072a005c00482e1213e0f5464f509f8026425e0718cfa99171aec3418c8a8df31be4821c0850ad615b420d8b948df30bec84a838d212e0bf41ad90770df2410a84ec6b32137187c0fd5043a0ee0e9c11b471982762fb2385d0430ab51be6298859104821c7c37e86f90e16156c16b86b30e321a2c84cc13d097e117a84bc3010026337c0718cf381e233ca84ac0170012131c23382e2a12703ac6834b3f80c22cfc0585091a10e34e2645c3e9084d001600280011915423e19282e6875f12fc1d7508d86063892844c0492112422e18083031ba142260248cc999960bf4664508786020c0c76c50858bae3e2c1775083802e002423382e4a10313347954e9d899a164273ec0ad071131ee14f8c7a9a4b01240238d251cfa05b474e507f9d06) (ReplayFast.packedGroup 6 0x199483286ea810b02c42f686f9012a082c0179049010a0e8470f838d05f6005c0048b710abe0ce417184670b3d0ce602e82fb212a0d22042c6f90162082c2f69049071a00bc18082fb196e0214023801717521dac19c8775064a0b5c70f8d030abe339c8328d051a02059c2f1477585f60ce43b58017010a2ea437c80b1041617b4824838d005e025400482e3074a167e227830105f632dc0238e1f1a0611a46738d011a0a045c0b381930282167c2fb4339810a005c19c831c8ed71be42f6862d874241222e7c5cf0ab50bd617d8095010a020c68782a517ee340401a8117000e3d8c07c80f71f620bd46898d091a2a11b431647399fb610aa2f6c5ed0416036c00980e30e711d4e3d68d008ea31434284839e8dd7011c2e086eb0ea2047408c8d168ea3011c69081171a311bae041801503420602373c14708d517fe7e082508bdb02c437c820b01b6032407585eb85fe0c0401480950092011c3cb8e5b0f5a395408b81691f9e175c2cfcf930b7a0bb40ac426f8b5a1642105c6f9041602c41378cdf060241e2137c26f04161be406680a920fa10c4211c0f91a7909be10580c90df202a470f907c841709bc66f80f90bd609bc0588d3b05fa34dc0238d23009234f4218842320ee1e941058751043a091436887a90b42167c69f822308de147c24687a0841741dc3d28d3d19be011c6918049040e082c69a86d10aaa1ea435985a10b3e1a2c69f846f0f421e7c24645eb84de13b68498cde88ef005c004833f1d0d09be05883010092011c1378ced1d4e3f3c3d68e9084df176413784770df202c41808e1d012a0bec2f586010052005c00484ed05c235441bd8dc11b2913b6192833b00c2365223bc6f901620c0470e8095008e3a9c2ec85d700520bec00b80091dd20a942de8ed91d223adc5fb8469071a0b8c7cc9073069109be05882ff06023b72058c4ed0092386c058826f086211da137c4ed0092386c137847781f23b92137c4ed009202c470d8ee3008e3a8c1ff907708ee1e942f6826f048a081c10e875084df012475f80fd1da609fc3b5826f16ba156a2f6ccf9009213b477183ff08ee011c6dc8ea289db0bec2f68cb70df233e405884ed00922e2c06d855f0f5a349437380cd1c2637fc2ff87531af917fe0248047019a381c06d8029022e1b1437582670bca17fc0ab820304611d4e03c800902160434036806f08660d0479446eb8326017a373ccf9016213b402480db0dce41a470980f70f0a1d4c21880f91d991b9e02480471c0e1b9c07b8eaa8dcf01240238e0704f61d4c21880f91d5d17b6058807901b6043467c80490162036c7108b8b00f210cc21a85ed0dcb3e542c845ed816233e437c855f01b617b406686f10dca0e8437346e58ab61acc25a82fb098e13143ba86e50dd60fb47b545ed8092423471544ed8516157c0d5c0db046d02c667c86f9009234347348c0d1cc202c46a88cfd0356012460d8b8b190a0cfc7d242bb89da3212058c0491bde02540238e590152322c01482fb002e00246c385ed0bca017c0308189064a2db47298fcf022e17642e085eb057602c4737837b05c117b60248def012a011c72c80a9191600a417d85db0bda3f3c0588e5306f62fdc7d2ce6f060639ca606c6f91a1a33e40248def012a02a464580471cb23e942ec85f90bd6180401480b106f639cc02380491cb205ac17d8079002e0024181879717ee0b841728e53064a113c08b8061028230346c34e4b883a3f42686c0491b6e34340748e4a9a1b33e437c80d11a1a36fa743c38d05c136fe7e887149a4b36fc0248d2502d23a1a644c049001200546448c2e9a1b0eb436f4b6d80122db267cc04919ca34e467c80eb1a193f4621084769f3301e4004819f00d93b6608e85c099f3036c02480790026042c13d8d4301e6038c67c4dc1805e02c26dbc01301c533fe00b800907ee36da59fc02f167d1d1628e83928e4f0fec1b483928df31c9c37c80491b821be43938cff0e8937460248d0b9a16344417e8d0c9b83370469c4da199c632e617e8ce88e8b422466747278e8a0c0c39380491dc633fc6ec40638326018a3a2c0490df21c9c76c8cff1ba11cb635c855a8e4f1c9c18082ff0df203e471446f98df2004c004872d0e8a1c9c07c8da0990b020c03c828d03ce2df62778b7c851b0a3464247458e8a0c0439380f919711d163938745009203e46ce4f95850e042a7c1c11702ad1d163a286f89ebb05dc77e45d18ba2156a73ac0490a3a144c1cf46f980921be41c88e71998a37241808dcc8df31c9c37c80f91c391be673883010df23312738c0490df23722724c5210a2a0e7a716c0831f060942710cc971bc30c0c6464ddb9d06117a0d3c169034d36fe0e8816b1a491b4636886b49b6f0fe417046158282075c2fc86149aa301e4004806e99fb01e4004806c996f005c00485310a5e0b923c6cd51065632da3b3c3e5205d1c9e393878d0ecd33be7fb8fc699a339b41808e688f2f39bc1808e708e8b0e443a2478d87421be23a2c0d920f51cb61c880d901711c9e3b3872705f641dc3d28cd10e5a1e8429b85550d66187c336879705fe33f43a283bf0dd2387c6774745874e1e341c2850503fa1d123cbc767002600247e8872720ee1e9439687a10a6e15543588f030d6619b46688767008e348c69e846f1a760bf469b83910f1a0e241f285970f2e)) (q (ReplayFast.packedGroup 6 0x2392766c4d120793b1601d806e9d7f12e475bc5371ca53a1e34886930c4e19cc74381fe9d6b07440d947939d6a1e4a757c3711e5d3aae2478886944f134c5134e878a0a0e1a73ac4b9096e2c5a737c5290f09398625c84b711cd396e18e8e5986a613c272ac13b1f5d394e29585569c970abc1a7831c9c6b0d4c2724e2d896e19ea711c3651a9138862b2843d096e387e79084589c2b07ac84e4e1381b6088a708c1cf09e11536221854d0a4537be2b58dee9c173f1c0fe81eb14e5381e67f85549c0707a468b4dff9eb6156a6f9c5630e711b8e02d8025016e1b8a6f7c5490a4537a6073807d00422e820cfc19f069937461d380b6991709046454dcb8d3a1a148104dc18a4a149c5304dbf8b5a388a6dcc24718011dfe00a877e8ef700543bd4765802a1d926dbc24b180136be05481fc9b4302b40fe4d87896e372a6c0c237185135f629e824b0b31354615a8ba09a9f15342464d498aca110429b87a29a4f3d3c3694d2584921ad47a286d29a433f1c7ad86b48ed70d4c0e4818700462e8236bc76b0dad347e7a885988f271554359861f0cda1e4a68bd09d0ab5345629a8de69a271acc2ad4d118cf617343598f3f1c85343e1d980ba9a1b157c6834cd38096334a684c3b314c9340e7628cc49a0302b43e94cff8e521aca67ec3750a4533e618582e499ef232c46688c709a61a7a676c0ad0f7d33a628e80a699b70dd40534cd988021b422d9c52d0b65335e008814c998f16dc21b4cb78a121642655c3530671322e2968fac990b3cd42ad423f847e3d3c5f64c4181060092606ccc71e01300671a8f0097ef0b6c5f0c14508d52ea6292852914992dc60f083388f9302b43e446a784921a9a3a1c0150e851c1e00a870696db40a41004b4988f20e7a4bac1030f711eb603d8187003e038a3d4c5410b4d1e962218d8a8f430724278479f8ed618da3c9c3830a0a07f23c7c5630a6a155a3c2ca5d0ab51dd62b4856514311dbe2b1856514d51dae7e486b48ea70e747f0474d8a7a3eca3a4c0431801018e2c2901c806300c4031473b896e40b2398c53120751c960e08f0a804f009c5a446f98b723ff2378c24b0d1918b62d8862c82b311ec0ac46ed89821cea0cac56903291bae2d690448dd316ac7a346e5863e0c741b586e385520e4a36fc46f0009198e2b1866a8cb314ac2b4866a8c5b095c82e45fb827212fc7d745f7837e05922f6c01f001a05322f5c549188116fe08f8162800b00142df45e386b2168420d459f882a38fa238c03f017d119e1f283ed11c510d616482c712e910a61b583d88683112c01240858a6a021219cc5b909e10c1623f906085eb049c5f042ed86a20f5420d42bb85760bb442c813b10d50bb609b813911090aee41d884f027a20f2105c011016d0566289850b0a2e147409481bf02c102c601e806c80f312f422b4071897a3c32030c46f02b10056105801519ee01c405886f900c2335c6df8ce880c333dc054804700520c0403c8e0b0f5a380c0b48df320e23f3c2eb8f93008e382c08b815905da36dc6f480970b7900560388015016201e403087ad19b10186038801505f6082c5b580b100f232dc67f855f0df20eb46a48cdd008e336c0b386e307421c9200ac2fb016201c403c8cff196e2dac10586f90152020c02380170012005401483011c16157c17a8df320e20c141db82e505c22fdc22783251c0605a408b8fcf0bb218042fc8061028236040c482bb1c2a062c0c08e10860b01c4058830105f601e465b8b6b04160c146a48e14860b01c40588301008e41a470542f599fe32dc21a909501b62dac19c40799b420bfc1808e2880e302c4024807100f20bfc18082f501d61e5c21880f91df10bd610580b100f20c042af86f9019a17b46a786bb0d0603ac21441d587f60e4a03cc6f90bda01c40ea80cb0c5a01e40868dd080e303ac17d801700120bd46d783a10df2082c2f68071060a119c2af8470860b0bd4105855f00e20bec2f686f9060a03341a083a108e310a479a8d4e8683005c0048dae860b082c3d682f50abe01c415c85ed0092011c1828d271a3e196435c8e1f0862153473a848d09d6156c69981670e610bd62f6859f0682387c1d0807105721be406683050cb21ae4023820b1a4e157c05882f508e215543c980ad0e990d0617d820b068232dc2cf855f00e217b403c86f10dda14dc2aa86bb0d0610a467f83a1086a420c372459f8416157c03882b90bda02c437c84670de21bb429b85550d7219642f5830488ef0f941b2838088531ba407c842888cf033468843419c5a2dc217ac78f015a1d220eac5ed0dbd02167b4859680e317b437c8017001201c40658e4b0dd23efc2f686f9010a0b5c82440858df201c406585ed05f6392c374801700120e84172407181620c0417d8cb70bda1be410580a9010a0bd470f8b711956157c23b82bb077e3414038832506761bd468782a503aa419468041d581620c040238d0304161be404a80350b7a198c07c876f06bd01c60238d0300f2005c00482e300e2113c23481891a0200d408b8167028217dc2fd8f930c2e055c0ea820304ce08c217ac08501620bec2f6820b0df233fc17a8435196e4254716833980f21b9217ac01700123efc18082f5006a1d4a17ac30119560cec68782a506820c940238d0305f632dc67f809506723ce417a433996e210742db835f0b22) (ReplayFast.packedGroup 6 0x7840dd51559cb22e828a9d13d067145462dc81e10366453e5f78296a29b29a44dd417b895605ea310c62103f50f2e2ac86ad079608ea5d4c52b1751452e8978f0f2293072c0b05147839e139289fc35505f1280e89f8a02952f2b241238a969f6b09241364ec9a1a23ed45f64d339a663b2417f8eca99a333446835145a1b60f72894ce59063d44964bd899f06b626122a7c54f2172148a54ed12515391976255865c9f2b0fac7ca4e85a25234747428e7aa28704dc5f6514180f6098270ac4bb1c2929a650d817714d144fe5ac8177159144ee1ca839b024533f62a88cfc9c47149471150b983e644ea041c047010642e289ec07b00fa1392898c1ed1a9314946a45129a26244a289dc1f5004944e60e68160a26f08dc5055135820644ce1f59132953b2a741278a7aa2670d6c2154a27944e28a232fc4b90cbd44c60b681671a453f9e2a8837503ea148a5a7c5e30d6d2d062ce8fe7168210045a7512f8aa2088a896c1ed1a2d44ae1248238900f091c40351299d363a1469642ab83ee0aaa893c04101794496125824914e9448e04f80a10a4544861b982b69a4f2fb41248d26a23f07b40f58a70a07340e435a511d89d606ca88dc99f02aa2d3a85cc261043933861bb831c862b3c6467083151e3d38a616390149c4b376c0fd4ce39c52338c1808e249d2704f485c4e8f9d023a4c2558e8e895b10f425651199bf603ac72742638382098a88ac2c92229445e20786ea8dbb1b742cc5115858e2b9a889c2c5075d44462dc82969ef743a47bd510f81523d3285bd0b708b10d0622483409f7f14e47df510d859e0e4a22ec4bf08b93efe21e84b71f7d1cb6396845888bb149c09e85cd0d0a3cfc10081fb0152140c22e8392a217131c1a6460d8c1a19024ffc4bf096e27fa884c3e90a4e1e12883c5ad0b4d44162d685a48e5b1a3c39651038b5a41726e5cdcb21f544062b390bc8f4714e43d14f4b8b5a3d2a87fd029070d36860f58da09f5b04f47d689bc88bb0ae422e50fd898e16ca87dc43d095d40d609d9034a02b159480a50f982721f5a87bc2c708ed40d67a38e83206943d609e90f3a0fe40d280bc66b087a405a878cf5521df3ed40fe49db82aa11d2199c30f066527664ec89da9c43149c71050ed807202f21c4c0ad071143ae0e485ea8f1f14943c74f8582063e142b950e986a20c7a7e8c3730a450f0e1e18fd0a1cf0c3415c8342a1cb19bc23b50e38ace159458750e18a0a431a815c0ad20561d9a7cac35b1f29437e1f583e9146d165e33d86d50b2d43762b1856516b1436e1a8831ca1b302b43b350d787fe169a32fc365061e0b0c1ad83810666197c3384f378aca42f258ac5391dd611da51fcf370aa927564ea84c10972278a4eacb0b097627524dccb15147e26e21e8c36507a10b86007802305c1430627b8e149ee314bc7b84e098aca43022abce090c4e07ec27f84f90aad435629c8537150d434e0f58539041943460e9826a952314d429c8537152128fe2608a3ea19f0fac1f18a38a19b0da46f74131888e04c27a6c52b1e992d162b385651689382635e8e0884df14bc262826ea19714d48014a01940212e425d89de940328042608b20a193432425c84bb13b943264ff84c1163d36be1b185051b5d41d683a8598a18f04dc0fd43c38d6a1e3c3588f0307863f026d7cdaf072543160998fa6a187048c0a350c18ac6159c5a350bf826e3d1a85ec5391ca542ee1f588ea9a23344427984ff200542e635a909b9e1a1acc281909aa16f13e483f50b58ac614d4859c4bd211933fe67f855aa16304ec42950af9d063eba4fbc4bf13ed42b648b84bf10dd24de09e813b126d2cde59b83e707c62c4a59bcb3707d62c42855c4011f8127de09e89f68897153c2258522a15304f409d893ea14f24441f18906a14b28ec1f38a50a14714943c2509f91060f8c4404d118a4a3442212c35b08494276753816b1a75425646386d78dae3f024f5c4bb13d5424e46083e3118542362928556a113155429a853712412c7629a85371639420e08187d0933704dc4cd507b896e12ec43550798cea2272839c8ed07d62442838c24b1e0236dc358841f1e061a32835c90b07d6239a834c8c320cf0fac45e506592260fac477505f91060fac43e504587e60dac821c043007e0e4a373c4c50dcd27de29589f6a07b12e425b8b0896e3131418f832106a62dc4373503b88023de2817c4c916e140b647883e311e51de625b877920413de677c8f791f81407625f867a9fcb3f94348492f827a04ec49750159e4240827fec3e507da28e21c1c0ad07053fde16383809fc31a143214fdb80860b927e8cd151df13f06269853b0b2d1e8e0f587a29f7f04e47864fb387ca0fa447f4fb1815a1e4a1c4d02b07113eb609d89409f4b0fa444d463d8c7a1ac27d1c1eb0a7e141a7acc2451eb13e6624788c69f2b040c39c4f858c8e1fe27b8c551202938562948f70945b02b43e046759c2a3c022fac3e91105035633a85f501a928267af8f011411289e5138a2c9ed33e8c4de4f5189a213c27a7c13d1e8f07ac0fd4f358cd61a6477c49d9896e2762373c02300221b9a77cc44109a612b258ac4bb097226ba4fbcf850ae5276e4fb84bf097a276a4fbc9f709822c524ecc4bb09722762373c2b505521b9a772c46b09360b826f3cde709593b6676c88e107d623ca76cc3ed07d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e14912922d003e142428780c7092e058470940c7a44a48b45b482030192024c297852d093e11b49198b89053e0bc432985f1018d48ce00980190a12143c242822705ee1c92918d22f03c20034912922d004214bc284850f0a5a14c417d82e5093e2e1417e8b89090a384a917cb6901d62dba916c52d045e2dfa915c52f0b1214c40dc80631fb548a67fa8ff30371489e11b8f0ea44b14b411b8b7e80c7008c008806297e300f45f852238b0e14bc29882df00860d2415482e4a4430d345d58c8d1c963dd41948c8ea43f14c406480bb021608dc60780d117791ffe3e688f7015a221a3fec7fd0ffd4876680888ca43348643da4a718492092c538521b87d2212290cc84d0206210a90bc53b0db9485620d8af1011125c605180e2928f251c497897093a312f44e85213801e008c172470d87ce1c327a2c0771cfe04423c1c4cb0f053bf67808f451df91c4638883ed07d21c3425887168f070fec16b91808eb7159c2b4875a8f03484c3c183e30f01484e1f383eb0f3148460f6902a95e315b4040805b00ae2bc2877c05500b215fc2c181b89a53063c0c68db29a37095c6414cb19cca033c70b4caf83da43ba656ccaf1a3632b40c58cb09a3706340c78d1a9a3305dc1e64caf995e34640c98d28a41f008c01081f6a41b13242d9474587f60b5c3a28f1aa06b12dc81a520b91620fa4456509780420ddc84b520991f60fa448852078ae2467a902c3e911e9480e45783e511592f662b58bd8a40322bc1f188b0a3ff0fac4584be1899a0b745f051fd837247ee046806e9817105460546dd84921b747da51a38492468c7da51f5a3ea29328fcc301185d47de2c4858500b201540db817ca3eb0b2452051f397ba31ec5ed51f180360164005805500c605f28f7c4bd213547b604a80c698d3246c09d885694b70cec67a49b3929e296c09c89b29337010c63482e4926f24dc4cd89eea3d704ec42651e982762152281c50303f5479e29782ba8c37186c1414f6b897e3daa8f2c0690375478e19d82e6a3c310ec80c5015896e40528efc419085d2fc6297853117e1477647d80ad1115476e09d903893b714fc4ed51d9848e3bf413581751d69475e054870a99f71b0467d467789a219da7b5c13d2135398e7b58e62a3ab148c24681290396086c0af51d3807201d28cfc13b213533f667e802483870d640e14df582aa467a2aec0f101d203d46fa427d8aba09f2362c2690d893a4e29a84bf1d25474612b905d0522041471c51cf8a6215b41f98590a39b14ac44551cb8b16163c0db49ab939226ac09d892ca393093c0f882388fe714a429587f28143027405083d8a38f07240c351938a7e05548c951c59342255409e893e94c304dc09c8a60a387470c50381371385470e09d813913510136015804ca38300ac02751bf9b0602da10cc16502c2086409451bda24602da026c16d009946ee7bb85fca37300348dc4d9983e208ea66ecd9919ba330a0a7c043004a0b4c0a751b980420b8a155c02300420aaa0e2c90d0f9a040c4634127824e07140af51b7919a244c08187d282b305647f9846aa36b0aa486d4bcb89922f2a8d9c3f108160f628d8c1cd02c942de1f9859ea137426c27a90b6a137426c2aa51af9f9a01423d1c52b0f45053e021814e9ff3149c7fc84f509e6387a106c20d01ee084218dc3510635464621e868f0d32464422c51118482078488850178a4e405a7a0c53d1e821a3258fcb55097a2c7a177c12902c50a0e15282ee84ef0a0c13b85909b3303440678d98a347468c320442987e610a286bd0d7084d46b612b8232a357132479551a9848a435a8d3c3e90f25469612391a08d5f045c35751a38ab246860f6823aa33f07c4106519d81be1a922cdc59b1ebd466e1b88415073d466628f85130445465e2b481ed0a0d465630f856903da141c33d83e11b5d068e01585bd0345464e0f8824704194646816813302ea06ca8b8c51f044d43ee3a2846a895b12dc256502d896e43ea137c56b04dd3ece7d9902c97ef133c5fb5021896e408278dc4cb1e351ea62d587a8948b0fc45224dc18ac645c21a3c52b1b810d161a3858b06891abe23786af00c1463e181802d009d4076293901c8b5f16bc2078436a31b0f9c2e6518b9e6202e23d4c5410b46073c3d44e3989be38e28c4c31707ad461e208842e8387070c785518584b20222877d0ef1f69460e200868ca303015402d834aa2ff015c02d83dc99fb42e467e50cf8a423c3a852d0cf2149310603f8c4099bb03440658cdc9f133e2412847fd84921ff256dc4dd030d044e03d8112952f2a5c56d517d9d3e05a469a517b888e3a027e8c5511fa145e689e84f0a09b06e40dd81db030d347e1248d1f17d93ff60bb8196948b101c71f4a379ffa29141f38a36895f05dc8a1904d095d3d967b28322a2ef07b48b55175875a08da8b9c2d7069945c62b48565158d45be169836d072545b626084bb1559456627c8f529d93459c5364eb384923b22740c4c522b10f3675983cd1d011ce6260835b07d61ce28aec05b22b9459e2b69166a2d7092411d516986463d9412841e780ee01fc0f34bc7978e1ad28b3d0b920670dc48194af195e20f6a8b2c6e7063945860439160a2c705dc11c4c73a27a31ca8b0c07d03cd457e3738ba0847f05dc11f4d83803e360a8aec2a90049456e0e78264a2b3003c0118ee4a2af) (ReplayFast.packedGroup 6 0x13242c48003005614b40f08189019208dc2f0805f0bca19442ed805102d230ec914848508da0bcc63840278a5a07840138c79046e036c5ef80eb183d009e296852f05f6127c00180610a6207841818301004e018c06380c9046e024c2de40c78a5a14bc24f8fcf018e1214638823701b62f740758c1a818f14b461d823701b62f3c0758c0880c70c0418182fb0a5e14c40c485d90c023dd4192832905be323c646834f0092031a013c46d0bc22eb40648485174a05a47e78f7f20c5000e297852d099205ec0de80d700060bec18184eb023a127a001c0d702f606f40cc806303c2009c2f080c909ae000c5d58beb231d000e0bd81bd0332018c06b802703c2178426b80c90a5e14c4021814d023e2e942758bb517fe0d745d6866708de19442ed80031805135e2978531064a135c302c04305cd135e19280c917560c9c8c78baf0bae3e2c72586071759009e06b817b037a0664031806103c2062426b8605066216f406480268b7b14b42de46058a5a14c4302900089af14bc296853100860b9c1929001019208dc049d1270125035e0bd81bd0332018c030852f0a62078426481890c7e035c915804305f60b9c19290011761035e26b81bd033205ec2c3852f0a5a132417d849f09d611b408e8bb118b20d3465282ff01ae325a26bc17b1762078403081bd0c7e062426b90008c7f14b42988605819208dc7ef809289af05ec26b8bb08bc314b411b8ba689af0c940bd81bd0332018c03084d7193a0cac64845bd846e31ba26bc5870a1a0c4e86d832101c60f620dec17b174606f40f082a101920a960c48026854314b46c041bd82f613242c481b90b0e14bc29881e305f630cc1818301185a30bc64482df06920d3c0de417b834a135c152817b05f60c0c5f88c2c82f70a9426b81a5033a05ec035803d185a13ac6128c371c9630c415085e082f70a94024817b0b0e14bc29881e303b613240378bff06860d3c6d342a589d6135c0d28c2f0602067461281e3186e16f42fc8c3109560a9467a832506260d722fcc03d0a5e14c45d945bd834a06746128c3709ae30bc180805502f614b40f181db03c230b414f85e1186216f40238c2308de487c63d45bd8b7a0d4478545e1864e2f6c25583138cca196c18945bd8a1215f42d18c3501f63e1c61544d7834a30ca0bdc52f0a5a13242de84d705f613ac24f817b034a30b46198bf123f105ee08e8c33060230bc1cc8c3501de301a08ec2fb0b0e06240cc922319220d3462a8c930602323491084851c9617846218c8f0c0a04740bd44d78b7a0184297853103b607840c484d71866324460f863f0332010c2fc8bb100c6423c80044d78b7a01840f081890cba194c26b8c190c922eaa26bc19900c614bc296853103c2062402182e7064a31345cf84d72001313629780430a62066403182e7064a01840f081890bf211c48008b990052013c5f5c5df0cd20d72329cba30ca6009a5f2c041017d2ece15491e28cbb16f40d28c2d007a078432980610a6219740278029017e2eea32ec52f0a62177c334835d064a0c2c16f45bd83b607840c4802d0b7a19740d28c330606194c02785db0bbe199c5d98bdb18612ece0d28c330cd23f1461a835117663f5c18f4bb387aa03a45f546538a5a194a35fc039017d19760c481e103b616f401682b900c2161c264834d0cba2ec45d18303033217e4031804f0bbe19a47e286bf17652f6e193835c8d7f436c1ae8327175d1976030852f0a5a07840c4865d05f60c0c17f849f09d630cc6528c9708da066462c80d79c96035c64e465d805a14b43248c330d7e17942ed804f0ca703246c04649804e17e629880c901a23f7c17845bd805a14b46038c1f0c7e0c0c5cf86bf0bca176c02784d7819208dc60740d785420cac32e40c78a5e16240f184c91c7a06f402a901280c314b40f08061018e036411b40c780c22f5406380eb181d031e06b853101750186063852d03c2018411b852f0bda30a417883558a5e14c4160d04b0f72050609d87b4818f031c0f0852d00c208dc049c2f1019a2f52030c52f0bda031c00980191c7a0324010800d0a6201846198bbb179a00a404982fb009e177c33480f906ba30d4192835105ce30c41938c2c812714bc28485310a1a0b946168303231e177c334835d064e30c41a8834f073d018629780c70026006471e80c900420034298835500c20b94297852d09d6127c0a080930bae47047e7918f0602310c2428c8c812714b4297849f08da192404982c105ee11b407c80f709ae1b442de83011bc116f6297852d15fa25ec09d8a32858311b46498c4f18f6121464d414188da2f6c8f9918f090a175c5e780939f2605a48314061818e00ac0498021001a007c297853103b6062417d8309009e175c2ec85df1f2619a41ae832505ce13ac24b816100c22f945ee8bcf08de47ca030c061188603e41938c4d06a2311a030c5f9005605a408b814100c2323416085c080c303e40308c93194e0c9c1a88ca086ab031c015809303b6004c00c8e3d01920084006801f17be194c2eb83550612325c07c8ca306a2125c64e8161054a16f462443558a5e14b429882e51922127c2368c7b192e0d5407c8ca28ca7031c010800d0a5e14b429891c11f9e0bec62482e5093e121464885f185fe325a178c52d046e2ef2063cb91001a0084297853119f248c491781e103b6)) (q (ReplayFast.packedGroup 6 0x15a41e543c38a4a0f0a678c4c922a1336e264904c996312dc87945578a56155a655c567221132a62628ee4994f12ec87a4ca584b243aa651c56d206532861209156993712dc6e5465f87ca197a225c1f30895324e2dd9052991f131c6554c89811633d263dc03d05520cec171428184ea0a042c84c6fa1223b8a62ac1cb02c9313e3e78103119131361f582c91cc52d767da8b5d0d69312e860908c986f1acc2ac8d98986b14fc6fa4a6b89b218b2514c417085d05c60aa817089f742342aa84fb208d28665358a290da2092450c4c2587f22f6260cc4431e3530562978e9c9813157c37c4c0389923ca2384c527087612f4790870897ef00f482d40c18a6203025f8c5b707f210da5f5c9b921192f5e0348314895709042dc84aa977b0b7c172803d1e312bae6588d3486970fd4265831905a20d2a0dac44109a611d20bdc5270a522baa020c0410369017602e817b1aed2ed690782b0976701041c8918a84431514115862d04ae1254110821d03e644e25d5c39101752e9e1108223039602925d2ce57174738140678d22973f14e48464b9d82762d5a5cdc56903e21ab25ccc41507ea401a20fc6d1083e41525abc52b0cd615cc34786270a0611625a1c2490f1e1ad436886bd083e2d0a5a3c24916821b425a1c6471f692ce67a086d50ab22ce25a0c3ff083e38fc06f91a28c7714f40f5852b0ac619ec2b9862b0c763cb459cc0f122d52cd67678e9702ce3ac2212c3eb08492cce05688be964b2fb410080ad11592bde0f68e2495772aec25b87ce95771ed409d84950f9a3ebc349862717da1ef254cc4b71c512a5e2978bf722cd2a3e24091b089c7138c2d14a778a6e3e9a300c3510c0125e66a683291a9525de6bd8e26886b10d44bb898080bb01740bd8df7032638324bbc977086a0b0c4bc4435886a25da52cc08b00e529461a683f517420d1212ec25d0b4d27a68428156933312f425c8b569327090426491ce90531b048024811807201ba3c2c3f31c1224941d289270a4a0fec47784b907c21e12403c5492209200e24684d10109195609d8655040120066968ec306063af23fec1ed1f4d1e6626385b71e1103062db80c08cfb12f425b8b0e8ca712dc80b42d985b207522f2c4fb1e19116e32489930c9214dc59a867d0ca612d4324845b0f321c542f28533097e27a42d691df1c7a13c233ec64914a2192429b8b35233e194e2478b328c93116c2f286ca88b714dc29a84f909ea2ce45a18653167a29644cc813b03f6188c347845b0c92125c57b46559d06116a329c5350a6e123c5a145e58bca14d429b8b43168e123c29a8a59167a14d44cc84b709f204ec8794649858e0e84592463f899e06c40dd858f0ed60d2230dc34d069218061548ba08bcb14dc26c89028417008410545e191e216f6056888089ab38746e680cd1a7512ae0f0829289170dac29a839305721de2236d167045d0c1e266846a824b049485f41d782ee47220e1c51f0a26087a0dec1cf011106ae06480bb20f9004e0d581bd0496093c40140019ab20004078801280bf00b4181805e82bf0e3416f415786020142062c61b00a101260248089003a0be2052c12902c1004e0718d5a800b0a9c18340019ade00046788d5c8003075c0af8d730c9235c40528d6102ae35ac6ac80130032070c31f8ca91aca001432a8f631efa177c00080c500a500160ab8d6b014a358431f815f1ae619246b881d71952001423682830bc235b20ebc15f1ae602946b086491ae2004c00c8cf11aba070c654816b1ac9057e6ac815f01d635720afc48b02be19246b8801303ae35946b78d59014a35840ab8d6b08de03dc6b380191e1609fc31f8ca906a245847f581691ada19546af867d033212ac26a448b9ade055c6b580a5091635820ebc1571ad60294300415f82ae35ac6ac815f1ae603dc6b381c10ca635920afcd59039e057a052c5e50149057e07b8d66814b16f46ad80a5004200340098019003e2e6c5cc815f02c211ec2a741578c92075a000c16b0d7e00040ab46df83ea336a245c63f0dbe32a2244c4890916148a255c4ab1ac51afe0b580508c0f0bf4303465d825e061a329c1cb0c0318046b041d7873235c20c5c18b03ad192607c8d588c7f0c0465445e583961792300cd6f195205ac18086de8bc317842f2cd6701ee35622f0c35109ad16f60788d5889af16848a34307860e0c12063c565018d0d562cc853516810bce25f84bd13bd0bc65478ad5048e2b02173c2e714ee093c54c42e78496092453942a5873a0e5c29141bd8356201c40841ab8ffa20020d3ca9d152d063e7808a8e82f705ec0c7818b1af105ee6ba818d1bf104ae90e8828823b42e478740d78f6e21940568858818f159c2b48aba812735a46ea406180c237741958d6e80c30cc41938d6c80bf312c5ed4027804604ac74082e6800707840018027244a2dbc06d800316fd009e00180eb16d1000e29681e10006009c11b822f0192080c030821700be069c0758bce80bf009c0f0852d045e018410b805f040608dc0648003034e3022030c05f00c2018e5e480f71829018607580ed17ad017e0f0852d0356009e01381e303c22f54088843101f231f2013c02700c214c402f86bf1779017e02f80a901b9017e2988061004e43b40f08c0f05e203441aa8002804f07840138ba70bc2036c5ce80eb173d009e01382a5004e) (ReplayFast.packedGroup 6 0xd2c1548be5152e037407e88ed117a22ac5ae88ee8697147c05083ff0026025418983710b1e45fc12085890af6160c2c6846b026606bc0a290b90696121c50f8a11148635c452044879c0623b2241cf71174d03d6444855b0d661ac430f85591e0607ec45b80f50276269a15ac4b70eb22b5c54d91db12e508263cf91768143004c1b8858f1c7e3cbc1eb85890af625c41848482812b0dc42c785890b061054605859f1ada0f5c1a982b501c63cbc00f8753090e126c22640138482160c05080050482004c1048095045b091c7e940958b1e160c11680fd012a1bc62038436812b08b404a8241000a004c37891b7076607b449388a520123c040788c368de308b41048241000a004c080889b01de026a116c241000a004c04a82090ae20dc42c7826d0c8219142ac86832342037c52283d907fe109c489809b1135025643a8241000a004c04a853d1119025604a83b31115025604a83ab11150256120810f000a02ec10482410026097c12387b9045a025229ec53d049e163c368855507fe1acc71f855923390826120800500260dc42c782090482224437883ab0e911bc600286f10482004c12f810f119a090412780bb045a02543df475995aa12dc56c46f187661bc43a4c24111951bc612080050026163c1b88209912214e42aa86b30d6223342ac8f03049e1a946b4868c8027004c453415d8abe36aa009c571041221dc00983b302ba223a009c0bb03aa3f5400946a9820622c2009c10f04be36ac6e291b70026040c538420984be0eac1d68231041228145378a75067707543c9420990ee02ec0f581d51b363714104824b143a2b220eac8ad015a1ef20aec1eb117622e4125900901f21b4204dc24703e22ce4378400986e22c6420a8c0b1b0235b2002c3a5000a314c2c783a306e216242c18009013610546b687531e5d026e120800903aa020c2c78005063215441b8917f0676026c16c90b9023a088c0ae82608137163c1d3809b0d521d643a444898912088a3acc3990d8238fa3a4c005048200240ea80830b06163c18c8c5306e245fc2c683a11e5e38f436b81b100d201ac90a84f1039e047236bcec11526087219dc3a30136127a0eac3a7048208da004c241045e09042c180a104be026c00481d501920e840878aea83ab0b9c25b888903aa249442991db116d00260028313074e00220eaca9d16b10026120858301421d2412f801300121b5c08786c1148900261bd837103aa0cec004474984be0dc467d86cf074e043c83e80130daf39940758e16814310542a4825c812b371473280cb1c2d002612f80131b8a385c6c68095167d001604d83710b1e0e8c05080a907261d6404d83a507461eac04d858f07460dc405080a907260aa417180090e9231ec00281b11aca066e1b8917f082638f2002c58f06e2028405483930b060aa42c6819b21b60dc40548393073e001427840a181420e647258d2c8143163c1898d67074a23b405083a706e23cbc36b83931052082c86d46d78b1e026c1d183710dae1d668dc8d5e8daf0c4c6b383a511da02841b891b51e5d028643e88ab03da348480185391509026e1d382410626026c16b858f074a359c16982dd06e245fc2c483a1072202841ff86d711de23b436888bd0492092c3ac8ec88daf0ffc16b844313d2208c41388250dae20824f4c2410737043c11b907c814334b404d82d706e2359412083a1021e026c1c882d7074a0c4c2a8823120fa1f0a04dc3710b1e0e4c1d3809b0a260e6c050409b8b1e0e8c1d2837107260e841d3882922fe16242bd89e90a3e110c2418d8b0826026a4f4c5890af62f848de409b848216242bd851f088e110c231809b046e2e9a04dc6c10135068e7338e691a0e393c7368cd1053e00dc4f4409b848208c408790a102c638f488c8e852432399c6f68e331cd2341c72b829f05fe026c0d1442b989e243a189c58f1ad60c4c1d283251ace0dc48bf82410b1210ac1d0839322de0e9c16e8461021e35dc1188d7504be043c234848f243241f40098d351d1605b40b48ebb0bee3a7a6bbd167046e020a6bac25f0462399483e80128857163c6b58313074a0c941d18d6710520e841d383910416392c215837121b63cba215c2410462097c087848f1f3e10ac6ba91b7153a34d47698aeb1da20bfc40d4d7584be341c7348e651cce2a7417f8b0688572a442aa86b30d76187c3418241021e02a42158d751106447c0fe4d758972090462740a197c2028405b442b8ae2341c7348e67065e0bfc21588d4862735ac24c8d751ae635ac25c82410b1e16242c68313091e35e46e58ddd0266118c6bb4ddd88d6144c2ad8d8b0d620ffc20a8f0311921dcc4924dcb897222da6c0d05107ad35e625c8922862735d419283710b1e3cc46af82a9062503d60f6916b01ea1dca6bbc6751a2e07a40f68ca3111d35d624d8d6a83ff40a40ff4d73897222226b8c2490da135be184839e9adb0dc42cf89711bdd35ae25e82f18972245a173c2e705e135a606f8f069acf0dc420a85491a5a3596725839e9ac71454287851b0a4219726b0c4191fc528768018a1c9abf038c1ee4d5d849e1a320dac53b0369356e0818b5c9ab30fa47fb43198632425a6a6c4bb1ff9264e2dc89928c9310743244d4b87f644322f3c4c70bcd2f2e0f08bca994313246504c9387f2324a696c3f31c8133e62a491de8797))) (q (q (ReplayFast.packedGroup 6 0x14140f481eb115a22a43368385111e0b1c2a88ca30f4a22ca126c7d30f7208243de42318026163c00283a1075a0ea45228407048202541b88927046215447978d8b046e0932157d1dd0fa109364b8834e846302ec12f8231153a1f4404dcdc51c2e033469a40058482004c002824d0aa2026c157856306820f5c1a58b43111e092c20f90bc87af0abc1208005002609342a8809b114e14f44484341855e09040028013049a154404d88b10a7a226a157c241012a244c1208095119a09040028013012a09342a8809b055e08b445d42af911a22ec452856903da42f424180f12011026e04a89271222163c44588cb013622e42a788a2849b004c1208095000a09341578927012a244c45d88fd0ad20fa473742af849a163c0098241012a001415783a7074614941b88913111a22ec46687d311be15a47ca88ef124a1c2c05483930dea0ae462b891a855f0254493424d855e004c120824d0682232a04dc8b90136228a1a0c3410b1e004c00285890af622e41b883d907fe4734802917f074e0f5c38f907306322444124830d11161f4449181ed013643c47bc88a30152247c16c844b0dc642e405343d78ac6244484185a88683163c1b883d90482001400983ff1752158c90488cb122204042d4424d84820014126834100121e3a1a0c24d0482229c1eb824d0b1e0dc4157900504820254002847901520e4c1d182a90f1e419c38382d90b1e0dc41ec83ff22fe162429e88912172459c24380a7068111e612682411a4221e21ebc24d0482230a15acb4310ed09362c78371055e0f641ff824d0da10abe00280df055e0ffc36082b507ae1e3c120858f08f2220c45888c30ee618d48bb44798a6a0dc41f58479117a00241c986f5057223143bc88c888f30fa423c887710fe356c1d387b888f30fac29a8371168e482c45583930dea0ae44598779116d0f5e15a85890af60dc44b8852308721b041208095000a163c1eb906512260fa447e83930dea0ae45b0891a87af090404a88bb056a0014189c56921450ad60098241012a249c15783ff01be004c1208005056a0e9c45c88cb1116468c8418910856b158c5d492090cf61b0c36a8fb91172232c124915922d50abe06f80130482025400282af07460ec41899209124e11e404a89270ac6286c15a8a4c86270abc1d883a30482043c06f8013012a001418991b7046e02ec0d5812b1b550c4e2b186b50f1e1acc9058009168608241898a46855f0dc42c783d7073e16242bd82ae88f3158c29586c31f72232c8bb88b8869f16242bd8488855f0abc1a7897108f1153e5a0863a8907120c29c85550d6615642a788bb234a23322a7c6a520e2229a241c88f114a0824448446d848e36621a5c877168621e204ac583082a152404a40138482160c2a18013082a025604a825c856b0c4c32087b9111a220c15a8878862714a42fa867a856b09247aa40f58012092490540138482001400940a18a3e2e9a009c3ab0766043c1d280bb0abe163c24e854306e216242bd8499092a362c83e83ff0fe60854802830d0142004c44487fb1ef21fda050c009101a20244058a99101d004e0098831105a3de441740138fe60ad400980a101e90ad63ef87dd0fc61f8490d8a98842b25c479e80e2833707b409d8cb081eb23e47bc88f68143370405080f507d2243c7bc890c81eb14ac36185731f72191c8bb80e91f69028645b8f791169004e47e8dc112260fa45ce84991235002645f83e911850016002849d01420ffc0098095062609040048005093603d42c783190142104c1ff8013012a0dc48bf82410b0616340cd84b714320ad449280850da2134412484f10ebe38f20cdc49b07fe160c2c6819b09a213c40d4830b14a1066e042891a81eb001400bc49b010500561588478801322f4477801511d900160048017000a0ecc041c923096e2462002c58f010602842098407002602542a8800506e245fc1df90771c7a41dc120858f063245fc2c4857b0b1a157c24a8ba7042a42e2041c009002e02842038005062623b41d980bb0482043c2af907d104612dc40f40098012005c023c553093d00566b888aa8013005c2c780a107fe004c04a8551062609042c485830012005428f80470da2091423d8226808f1d6448d84b7111203d40f68ac6801322f40238d71001212dc5904047916612dc556401581420e641ff80130aa2163c2c1858d002a021440184d1008e066c27840158b1e0c6412080050aa6028420383bf0826004c04a837122fe16242bd858d11be0054041854f1c7a085636b806b0362010c1a640838b1e0c640098589194602841cc841306e245fc12080db042a353c26e84eb08da02240358090802f02841cc858f080e0ffc00980950aa20c4c2b8837122fe09042c4857b0932020c00b834b0906167c7b88443042a2a5c401877e8b3f121c2cf8913124204042cd459f8da2021412488b709a622d2243c8cd212a2322241c57b0b12163c12083130026025405080170696101c1b8917f0ef62a5c2218911119622e4491891f124e14ec26981010db90d2e47688bd090622aa00bc01306e2163c2c48023002e008400884451abe45741a58ca289070ffc2418443163a15543588f030ee623ba241c3711fce436c6af4083800a02842038499077e163c00980950aa20c4c1b8917f048216242bd80830906147c4b881f5200a) (ReplayFast.packedGroup 6 0x45bc16e88750dfe08e2055c1f101520014120858f0af602ac08d814106d20e4c1d1916f05ba1c143b28891047342e415e87308413039419d4141848202ac45f8241000a02ac4608365023606840f681410266156c359866d08ee0ae41838443119235244634141a25a068208dc0ab034209044628843027644b2055c0ab0762046c2a48005002602ac1d18fb3041205043e4420991e61f140fcc1030871075633f864102060e6c7aa4141823602ac0d081ed000a0dec1f480ad07621f1c3da81f90ffe344c1b281ed0ad2149430f85590cf219ec5f6813b092608e208dc1a10026046c4898b5d01d2082208dc55b034200140098141090e0f8c0f686b30d76187c3418bed0236100c213411b802609048db83a711fa046c634414191fe02be0a08908815706840f6800503aa120c05580af028304045ae40af91be24241b280af1236046e1b2855b1a2e1acc099866d08ee0ae41838443124a352449040af8ba23562055c483000a004c0548141074e3ecc0d081ed0ad207c4055889911a6156c68b90a30d6604cc34580af02360f3e480813b1095046e0028905000a240c38985490e0e16242bd8d4909720d8c4718cf902360b4416d90b90a460af6072833b1c89046e002858f0b1a0c1c6a88342815f241439d848f120102ae2418707015e02ac0028013015205041d38fb3034207b42b483650ab6345c85186b302661564336867908ee0ae422a8489057a0b0c08d854f0472110c1834239922e18c4375824507fe08e425383ce8237156c3598525031214dc6a486ad0236170c261454f800a163c2c6871b122a23a429ec307088a111c1a6806b01ca0cec012448991ae0c1c46d84431a922362241c1d502820e9c0d0800511e2121c24188fc890f10046b8448383aa00140098141074e3ecc0f888970aa2040421c445180d218fa21cc55b0d761a0c2c19055073746a421341ef8d06435a0eac141074e004c479801302820e9c0028fb3034207b42b488ff06ca156c85186b30cda11dc68b82b9026611544858307121e110c6a4890c8283050405485530482004c1cd41418e0e07540d081ed0ad207c405480050b1e15ec3e387bb07c605043e581ef0f8a07e43ff84430ab61acc68b866d026611dc15c830683f30d946a487ce83df1b841b4839322de1bd416e87c321723dc43e68ebf0f9d05060a08d1683ab004c3e48715034215a40f880a9000a09042c7857b113623cc38b88ff06d20e4c0ea81ef12160b748b782d7217223947b883e7038a3adc25c890e83df004c0d081ed23d6345a0eac58f06d20e4c15c87170e2a160c5ae891320aa091482e80e509b224347af86b30d1607544859021121d07562c783690726162416e916f217237bc0538e448343004c45880050026480412088a703420e9c0f885830f7a040c457888f0aa20754213859b0d021a1c45a8fc90c8e1ad47aa88bb048a136482e41d587fe100445d85a7048a41520d0c877115a0014457801311620684454849b116632ac25b88b6834322b400288af06ca004c45880af015607c40ea80c90b1e48042c6855b0d6619b41c08d5905720b0c15e88b3091e22ac45a88b71a9207bc0fc85c30b8218242f791ed069a06240d081ad02f237da0f8c45103e200140099201115e21dc58a856706ca19d485e82b908aa1e8c09988b308720c1a228c24103e2229c00280132402080c2c188b1115a0e9c3de8f0102061aec6db86831176109c2a4845088f311044ed445187fe09720f8c013000a09040f890930ad214e423c88c110f20d9433a90bd0f461554099845108721acc462866d1f560c1a23cc24103e222fc2c78241002607c40028369119202a429c90930ad2423425b84b9117e231479d88bc83e307c41238c0101d6402222dc6270d7a3c0220fc4990f962aec3dc43d784c207047084385a31e05ac7e6434fa43a23f21a5c49d11510d061d080ba817f008400880be8677147c6744013875a004a118c07f217208c2116c04308d22ffa0adc15b012b08b404a88cc84773cc45f242318aa23e5c08e4095849e2242009c00507560ea41d08013012a08ec1a085350aaa0cec35987c70f7a15640f6824904610d0648382af11f6093445c433b8682480c19d88ac868314d42aa86b30c3e3f1c10480e10bc108ee440888b10fe21dc43d853516ba35c42aa80fd07fe1acc336847705862fc443e40ff84da1904321861f1f92390a04ac01307420eac002858f0b060254440888d111621fc2a4840f0b4e03fc31985370dd6221a07fc0ff048a0d2a04ac3ab00260e84002858f0b0608ec47e88ad11f6152420785a7048a0d0404a855506971af4323826d01fa10da04ac53701290d0667785370dd623da11dc41d0476241c3e388af08b616f4677423b87ca08ec19d88b88477093411d82ae849b41bc3b3423b83da0f943c98d010a92103c2d3824501fe1acc2ac823181c208ea07fcf5f012b1bac3ff401387420eac0028241118222fc46588790f7e0f947d840058482004c04a8005074203fc11888cd1196229c43c87bf03da2ccc8654231875a001207fc005075a0e8452280df048202541188341049a03fc0ea80ad041223f21a0c231000a0eb452280df04820254126834101ff223443b80ff16b90d061208095000a291406f82310b1e0e841d484070b120d0438588ba86831ad486582090d66)) (q (ReplayFast.packedGroup 6 0x1abc2e68fc900f205ec31f9015160501e67af8ae300f22be236ac4bf13a11b260ae840b07e21b0e37586348d5f12f425b8ae48d530fb44674681899e3caa2cec4151b4913de2678c8a80f30fb4164859d09ea13dc7f2807882bb234434088d310f60ecc0ae4687859612c426385ad1c7a13c45eb8e3887071c6474185fa83ff0f941b280ad03fe0e0a340c68111a11a1625b88da838f061c8e381c70b491a0646b868107ca234a340c8db096e18ec85188dc8caf0c3c261464f84820a6a322c5372119190e16e90570725190603a86fb00720e4a31fcaed222a2bf231dc56511b518e62058fca8c6b15246c54633898e3c522f0c97919650b2e65d85e0853f0a7c165462f853e1aba30dc4c707a518260568cee8bc31c1c1d185e08bdf059c5bb45e187520ec438a871f20921c3c1f487930df9032e06780cb16c517466dd8cc302d236ca2e5c2ff1ce5170e1f98f568b83101c6c545bd8ace46322cfc4cf0375167625e8c4c8b3716dc278455d8972428a2a7c5370a72256a29ec1c71ac514ce56d849e84231b2410845299c72461440344c3a042129e7ce84ac892748144854489926e26ca243cfd119f90dde2b6852306f20ddc01244839af625dc6bf83311c5d1156075855d01f238da228c47117ca11aa21cc33f19e9107e01d814c88130fac42640d981b22eaa0adc353063902560ad80951175100e2c78299053604140de43d38a6230821cdcf011e0a35f219dcfad12ae04e409d89bc854f16b4278423987da23420f8c8fb07da23b20d7cd29000103861f8840907b50356679864f050502c61a480b1068502ae0558b17098227e2055c4bf097a2772041c9ff13f212ec5aa4017827642bc38c401384161b92002c58f0af6001400980ab01c207c41cd80d5214e244445c856903da005c47d81af010608e408183a70fa108e60548fc70c3e190431286831222429c2c18caf04da249c122854921ad020e04183a70fa2040c1d188dd06d20e4c38f872111721bd48b782dd11da08e489988a30d0e091c3238f54835f244429586a10d0606bc48c83a311ba3d3405483a70dea1f4489a88ec835f14ac2e68685123e443c21d83691c8e0e4a00bc0d5015622e42b48013000a429c0f88017035e24645ce8854835f005c06a80ab117215a40098005214e07c40d781330ded06be06a80ab035e23b41bd82a7055e001448380131222248c32f83b111b906be0f8852b01aa02ac00988b90ad2001485380170b9a19bc201401781aa02ac002890706ca07c445c81ed0ad2038448f852b0b1e16242bd8583002e04cc0d78bed0c3a248c22084b90a0e23b429d892719f2046a00bc0d50156005c48c833b0ce60f4c201c2a7015202ac06a8005120e1c7c390858f0b1a11dc15c853c802f0cec339800501aa02ac4838365002624446ac801711b90cee31786450db6189431c81f101aa02ac45c81ed0736038448f8855232607ec451813306760f4e6bc88ec867703540558013122215440f8839b000a241c38f87211172160c19d892719f20f4c122825b0da6022471e817500d206c21e9ccf90b4a38f42288e38854f035405588b903e20a9c3128fc6854f02ac00280d5120e19cc3b3401781aa02ac00b424d8a7610047a9415d8f82484445440d58766057412680050026160c1d28fb30a860e6c0f883d301aa22b43e282a70c3e3f1c592813b0697126482542a7820619040ea82a681ab07c41cd83a5049a05741e9834b083e040c02590d9015a03521e9c8410f6a4844424434b87a6100c81581ed0695100e24e88d087a712743e0415d873609340028013074a07c412083b302b90f4624c890082bb23c408780bb0f8e040c056815c849b001400981f111fe0e9445888f3049a0ecc3e4439b800a0904460824101560e6c46583a5117d0e6e0558241119609040f888a7076633b412642bd8ace15a450941f183e2004c002909f093a0e9443d887f0a5212644428a99111107f624c888483f3149c80a41f18156222a08dc58f0b1a186a070c00501c202ac24a890681c302ac00981f9092e12540558241023607c40fe870711721c843e888dd074e23ec1b282bd0c821b5419d80e1124d0cee2c1858d080209243018ecd0b390af63368d59091e24620fec10303fa09b41228631092a22e47da8926854f22b47da88fc83fb0f8c32286831ede109c1ff86eb092a249a0fcc495122107c605581f1092a222a0f8c0ab092a228c0558855091e246481a89228237125446540ff8a920a9c6b082f88157046c055870b01fd07be0188fa90b9503fe00988b1000a004c900811b015603fc3c988ac81ff090445380050026046c0558583115e480407f86a9074e1ef207fc0ff048a07c480181fd0a6614d431281ef117507c627c81eb0aaa223c35d85510d06109c7b783ff0b4e22ea0d0c63f09e1050629b8a54823700144408013110621dc1208879213e121c4468549023607e43dc411b9a2602ac00288810cda1d9c1d3887e81c3160c2c684d90c6233e4278825b0cad02ae055811b000a220443f8013015609040d088791106121c44680e10156004c0a08551000a427c0d085690b06428c2ad86b30ab219e41e983d107fe169c122823d094e22220a0c0ab03e221d208dc57b0b1e001400980a903e202ac08d83690b1e0e4c15c909f11122214292901482370e8c3a183690726) (ReplayFast.packedGroup 6 0x5b431889a283471fcc59340c386ce14e42aa86b30d16154c11a8d5701860aec2a985390aaa1acc3458d5720420ae41be81a3096e1a6c2b28235078e2e7a0d1c0bb026608d408789751b560efc24b83090ffe341c0d1815502da395c2fb8e5e818714e42aa86b30d16355c8108037096e187c2b2837b0742114c061810f12ea06240028c1318a6186c2778e6d1a0e397c181816d235d0f1e26485b707c22c6c2f38633061a12b450584d109e206a4001859086fb04ec069c0d31091026629c85550d661a2c6ab90210d3612dc2ac861f0aca394c7a780d301310d9e29c85550d661a2c4628d5710f204ec42142f58aca428a151c92f128e04e44d6420f94160302103c4d1100d0816078820e82f3236c3e7890f226a23aa08cd05f173d034e25b8f010d62159429c81eb06fa394a061c3690a72155435d85f30d66187c34585650a4a12dc21e90211aae2e7c15c845307c20e841c98975021e427c054905507821ee401b80d30186081c1028ba50d5a0bd415183671cba04642e34099806e10f42b28e31026a1e8c15180990b92171c3058367078e0f246c3846d02f1314e25b85650a4a313682f867a950b13041f682c315090dfe1bf8d48945b28b443d4453973e0f842294bd7a2da272a472c8e511c51c5e5eb889088a719d415c84530e2d1bf611486fc8ea731343a9470f898e1c3a627c52b232d1a1e20586868bcb13cc2f24027823e009a626c5491ac10db61b68d4a989714ac8ca4c378aca383a610c5252399305e1f4908c8dfb16e437e4bff848233c2329c5650ca517962b785e4804f003c01344578a563e8a21fc5690ded0afe15f843f08ad2f9621584b70f9723143e5810312152f5e44d81030f7525d64ba88828e3f156c359861f0d16159421e871f20412d8e26480c09053208c18e86c110512d8629089712365141e15c902086fb149421e877906fa141a5aacdc121452d1e1f189009683225c1f28898967f24141f388ea967315fc2c181b28737134c1cd41a5834a3eea592c0a90b85243647b83e9121923961f188e492b7256c47b4b1b90fe0fb443e4b1591f20fb44754a8b8a7214dc54549b3848213244d98bca961315a42b2896895fb211c25c8852948f225425c88a09477437c52383ed14752be647e83ed11dd2bb645f83ed11792bae7d28896881310244234ae591ea0fb44734ae3a0f642b256ec89507d6226a56dd0bb121d2a562b18565152929be44b83ed112928165028848931329bc90d8988943b0fc450e4ad98df6451a50ec51314392b5604581b6958f133c1e945d38ba6434a55dc68322652a761d3823290430da41f983dd12e2208254cc90107ce239a54bc52f09963092542c4fd1895000605d800094e3320c2078c930df513f627e838094df0fa4426491387d2244a522c9b3036528fe29c81eb015a400a50ec51d0816360431c49ff9fea27fa05cd123017117d62fa887e943310541f98d8a84b7096c2709102942313347944a0587da211a4ffc161037e06ca4fec137207127de29b89fc8d4709cc35149e990c2130446749d190da130447449b39d8a06da4d3c6e30e6125e60df821892ef147c8a5495b87da23a249bc4b9061e3cd246ac4bd096e2c6a463c0df1fd1230e1f885908297008c008814a8fbf15a43ef48a78a4a16a2418c2bb1b6920be86780a4905b0da41cf482988520d44411c3f310512086298856d06d6148a40fcac31ec9203e00281b8883f06cc20f81b6901b16f447846af8d5e235a404c53507c6100451f48039b4a0d6431647fb87ca24023fbc1f504451fce1f583e916111f8e2b185d48fbf159455f475f8dc6148a354c75f11a508e6354823915b91f760f590c48f9318a486947bf87ca0d9487f8fc68f57460c7b7824501fa44423d2c4b723211a361278f031f721a341ff8d9901be10a2009c01321b51e7e0db8123083d1c5609781848dab12fc7c2407980f20e9436a88dc8e1f079427846d591ae1a1436a870f11ae01e438a887b1ed6218238ac99311a51c3e38a86d504ae1c3a38ac79f0e2a235c31d889310c2235443d83e313ed1e7e36a80790a6246ac1f0863b173e224a3c6c1eb14ed1b5646e85ad00f215ac46b87a5096a1e343cf86d48f1b15ac2d684bd096a1e3446747a58f4a235a343c4110d0d1e9643d919f10891e7e12183d28f1b00141e9477f8a9238023bdc17720591d96344869520591d7e1f388ce814f029c16c80248eb323541f588ce8e93105431a411180f6044220cc41901111c9639287438e860ca41938d8e8e873b6c1988d928bc317843c68327066232d2392cd951dd20cac76e44e38a921064271471f85721c5e6d787a283ab19ec0ea4715874201e2387c631093d1c1e0f2852999f214a21bbc08d00e50b2e1658376890f0b2c24344038596100a118c2cb046114a61658528837b0b2c0de411d85960472382c2cb1c891bf616591d0829f0b2c0a746fb85964612372c2cb1c711b8e16590b88dbb0b2c78546db85961c9236bc2cb1c791b0e1658da687bf0b2c60b41dd85960772044c2cb01110096165802486f313440aec245100d01e60ae80790a8214b42b586c307ea0dc420a86eb06f235941ef46c38d8605721bcc0e306f20852364c40b236633841ed407982ba01e41fa86c3882a1b0a03cc8d102ba1aa436488d7082a1bac03c417b9c960f7a03cc63b02f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fec47a40c386d607e415483dc8133152c8834095990a44ca01ac0350132228201ac095075a00d205acf6b10b502560618095070e02645758099006a0b5c059813311360f8c43a8899164a33fa059c7830e8a3c6c05980b50e09030e04c80c2812b159404a90a3013212ec42d4095813221d404c8387034605c4002855b0d62225c04a848f113e11044478537189d02561b2889907ea123c137889f114a134c04a869e82e302642b2817121450e1e04c8add070d11b60f68e22870f02642b28a472145091e47c83e9121d081643790bf10a504067b5886e813314e404c81010aaa1ac431486b30ab222240f588b7048e08142364225822e214a106c569173d046628083868203232404cc225006a0e9c04c83ad023214e42aa86b30202217208cc5390aaa1acc2ac856509763d749058b9e8203156423680e91b71026601a8119044a026410684a50202001426383ad0a72155435e86470d66156444185151161040604a81011801129600284c70a721594247826f07c20fd484685390aaa1af432386b30ab2171c8ec84a502660d9433a88808b8f21dc45a88af0b3307ac71145158a2a19d20dcc05900aa06e2106c3a7091e14e42aa86b10c5221fc47b884903d6083204cc225006a16641d685390aca0e9c04c907b2119166601a83ad006a046411284c7000a14e42aa86bd0c8e1acc2ac8565074e026484684b7116647640998675110902662fa80990925089601a8225074e0eb4004856510be128625d90a2844b00d41d685c9006a14e42cc8225119a15542e984a0844b0e9c29c848f044a1554250c6b90d2e3e6423c8842844b16b42a4800909a2201c2d1824507fe179c2b285390aaa423435984a10cf2171c1128a228b8f1ac43148f990b8e434a2f3c53914422b3c4b7855502aa1f2435845998b92001408c83f504de14e42aa86b11e0623342e980950b31174e2698f988b9300d41d681a30012159429c908d096e23122aec44109a6276a08cc035075a0462229c4b910190de6264903e823314e408c856503463b6484684b910fa3c0435886290a7207ac247884711d208360aa820c83470e9c01a41198aba14e408c85651db2398484641198346239c78086b30c3e159429c84b70ef2114c08c41a38aca12e41bc8b9f03460f8482f871f20d50de62b283788347159481e8b9f147602640d145c782aa210a29ec4b91551145609991d8894b14e42928efd094a2e6a214c515238e14f42d243c98972271a1e3c58f0b1a43ea1cdd0270f010de625c83ed173d09c61f588fe84db279c85f8990841f21f41f38880840f2d8429141f986d645142144179857207e201ac035114200d429c855502f21acc30f820711123d1c09b886e840f00d44294179806a154c11a8207000a14e42aa86bb0d061acc30f88891e8e38c44298133027602a453289170e8a133424d820f02f1081e01a88c88257260c2de8994822f04ec7a34035806a1eec0958035022e20fc42d88750ab61af432386b914ae074c3fc813702e6034467f4117806a045c0618875006a081c2b88fb1112d081e01a856521460f845758b410b6e15b40028c14822f154c11a8117099209b208bc2070256043c2a98235006a1c5c002848f0ab61af43238271099220fc08b85bf0ab61af432382711cae05ac6834207806a030a0b8c4b71139030e43a889d018620fa095c0351121030e21e84b702761cb201ac0c3079204ac10380350f7214e42aa883d0d72295c42c887b03a6012c0b88eaa806b04ac01a85390aaa1acc30f8e31078e42fc1d080d6840f0de4095c0350aa608d4103812b107a14e42aa86b90d2e3aac22089db07361344365888c825714e42aa86b90d2e1acc30f8e31091e0f1c1d087ff0882276c1cd84d10b8e1b2c09545c79b421b2c47e43c78c3e0e843da8da11091081e29c85550d66187c43c84c5040e09b6002820e840f38c40e2cced1666202a01ac5390aaa1af432386b90d2e1acc01a8379078e07144ba87f904da36dc24789b7048a26f4220820713b5071608785390aaa1af432386b30c3e154c11a8f47091e0714138816d1a0d0f1e2a9852524320efc41e861f0aca3d1c718813301521d14422884d108e1ce441d43798a721554359861f108621e485f885e806b043c262852f0a72155435e86470d761a0c2a98235031200d409983790cea25d4683848f077e16fc0028e57078e1bd42e3816b04e1171e4a787d7129244d44a54379806a04cc29c85550d66187c7a38878806b154c1df848f021e131422785390aaa1af43238553046a171c01a837912ea00141388117822e393a1bcc10f0a72155435e86470d66187c2a982351e8e071400285c8838b14e42aa86b90d2e0714220839b02aa276c8db83790ba51726138811783a2059c0d981271cad00d608785390aaa1af432386b30c3e154c11a9219000a20f472781891c6209c401a81d10366049c72b81170c29171e43c85390aaa1acc30f8e3101521d142aed0690aca157445e43c98936030a135c5f7236213c20aec1d109d6057413541cb82ca46c40e58806878f304c1c783910b22399c2778e6d005a397c181837d82d646ba1b3c4c900f6078c6b181b2818714e42a982350aaa1acc30f836701860df48258e3111090df644285390aaa1acc30f8f470d7a191c2a983a1021e1f2c1d182711b6e3004683849f048a) (ReplayFast.packedGroup 6 0x111c104824103661c468e384f0841314bc04a85bd08d6147c28985170a3a2e9c3c985bd012a11ac11480bb041216f404a85bb1a3602ec2358445088e2c3c02280250e221bb4391c78f0e451e4e1bf80948b7b131404a8d1b147633d46508425812a346c1bf8e090572109457c83ad0b7a14dc2aa86b30cda32ca2e0c28719a916f63ff8b2f0f26299a212c5350d6a1acc33689d686ff15441f885c0853709040dd8c890535060e5028b3312d9049e6528182812b049c04a917b06fe123c01a884903c2058c2a9842486ff123c093809521aa1554359861f1906212204ac127012a123c8bd8163006a154c1bf81e1084a20fa1bfc37f024e0254537848f0b7a126c44a82c3112516f62de86b30aaa202629b889e8b7b187c3368381107e438442d437f90ea02561bf8095091e049c8bd8163006a154c4dc888903c212e44a584259d0a08cc06d8bfe86ff02540938b1b15b90256247812722f6058c01a809506fe14e42aa86b30c3e45ec57e90bf197e0784742849b1e3a2ffa1bfc539012a1554359861f091e049c8bd8163006a154c57e90bf197e078474283ad04650256093837f1db2123c8bd8163006a126c04a8f3710a502568bd85b9012a09040f08bcb1d0a3c748a7409598f62184434809510c50dfe0f58539091e049c2128b1512b60dfc80144258a72123c09380350aaa1acc35c861f0d2e126c3c78425075a1b2c2688e311b4229943ff84790f69109629c85550d661ac4314866d11be215c49088ef0586055463d8cb321a621cc08382452221049e24d8126812b156c35d8683084a0252093c5bd006a25942a98bcb03c2049c54e8e848b7b20fc4b28035132620241d0840915fa16f4880897e8b7b2bf4247854f0aaa3f244b28035132614942de884a90130e844b280350a5e253c4a4894b06b62f2c2dc8993129a20244ab83690a9204ba4b2c96510b625946638cc310c60fac6648b9e998f259465fccc710c52596667896518f60e8465f84c109762a024b2c83b0742123c2a7855519a21aec34184092146324c2b4896512c244cc212c0ef084925962b4896499a313044234ccf8742417c4dc8add8eea428a27fc5550d66187c85f90c715ba13fc8464cc98aca15a44e54cbf8ab63d6c65f4cc7897221ba661c3a110d132fe09b90bf15ba155a65ec775211932ee3c7888c997313340dd4829841620a24b6c78f214615a44b642719f9216f4359856504e219ea65ac1f7165932ce3e9888d1cfa23f2657cfff204532ae7698ed7060234d2649c63b0eb2428a641c87f10ca42fc44b4c7b826e19d2599c847098220ea27ec4fd0cf520463c4881100f6061a461c5b711852c3e039913d1665275e2338b0f13aa11dc4eb84b913d931be50090a298af3fd47424c538b76230a4dfc4bd097e26fa609c4bd097e24c2554caa9098227225ebc5350ac61ad484686b31272407425e893087932f5c8b683c893030fc41ec4939927213044c04c01a2fa3a2a5fdd1ff11552e961fa8b928c1b13ac3064b9b80ea0034071482b8dda428a412c82b061e20925c9c56b1e95183604886e4832f065c30690d08ecb1d946ab4b6182ee3fc433b8c36834b00ec0d2462b8cf618ac8c94b1f9cea2c7a097c56b025e071a5a3c1050831076e26481db09e12cce1bb84f096531ce414b4b0f93aa130425d8477161d2c4e5a3890a901b2ca41648b128e3f34cc406871e965b0dc46f7463f8e6a18fa593c52717f52c5e2b485651589054630981510b492bd666e8da91a0a03346f54af1869a00e4036834300fa3542573c4670a6e256a233c525211a1554229cb1508ce3f2422941578056055a510c06d011a28ea179c2f314412b3e1048fe69227244c47e4ac187e60e8c3a443e590ca0f944334a479196040c4884a3ba27a166a510cb19098227ea3cbc52723c1172e68587970606172a2f0cb0315ce0c3c57a448380c21784066848280bb01740668cac93cf130447349c789ca13c24decd07137a399a15bc521056d165e2b185968f1347f40d94735938e279c59646398c7223ea376c7890dda1cd24f3c2c3058e2c5a4e3c2c5058e2c320bdc39902f5230e2b688c2937b0bfc73449ad8a4e387a2f9c5f31a0d0c6618c83f515e200924d3c56915812656262846a8eef016c02a87250eed25be0458344925f11a424f489b8a72305a448c40d03b918f631e89a48fb722443ed82ff06063bca448cef11a820c047774843a116375417f8dd8901b0c0c1808ec681273324667406180c2024c6e9480b997a059c65f47fb80420b92217c31f21d210ba3f9cfbd16f11f9e262844708d51f6e6a182fd1a8d1f5e3eb8d228e2f338c38b87da8fcb3db47f982928fb732e467247d98fca1f6c3ec86ab0fcd1f5e75183011d4d1f2608486e48f473a341808e908be717cc736473980f60432396c78f1321129e2538d568e3f34bc17e8d308e2f0c0c17f8e2a8e1b2e4c5c382fd17151856637861519d634ea364c4cb07a50ade28f82b68c7b261418789968c730f944834615a10e0bf469b460b810e09922f9c3031ccd179e8a482228ba71c144d345c98c7a15522e3c687198d145638687128a030fac1f388fe88a7114c47044ad90c60f9c43344a591560f9c457431d8a960fc4205863918a20d4c18e86c90042038a1eec88107ca21fa1c3c84b07ca21220d1c68b0d36408487384ac82e3)) (q (ReplayFast.packedGroup 6 0x13fc256442ba0d610ac2ddc9b5147a281c50a84c104190c1e0959117060d12b62b489c888572aa42aa81ed0d66187c863886a876b1de4179c6b30d620ae4625412b82560bcc1da88ef10ae12f48cf42f3885604ae179812b076a16ec30485bd13261e3c25684088c1316ec1da84b7097a211c8ed8aac8b7704ac0e1906b084a1e3a27ed08d084b398448b412b876a0bcc1d684fd025616ec21288468b7714d43e185bb015a1824703813b12c116ee55291db12f904ae27e82f3076a078426485bb0d6a3f241208525097a190c0608993084a44a4095864d061e212a321c4bd0b7b467c502878e89fb0bcc1da83ad038613f4212884e89fb412c69088b2896b0b2452743b5876a2232229d02f09a21e92212c241099207845e580c115261fcc19143b585e60ed4229905f0849114e12084c903c22f2c22980c115260c8c5ba8b7902ce20f2229cb1b084b42d443e43b583862212179c1c308a60ed421282f31ed6467c4a04425911a0ed622981c3076a3a4c25a893113b2109225ace93107612f47498424876b114c27e83b50d6a190c35943b588a612d427e887d0d6a1acc345883d22260ed443d44fd935e12f42128928896b114c0e185bd096a3a4c21284bd10c512d625a86b50d66158c80e885888a7070c48d81c310d613f435a86b30ac614944f383a108a513f60e184fc8dc33dac44646438ac6417c80e46139d0642622deca0517ad1636164845e89fb2b944f3878e896b481c58d44ad8f1e467c8524453a0d619ea215c1c3123510968cf885887b712fc4df84bd022e26ba1e6cc1312710ef61de849e878f483c82c43078aa6070c183435580ae016c1ed43078752127a140c6150eed09c61f682c306a9070e2478064812b00e44084065812a01940e183a105020e9c560827121c6239485142718a4a156c138810f0aa62b6c21590a3046e304204ac49b00ca0e9c2ad86bb0d060e841408307117a070c04a854b00ca156c2d688eb09761af432384b506d214bc431800502ba04bc0d94307897210ac487913311b5070e04a8281038601942a8852f0aa60e9c11b80a08387025403283a1098a0a042a9846b05ba0b4c1e3873103e61b8c1cd83a7046e0c1c0e143c7874e44da1aac52506aa1acc2aa84f321810d5633684fc8537145c2354065853645ec0328553050208dc04a8307800a14bc66d805514160d5418383cd08a50d562a880a080cb0a6c00280950aa213348bd83ad06aa16b413781c719b60ff43c48055181601943724355875a3b645aa828105360eb41e3809522f612b4122842506a912b600284cd13fe1adc28f836719b633d418343558ab61ac47818553095a12e447788e909a60d52256c90f124a2474126890488a714bc183803d090d109600284cd13fe02542a88cdb084a147c113824517de3ad42e74425800a14bc1838ca3079b0d9c67a43c7917a12e4464429b85360f1c24d8553077d0a6e262852f05020f3424d829b082714942ad845305c10f3612188c2878f126c1d6829b1db2428c2b48565116d0b8606390a2853727544f4855b0d6632fc33684bb150a23aa14ac08704c1028628e851701410a0624d805c83070b7416985d2823b094413c8a0a80bb123c02e81e100ba0254170805d098a060c297841303860f845058281051e04720e1c29b16a904761e3805d012a060c2dc83cd08260a6c29781c3052a0b74169857b1766047456785d307361c8a08ed0270239104e2dc84c50a5e09e414291cf1c1209442c883e1082614d46374413853642321e6c3a103050a6e6ff829a878f0e9c0c1c05d03c20f1c0c18095098a45ec4bb846a83870a542c6846b02b2070a1e3c183012a2654289805d04f2145c297851d12f245c20c1c425012a01740c182e189d618b214dc413197d060e6e08ed92146060c4dc8cbf079227f4500420985c21f9a02ec48f00b906be41485c280bb082404a805d099a09040d981bb035e16c412b862d10060a5c0e486c2835f0e840d784cd048206cc2dc84ab05361f9c5f741af8452133412081bb0b7225245ff800f22a601ba02ec209012a0f1c321805d04ae0a441d087391e1e08740f9816080bb14bc04a8209078e16e42de8643098a45a43c0855106d2184c58784ad00ba02844ca405d879a14bc16982dd17662b3c0d785d300ba1b823c0c55106d202844104643874e08221e3c0950452082426285b90b7a1e4c1e3856b04b6095c2a5894b0b1e253c06380950a5e0da410c82270a3e265432182d30dc61e04415494b8a96095c12d856b0a5e16e41b48219129645c44ca43c78f26025411485b90b7a08244a6894f078d184e3098338878f12b46e0809512ae0f1c054855b0d66187c20990a320be3f1c90044ad895a14d44fb495786d215ec2978bb305a60b7456785d30102326420d8f2e929f163c2bd852f10520dac6af83c708c23f9a4a6c095045213142dc879312920a5c10482450b721314297894b132a145c2c887850d3e134419c494b871a45a466a49498e723c9c4e3479387420822256cdc1095a32fc84645bd898a39648b2441393720f2425d84c12286260a104c553012a08242de83bf22f61314297914b0a42147c0fa897108d6114420983fd01ba452c28d8277043a44e419c44138b7216740bd8f2f236a104c80284f1228e0a622dec5530412025411483be841313142de85bb08d6) (ReplayFast.packedGroup 6 0x1fea3c0c4cb1e111ba662a91b10dd1082e10586e304451de60fa8f3c80cb1d1403247778b023fea3bac6c3037505662668ff502c2056403d8a448c9b1934235475f8aa21b8c5d342318e4608c40b0473f899a111c0a1846a8e5b2b5452247238aa21fda387c54b0ad60b4e297846105a5009e2628159004e0582385c4c50a5e3e2414747058976110461b46d186d615b429890452185194e2b185671679193602287048c8b0b4416d86e285a70b741c582d30ebd117e743845e8c1329e45b345c7827638822dec3f518a11516034809087d30fa44344511911204ec444813d127908762a2852d105e087227ac4f50faa04ec3f440939086024a1b6c20b06d90c8682c832089fb12fc27e45018d8606da27ec13d135913ee2638089191e02c227ac13d21f10fa61f488648547113c15144c3861a0ae426144f3801600741729180896b3884444445b82ea326a20bc4172311114e1198614884b144465b43ed8046335a1dac149025501c60388034844b001456340b5889e0aea038c22500e202d429883fb076a133c795842500e20ed426780b507f614c47958225096a0fb421e85650ef20ae42aa86b30c3e01c41fd85271b5e1ab40f588a487db01c41da84cf016a0fec2988f2b08a50ed61f68f6b076a14e442d43b5896a0fb47b580b5076a2172212c53911490ed621e84b7076a15521f6c4b510ea21647df883c81a713440d140b5896a0fb405a903501a502d605a84b5096e15945758e6f112d0fb605a84b5096e15942fa8b9f10e902d61f68071016a12d41128425206a116c42b4425911e07b4658813b107d0fb61f68539016a12d403884130d7215521f6c22500e21cfc2798a0e816b12d421283ed096e159405a853903d6329c4348c1710c90fb61f6842580e205f421284f399f229c2212c225084a223225ac889096a228222dc4cf07f2407c22d87c9205d12d6858867488a7089444644259ed621ca1f6c85910ee21d443f8883097e15a444d42258d6a08941f6824100e2133c20486b888270904267840983c2114a112c8a111121ad4359861f04490fb635a86b30d16113c15d8d5702030404444431789620fe4263842b067202c418b81dc877b219c1f1886885eb125c37c87391e4e139481742f38a721f74103407185e601c410381330cea2252179c87d00e301c4178c207026647ba038c8750a72081c0998889087a01c2103c1c3040e239c17982f10742081c0e1906b05ea245a189c563134d0bce189820703862b941de8add1a220bcc82543bd840e070c2124313840e070c57282f1110a34441d6904a85e3081c0e182f085e7081c0e188f504e20ec464942e1800a090a04ac0952099081e170820706260bcc1de919f081213cc68882b90152170c87190a285e7081c17943bd840e21f2189c3a105c3081c1898ed905c10c762b284b721450c4e27a8313077a15c457c831d08250ef610382e191d612dc1704313840e0c4c2b885bd16350c4e3c782f3896e23aa170c3131155081e25e84f5096a0ef42b5854b07da0b841f3820705e6140456d855b0e161acc054868b09f90bce18e8649167e15543bc843d05e50b861f684b5097a344427980a90572170c17043ed877a13d427d83e707da3b6418e88f089f712d425e919f09e60b2442443bd896a04ac30484fb077a171c32287790a6a0e84832464587422b6a1dec8bb094a2fec1de88b68c13182427d83ed15f222b4321c24916ba03bc3684609897a2bb43c788cc896b13d43ba84b50c12417c18e820e8c1312f485144b5911212f425a8cbb20be083c44683bd877a0edc41442078a6212945fd836b143a081a2e3c2b9074241942808b251a4113ee25e919f09e6344415c80a909f6170c2ddce09214513ee25e84f305921cb225ac4bd16361e3c25a84f289eb04ac01a44f38a4a13ec27a84f32031153e6b98a3c8a0f0b1457b44ff8ad226b227ec5070b8512b63c7834f1a21122e28088e488b70fe42e34429825a10a2061c3f3018507e61f981f8885716e438742159eee0852201c565126d029e1b680a680270d4400943db8b02100a1dec3f309150c1e0f089b28523152450c420d820a0a42095c20d0256328418382571006096c3619110860f04ac1068bcb0aa6070c18383bd08120f6c0ba902f09a213643298b090a9e42cc4c143bd825608345e58175077a0f6c09d902f09a213643b2919f097a23543c68a8087b7154c095820d03860c1c81784d91516070c3ef906b09f90f3629890cc877b070c095820d0aa60c1c0f083bd099209041e684d109b222243d286b914110f36817820c877b417c50a8a3d140e15a429c8d7321190c1e73f902f09b21f2437c83bd0465083609581c3085608341838a6b13b20f342048b0907b63dac75b893a87b719144a943cd93b229ac8cf905f0eea13fc32289b6841b0c1c21581c3041a0f6c1e6840909590f6e1ed919e841b070c183905f08b60f344a2820d1285116e183905f038610ac1ed845b09ff04e47fc445b935214e422d44ad9ed624b4106892a88b742347fc8569027226aa1edc3db08b626fa215c12b03860c1c2158a6b109e41ac4ec84ad0fbe1494846857309f214dc31390c713e912b665e853714bd10ae0e1830720d610ac1e68967041a2562215c1c320d616ec215853914fe270c8e18a73098210fa215c1c320d616ec215906b211a))) (q (q (ReplayFast.packedGroup 6 0x4241a0829f03860cbc25881cd0956026c27d80b108d618cc043851d1aa2416c0068792839b282c13b409b8216126c1a085b7053e070c16b80bb091e131427884d1065e12c436e8109052612ac27d8bf7010e073408d8e85080e0dfc3ec8dcf01f6026a1a0c5b704f60a1c219825119a90a7e1d08341055e0a7c42a408180fe020427246dd8d4e1f2468d86c68d4f13142cd410b8b6e1314278848f0a5e16dc333856b09c2137c08581c3065e1e04361910b023611846b6410b891e199c27084c50216022c11b86a708d61f9c319905102c21c9474289848d4f131424786670ad616dc297810b0866164404584df08c21a9c6b6811a8d4f123c24d8c45046e126c5d985f587420abc2fa4667898a28ec0854651916a221c81c89208c9708dc30a463787e21bc2307c00d0042360c654460791de21f44558d25117917d673888dc8bb304cc103454d8a5e15322ebc4c708d2123c885803b144117268e18943125604f44ac433b8676268c4fd813714c513d644589231232228c81a8854866313d419845b3898e0d240588501811a45e227bc1330ec90006157800089af14bc50844b58b5a124e26384f088eb055405344298a6e172423a440583da1a9c12480e90c410e2e88884ab04660414294437b84921a7a1aec1e10992090412b88030a96096c88884290a010496295812486631fb43fa81370fc10cbe1fc8206865b2d5c25a431b927e26944b588d5047e2552166cdfb1a3a033c727429f9b6a370c0b68cc48507001465c41578e4a26140aa8a82814f17d4017404f86b2135a018c3c101c900be751802f1d4a055c6de80a71a4600a43eb8c75050500be753802f1d42029c01885d7231e348a018c02f1d423e2c30385f51d4500be018802f1b1100c60188a5a805f17d47538d230fae055c6de802f0552029c02785df0cd2381407880f91c763aa47eb831a82af055c1d6834082af0a7c1d8815701750a7e14f81571a1d0a7e0ab8f170c6d055e1d18ea7053e0e941d38156853f0e9c75383911d4213dc1bd80a7102e348c016918f0bb2192c14f82cd1d46113c03c8399103a1014754415787223a8405480a7065a0cbc69183030fe2344440d40d5832632ba053c0a71c0a032469180cd068236f2053cba31cae00c4064810c806300c470280f112e238ea018c7f91b123a9c2fa8ea30b66124c03e807b00ee30ec61e860f1cae10c436e83310062055c750830b014e11a4752807908360f0406a41579d4e0d7433386510c0d00c674d8e7b02ae2a3401840a785520c2c218804308d23f6c020807907160b8c176913b014d0cc619285b30ff2362475383291d4a0cc48da8ea08ff3022c31bce570c1f03ac70245f5873216ca00ac309073a0e5c00a41579a463a140ab8e7a8927124c2d9cea901f2381227bc3031a45124e1cc87d689233f842fd43e9826e3aca137c4150dd5091e6a68de30c1d075e7c7829281eb096c044400987c23ecc76c856d001203d424980712412131c2d988d10bea262400480f5092601c49048aeb022e188c34785fb092a243207ac26f1db20f84248920924163ecc2b685f509ee0fa407a891300122bac12381d70c6e3cfc85f8988892309bc1f08fb30ada16e466a824107d217d490580f51276244a137c009093200d490440f581ea124c24783e11f66126c3a440f58bea00240389209092a24342b8920b002e2622004ced91f6603d4249856d07c2002487e9209092217d207ac24701ea123c48640f59f6615b476c83e1001243f4904826f122633542dc84d301ea1a7a248d207131100264688009092224344c4881f092617ec3fc8692903f1244486898900121fe435e8f5f103d1fe632390d101da1fe2004c491001209042fa920b131207b41f4890d218e188c313868f0d7a17ec7af8493103f12649044491903e002412085f5092229ac4894491a4160fa449c84930922482449dd039026e262249cd20b03da0fa46538246903f207c468c00507d1207e0c48267048515ee51688d0837b094440f8b5b1415067e2bc84cd037a15ec234819e8af706f4549857b099a46ec49c8ac3037524e602c8069033a09447a88be707be2f8a0dec57b037a2e047c48fb6837b15e42668469069a01a4266857908d246041a1893923762f9c1a981bd154124e62668c5b1ea124de1288590823319cc08c44298b722a4c2148226832f09240cb49318a56402a496c52f08d615dc291491da09601c4157490f893201e2415c5250936123c41589e914b9239e4c28a41026e277218dc3d506350e2e1c582e491cb3bb469f83011dcd03be68380ef1a79235646a91c4919b42a446648d5919a298485489ba919b268453089f8914b043c6d5421183d6055410890be895f12ec25741d383a6184609b8d4d0c22450a44dc5270a5628c2435c4b91df1218e2ae88889057155435a882a9087222c49388b91a4e232a417cb0715960924551482b8a6e2c02414c8db0972233a410c8a3123e055442a4811845e3a1442a47fb828a050c01247f78ac60d3c5df47e99b7e105487447dd81163b123eacaff160e134c58145e9891e126c7cf4219839a120410c416782ce3e0a274c5e906b90a8e1518947144a04dc4e744e789d2139a3d2c5352119100e1f3840281a716dc1fc84c701a613c23c0c52f0f010d7617e835c8f2710c40718980832f074c0cb478d801a) (ReplayFast.packedGroup 6 0x18423b88e280e711dc4814061897211dc13888d280bb0e8424784990936038448f805d124623b446e88fb120e08e4161886b21ca1a7202ec05d0932249a02ec05d09320e840708cf9063e0eb442a8239055e02ec3e8804b1999017624c849b11b900be1d083ad0176026c0ab80e9093612641d6839d01721b2c07083a1091e13ec7cf802f001a3cc48fd805d205e183c146851f177208ca02ec2370e4601ca017c49b09320eb40ab80e901720e84070802f034a47ec1bb81c3007a40bc15782371a062372017c3a109322ea404d800102ae03a42db849b075a0e7405c86cb086e0f842478f9f01c213ec0e884c5047600bc817828d046609e402e822703d20acc03084690386247c46e8855039a334a030ce090c9a0184099830504d22c4458681ff14810c164c389df111a2ac43088b20856738243e881c3026611a41348061104d0a36704907d0fa2070c3e0813308d2340c134834e847708dc83e87cf0f8e1f0c3e684030fa503a635380b98936123c7cf83a109320004070809b0a5e16dc20e84eb188a0c1421b839d00220acc1b985790b1e0eb429180b906c213b4074828d065103a683e823b0be603a407580e51bc90d8611982131f010a361b080f91c4e367c6f880d105190d8673b80eb1c5d0ca66a98efb1dee377c181857a8643123c41c917b2271055e1d68156851b463c181836082af126c24c83a101c2026c0ab8551046639a469c8e1b019e3b8c3e0908708d22ecc0e1828c82af0e8424c849b00020e7c72480e10a5e2e2c190809b0176055c0e182af1bae332c6d68d9d019e06f20abc4990176123c23481571b9218542bd415782662e2c1ba80bb06e614bc1908233046e369401787fb02ae08e41578dd6851b0abc6e4426989ae14d453c80d70976119a11dc81510320c3c40942399246241c18788ec837b209441b415782ae382432885370aaa1acc30f81bd09ae119c4ea80ad137106f61a782011119055e32887b70f8e1f4c3e784bb078502c639288ce80e700d448f8157014d017606b8a79055e0d3c25d878e804f11a415b87fa8003017401380e121d20ffc262840f0162123c0de8891147601cc00081c30266360c042846908c60e8422883ad069e018444688bb163a1ff2000c499081e01740de88910936131407080b1091e247c51d8073081a009c04d837f047217141d083ad055e000405d87d110aa2bd40258871031a330211cc05d037a224435341bd804e103c02e80b1091e12640de8c73051a126c1cc83ad046e239446e41bd87421264070848f037a070c24d88dd01c2070c2db84c509e2126c11c8c450476126424d83ad046e17d211cc4990732079e1d6864a837b103c20680e100ba02c424785b7098a13c48a38499161e126c704809b08d20e847b3823905f2172c3ed871f080e09a446540b1881e103426286d70162123c51d40b1881a1b5c00280e1098a16dc04487a114890176262852f0b6e016402a805d000a203c0de832880bb038424c840f093600bc28a800b1c12006c247814703861ebc3d9878b0f621d3c3b8852b016100be03b8059060e002c00d814700ba1c82013c02709a213142db84f1091e1264207800b00fe006c07084c50a5e16dc0b08ac3005e070c77f81e7000a0ca62168590805f1ebc3d984d30f61009e26883b7051a126420686d70822123c48f80e121d2009c1cc802f08de3b8c1948ee0804f123c07081bf0742009a194c3771b220ca44764411882212648ba44fb837e009a208c891076d0a3624d80e1038606f4146840d0dad0a3607081c3034a0a3424784691ece44fc365840781c2154c8749175080d0a3624780e103863d9c89f841121d210b407081c308d214bc26281a5051a101a208c41103b9135e35a86b30c3e080410789b90f1d10962698922876f16dc26884c509e1038604d83f90b5e038218ac6e71e3d0a7e543898d149642fc4f041ad87ca0e1c1ee8c7b1681038604d8bf107f2131429785b701c2123c0d688c30b22109428c85170a36067c49686010b6506b604d8bf1091e16dc1fc80050b6613140d6850106a201b40088637174106b604d85b717e2131431b831481c30384234863281c303841fc81ad0bad03861fc84c50a5e16dc14f85908137131429785b7013611a407083f90c662ff42c88a97053f067c2eb40e1886603820cbc177032d038614f870b0dba16dc262829f09361c2c04d81091d8a06f426b8f671cb633541438469091e0edc07082f90d9e101e392840681c30a7c04d849b02123b140de84d7076e16dc262870b1ece396c6c180e319aa0a1c23480e109e21c9418284078c2a27a4354878f15d10ede24c848f123e0a7c24d870b098a026c23485b71ece13c4268830506fe185438685c086ff2a8c58189d3146625ec1a0c441095d0a7e04d848f098a16dc14f84f10682050c8e3837f14760014522437f868214bc262800517b10d06262852f0682090c5ec43418b6e131414f84f10136126c234848f0932199c7b38305065e18ec1db8238865f036c30a4239893608e446e429f875a3cca11cc23910550a263cd874b0f0e1d741f3843e8137126404d42778faa2c1c56592171545073649184d3124d026e1d6809a8217090c66a40b189a614ec25c84030baa092455e409b81362fa40588f33013502c604d8289098a14bc2db8a0b18d9026e262852f0216)) (q (ReplayFast.packedGroup 6 0x13142d6854b0ad6095c1708cd5016213c40278eaf050f20b41fe40b18ad616b412b82e119aa126c00d819501de12640db841719f21b5c04691651b06038c80683fd074e08dc30a80b08507111489041b7832a03bc24784c508d612640db82570b5a152c3f3851f0ad60b8466a919b00c2082e1d383fc836f152c262846b0a3e096c247822701ff05847f787e681df16b400d848f093633e417c80230022131407f844508d6051c002856b182a152c29782b10dae062412d8161004206542f484f1238e472c36180e3201a0ff40db83990b4e0e9c109820b20fa029c3e0880108de42741c280ee836f15ac2a582b100220e642a585a7074e084c3da820b20f9065600d8417091e131467c85ad0936065407f82f91f3e008c0088445068a11ac0348146832b12641418195036e21520cac01b082e0654046848f09320a1c24d82b68507006c2478499082e065404685ad098a13c414384d100d2126c14181b7056f1bf41df41b78a5e006c20b81950b5a019c2b582e119aa124419e81b7056e1b8a0dbc25b0036123c2d684c5082e065404684f10a5e33e436182e109220c5424d86b7009e3cbc1b181b70b9603ac38b43159fde1f9c89c428799f20e9c79c8ac106da2e82141c91f10e22ea40048283111229a4382428391720d044914281932e263c4b587bf12a9065624c819510aa006c24781950a5e33e4140864508c237bc1b1885310822144898883c8503131414341958036131467c82870932006c0ca8b1719f214bc15c82d708d2118432280091bde0d8c144887111f638544914195803633e42d6854b0a5e065436b84eb1816168c18a834508c219141ca8dee832b0a0400d8417091e131467c85ad0936152c2b5852f09e2065426882db05ae11a423086450506328c2438151018e04c40488153050600241a6837f026e1284444437f9e3a079a1a6c86f085221b214cc37f123d0a0624c849b05022372144c6d705050a0600d84c519f20a04143ca51068a065436b86e6850314bc24d801b091e11843228def06c606de43d88d9115244c446d4195898a096c2a5856b0a5e29441a683450b1e416437380779ac606da00dc195201e01dc02a84c519f216b42b5852f0036095c3168da509d640dc08d8299052e08a4143401b8e3a403c38981950502123c3c1801b0ed21db43ab846d0e81006e0ca8281091e1e0c26286ff0e06015400d82890f221cac29b81d30ffa1cdc099800520990a260f683651a921c6a140c4990e4106560ca900f09360ddc1408499091e167c1db82890ee21d3c3d3879d0f161df4295865f1f2a1e541d386f28b3f096c00d848f02c2126402d862d1cfe13ac81281c30f4e1e743d8878b0efa1ccc187835b16690a0637680052062002c24d8055098a006c826801d003216b42a5856b0a5e118c247846909d63c942d285a30502084c1ca8522876f22243b087b1076e10fa144c3770eb6070c099908d0a6e0a222ccc5731e9a189c0f6820112d604dc4e6411f8ad614bc7f386e3004a047c35b40d78662412c06b8139080515ee3098f4e8a330b7c172803d0b3d14563dd8897015a21d2036c06d00de00145c04287850e3c4a285c5ed1fbd140e2968c0308661be227ec0ad16d909de13b891e8853110421444fb9f8e22c2276c6e5011216940e084f089af1744405816d02d636c206ac16d01a912ce6d18d3a89230cfc5c9446f9002029c0b58d3688cf15cc59386270a05115e5f688b08873270c03889c4886f355c444442d887613f220bccf901e9104624890d0881f2fbc11341198276080432a81190c49065e25d8196881b12dc3d2440b8482067c3644407897a0fac5ce4403909202b441e43f1826602a43a281c287cf0cc45f643c39eb212d21dbc1330385028628980a086530f9c194439b87ea105a1bbc39b00110cce2ce8cb483b7073c0ed40a18a160282194c4b9066505ee1cb817a863f000446b419f8aea067a182c1e118ae2f2a159c4d31a3d0a3688d8a8884e311a421c8ca084d3036c888423b897212ca11cc8890aca38b2112c5ad0ad608920f3c7a31a3907362979080838b1dec33b9162834b176484d4157807a336a074c55f1b99038616284bd0276376c08b409b88161bac20583f1075218d2030c2370bcd01760e28878805f3c6c0e140018002026c2db86368003038402e80610002070c0998889124a40e445b400180ba031c03080e1167e000401780348003038402e81c300c2222400081331b4a19d4450406181c201741d0848f0aca018405cc57115cd01ce5f78a4480c31594070805d0742123c24d8061017200bc074815711d2227c16185391dd601ca0abc49b091e017407081c300c20e8423480b90aca00bc074803516e216fc2208157107a220443e8875061e0b0c0aa8eac82af017407081c3026614dc2aa87fd115e1acc33686b106ca11dc22b82c3112903a646988d910f61664449402f8932038402e81c308d200bc247849b000203a441488d91d6e21ea074cda505d6079a05cc8e111ee23c425c853708820c3c36584d11bcd018602e83a1091e038403088e111ee23c407488fc80c3038402e848f0936018433986bb2111018603080b90586237c46988d901d30c3c68a886a8173159429288ef163a238c42388e909a60d947af84410d3e1acc35c82450d5a1a5c0f4855d036a22540a986b680c3) (ReplayFast.packedGroup 6 0x2bbc1f5843f09722bca0a0c1410346126c52941a38282068c24d8ab68347176489641418282284c1788aa6828315a40a0867d0349050651c84bd02821924107908c828328e425e90a5211a125c0a0415d862a01e426382d91446294c15e849714aa14dc7af86b30d7a191c44484b7211a0f840d184d102ba12d216cc321156e125c55c853705b20ba2190c1ed1202212c24b813b14ee240a18ac49b11a50bde0a4820685d31554359861f17da22ba16cc13b12c50b3e1fa8bd0841b083437285ea841b079410642b7820623ca141c4c900d2413a140c001003509f67628255891e1402112c6990cc507ce1d987b883af07cc0eb86e083e71ad4359868b1d26062422782bb086d075e7b581d7097e2b740c483e10012417c29882431725075e0388f6b0c5a1344444855b0d661a6c3bd8876838f248c4388d19117106f612a8088836f081c476419987ea1a020c3c4fb1105059e0028b62813b0e9404e412f8f3e06ca04ec04306d215242b58005013a00d42d88ac7074e14c4119812e813b0e9c02182330ad6001404e85b1158e15241b48531025f04bc060c4c903c21cb437c409d87421524021800506d208d40878167044a13242d68187239e02747bd907d0181060e2988182830f001426485ad239e039a0b3c53106d242dc1d080430a920e8c002816703070fec5c9416781b2043c11a8f7b018239ac2f0906d0c79055e7d081ba8253010c038411f83322fbc5948186818308d40878035037a03647354043874600ee03b811f074e030403b83a50086154400283690a6204a4398812302ae059c1d090430076162c0c181e11f1e107c8888739030d060e11b919882cf0da4298812900ee154463180c082af04a4021847b0e6104a650581570252010c2b685170aa212341d08b4f1059055e10b825082530bdc2b6856b0742106c5b580f9172903061d383a3074a080c00280c1226e15dc0c4826703c206cc5498b7916ea0c8c0b38fbd1f350306264812900861cc423d8005018201dc1d28157101e06cc04681e1036e060c12286b6836f00142778ac683070d1c1d0820719ea2c7c83985c3168a036415686a115a62b2c55d8acc82af04a4021873108f60da4298844b008605362a8840e825301dc08fc3a5093d0306264811f018205342a88369008614c43988077025211ec226414d8aa2010c113811f0e6246640028531071e09f42c840c18086047c39880050a62008c224838f0b2205348cc855100860014060414d800a047c02187310892008c4ff411f96d63f0c07885fc818327fc13e822680ef010c1b480770a9a1cc41d3811f000a13340608447074a154411b89ff081e2f2a08fc04300ee1cc423280c1088a0e9411b811f0b86053473f87fa829b039436f411f81820e9411b8077000a0e3c2dc8c148183010c03b83690a9a15442988ba6812b237406c89bc80ef0e9c1d28a0b04a208dc13d8fb680870e9404a80430a3e1334235814d17c20e9c09980c1074201dc0fa81e906d2006c0d780b707261e1408f86f90426444208fc01b046e047c46e80d90be5047e2458dc10ab6428c35986bb0c3e1a0c07781fb1112047c25c8f6f036d053624d8095874a0e8c04a80c1808607d40f980c0812b0e9c02183a100ee07cc0f4800506d206bc24580c7012a04cc0a690112086162c2c08183033a071c0f0823702ae428c5f285f2838f07cc0a6803b026607a420f836103ae05d4140419d83e615440028417038e078c20f4183874e010c1d0807711ba0a0c1099111046d025602181f3000a0da40c18393099202520c1c3a700860e8410388dd00ee07cc002858b209a060c0ce808d05060c1c11b42838be61be406c41838b02162c0f980050e22107a0abc6af00f2235c3e08ff90505030606083a7016e1c9a021c04303e607d40ab8055004a146c0c183ed059e00141b3806e82af001402181f31fb2336a021c1f3000a010c0ab407780ee0e9c1d0851f17c2132408781e105d103060028369099e01ac16c803f209901de1d082b70a3600140608ac703e601dc26483a70e72358c0a6878885d307cc28d8551000a0da4298841f0e72197203bc2e90a3600140608ac703ea147c266818308d61f7418a822905161ce403b43158a3e133417481f50a36060c235800501822b1c3ee81e103ad0ba67a2851b000a030429883f705d1030628d80050afe03042dc82b7874e043a141cacb105e28cc57d81030c410a06421855b2146181c35984bd0c3e07ec44241b7947240e4553411f92ea21e2085c207021e08dc06c80a71cce393c6838e6b1b0a05a4195898480c307d400f855100c2489a06cca470fa101065d580d903ea00640108375001a0ec4020852f141615343af40ef88ae220a00dc54b01de466c0588195003616b42b5810b000a305438783fc8217065400d80b108d2070c15c84c50b5a15ac297811f09e212642308fe703060c8408586fd224e0abc0db410b8ad614bc05884611fce065400d810a836f135c140411f832a006c0588cf90ad614bc0ee84611fce042e0c185ad0ad60ff408540b181de065405887e90506026420a910309a2126c00d848f093206dc20b85ad0ad614bc2318fe7023e1fec01d803f0c1a0adc1fe8cd5048604141df42b7882a031c07e848b07fe0e9c15b87db01ee1c5a15bc7c113d20a6424188a715c102c624780ef032a)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc0d8819f08d2118c0a18145091e14bc0218fe700120c642dd80c102f607a4243805500b60d120bdc55b0d66156430f81fb111205ec51384d3094644ac50b41958932065444541b988d202c20cac4991172126405188cb093200f4099848f123e06c42348001032a2d440db80b116a506de29d82b2832b126401e813317da1874781848f123e06c40cf846302860514000852f032a3f9c18c8927124642ac48341b18932028c01e848f02ff16fc0bf419983d607b4447412d8b7e04b20bfc22f006a06da0a6ca0d02aa2552096c22f036d01ae0f191e4807b00f40cf849b0932123c0518001099a14bc0dc806b029a071c00f844702fe0744002880f245204b41df82a508a2066489780dd04be00d407e81a7195609da0ccc22f0d6e09140cc85cf19ee23220ccc199123d05fe0dd81b10b06163c0bf84f11c6a0d220e3c06b000a336a0a6c03d099a0fec8b9406b84162654289851f0e7e028c0e381b9091e133403585810b1e27fc1eb822680d700f403589950a3e1cfc034819f091e133411f800500da27fc0a6423f899a14bc5be420b800a00f419f81c700aa191405181b9033e123c66a84ef16723fd476086b6838f12640dc80a3006a069c12f803d033e123c266852f038e17dc27781a916ca164419e822f1daa3b5c6008ed100be34d20e3c48f099a071c7fa8b3904d5071e24c80a3006a20420dcc5ad007a1334002854919f206e40e3820980d213b20e3c4cd000a06e467c8288837b16b436b84f0807b00f40de848f0146000426680050036010c8bd89ff038e265428f86b703b609820ccc9270a7610940cc41c7837a010c8bd80010036001401e848f099a071c66d403d891e06f42778b391fea010c8bd803d132a147c0a6403d837a133427785830376010c8bd90ef0aea14bc230803d19ea0d9c24341d58086328c1fe41c78a0233d20dec499014608bc266848f037a3fd454785f7167213c20dec49b0002070c24c848f014e0a3442a80a7123e055453e8a8306b612ca0dbc821014d06664939075119505ee04288830802288c1bd8a128183156c359861f111a2fb445d40a3800213342978e7f048216e40bd80c1036e066405181bd038e24da051c4cd03c20ce4051848f2279071e02183fc833313340f0833902f606640ef80690ed632842348344833316e40608e7f0936102c0db8001037a06620dbc4cd03c20ce426880c10936028c24c85b904820004297807d06ae01bc0cf859104e206dc1148314836f12ac30a824511ba1a7c46f406f948a471c007806f02ad053e0a784aa81cb036c11940c1a05e126406085b9048207240e3823301ca17fc66a40e581ca11a465080a3091e16e4266850104e1039624c81c7046606dc05180c1091e0724000817b01ca0d5c27240e5865e444438b80e50bc611520e3c0a30182072413284aa836f1344060848f1fea126424d80a3108a224c0db84ab014e09140aa891f0d3e2c020dbc49901460304247814f0c1617120a7c26904650306000817b0b720904266852f179612640db814f018216441058232836f13340f0849b0672000405185b90816456c0ccc4ab1e3a44420bdc49b0b72133429782410ada164416780a303c205ec8e58255060d05ee2dc852f048215b40bd81db059e264c0db417b8002264c255911109363c72051c5b9038e1dfc0e3852f0332264c73f8259093615240db8bcb028a050c23182cb0666466c051817a838f39fc294809d000214bc8d581e1048213341fe81df00d2055c24c8bef047d06de5f78f8d0411053e0f085b9099a15ac128827d1f2104960f085b9048213342978bcb040e32840cf8591067e1cfc8e383388227159c63b411199f214b40028ba50221042e29581d4812b16b42628127012a0b848e74095824e000400d8035036e12648648b37168a02543aa873d0e9e049439940958a9215ac1b4852f0002006c24782ef0936025424c81b719f245940938113093200041d3839123a6042a089c0010036049c1178035036e15242b583690a5e123c177849b012a0e9c3e8832102263d0c26a8e852249025624781270002006c01a836919f215242b5852f0246360c7b3814f05f20e9c1d2810f046a02520dbc48f05ae0fec2628cf907460a448af8342824f0e9c0db82d70932118416a848f125e00bc16e8075024e1c8438782330a5207940e341b7891e2b041db84df0a92457c24d8f39036e0da4000801b09be134424784c50a5e12641c2846b038611141d3829905f2114a1c2c03f071506de00083b709be457c00d8f3906d215242b5852f074e0e941e48a5904661c940db84630246360c1c243c986d20e4c1d283a70002006c0be852903ca08cc3bb43b78c5a05f42628cf903ba0a9a1c5c56b21850e160fb83cc86ff2fac3fe83c921450db63dc83e70f790d862659172869b41142e94321a0fa03743e8431580860efa178cbf107be124a16ccc4102c108fe1ae838a83af04dc11f41a58abe1852088c1a50b5604440eb84c90b56150403d84ec83af1b5c2a2808882231b5c264856b02221b0c08d861b03760fb47ed8a50834b15048c38687050612c43d480888347157c281414192120504469849d120d057625d81ed16c10506469814109360574480807106ba075c1de89b1126a171c4f6415d80020ea403c414182ba05045178079153e2b7c0e180010266) (ReplayFast.packedGroup 6 0x3c00f80fb076202f40668b7316fe0cc47f68b6901962dba066c3a90762000c066855b0d66187c184875107fe14c4004852f036e0db40a080cf01a22eda066c0030a5e14b446a87d1054230a45dd80d1019a0a2c5e440fb8a5e14b424f407980f2125446c81fb03f214ec46d84d3044a235c44d84b70b2e03ec3f141f980f207e41058a350a562c140fd863b096e19ac3478e551089089624c80788417243c03c41fb90f622a403c849911ae07b442285711caa04ec83f41f98932235a0fac3a50756002203cc8dd00f207d418f85250c76156c35986850cf507d643d88dd03f207d446b41f9800201e643d88dd03f2235c0fd8009041601e4021889280f307e446b81fb001223742ad86b30c3e21ec3ac88610dea02a403c8200841719d41f88c0c83f723740fd85250c76156c359867b11b612ec43041fb83f2009c46b41f991ba149431d855b1f9207e434285cc83f3237443d81f5a40e211203cc137108900f647c844f03ea01e401e8009058e22244298d09023107d600d849d124500f6491801b807a006c00481f50aca06e4858888883eb00f400d855b0d66187c00485250cf612dc44481e990a61c6445b401b8036073614080c0803703042ad86b10d66006c01e80090a4a23d448b8915121622142b284410a6e469c33d904b1cc22e64442890106ca313c459401b839a00f400d80c0839b00f400480250a4a156c35986bd0c8e073446289170aca19ec730863109b20f0a0e6c55b0d6600f400485250472073401e800911f2171c42441cd8ab61acc336868b092e01e487b873b04de24120e3c5250cf606e62b785650aae22220d6c0092145066667c81bc832b0f941ee8f6b02e100f6060803d0a92461c12d817f898e0fe404d85af0d86413a0bec3dd057a19ea05cc071110900f604d80b907ba081c099803d0ab61acc4dc81448173081c099809b02fa37fc05c417d840e04cc01e800113b2155a0a2c5250cf6155c15e40b9946e2fb4252403d804a000401e82e106f100f626480c104b615248c3809b0dae02242cd828309b200042ad86b30136149406380b90cf6081c099855b0d661a2c01e84370a9d00f610381330ab61acc30f803c8183009401a404788061ed2012c0250146011a012c0470502011c24d804702fe05f406085490a5e33e40a28f39035a031c247812d004a134427c85550d721a5c85181990263222425d81b9125100960608549008e14bc67c814502fe00941a28d4502fa031c29285b10ad6123c294812d09d625bc03382970b4206542aa86b30c3e04c40e389950a4604cc1b181fb0d5a22242208886838f14bc28e8445169104c629785210a3e0e2c4ca4025808e05fc0be80c10a9214bc67c81451e7206b406385b102a2132c2b582b905a20b6c247826b025a0654230846909a2155435986b90c3e19b434b802503d204c40cf90a2826306b40e390a2804b14bc291813106ea00920e3c1b110de219c23b89c108f20a7a0dcc889110e11e44d441b18976431c444419f907612ec429406586a60512017c4cb183200bc1fd806505ae2bc20cac539101105fe0238001008e030424780c70916070c09990a306fe14dc4e84141990a109a023c19f0182164c02382fb0282159c292817f0ab60d74359861f036e0f8c0dc417f836203040bf8593008e0bec0a080711516071c0388553123a1554359861f0cda382c0ca41c78746011a0dccae30cf506de24480ee83630ec4023419f8752011a0cac767149105fe24b804682b33f6c28c4047808e056426c902f076905660ac80470d8e13642a385b109c604b20acca6b008d05162b583c7174104b62d885a508561bea060c415025a05646d28071018205140adc207026641e20acc5b107ea1a041aa8158828b04b46d28071018216c43a3814507ea1a040acc50d0a120e6c1ec85a70df61eb40ef41459b4a01c40608a070a721f7c04d8883147a0fac2a7908c825b030417b86eb07ea15241b8839f0612362a060c0c10a5e16c42ce83b11816050c09683f50e92110c6b641438a9240348cd89710ea62cb2096c5490a5e15ac1e3815a824f22dc25d885c81c7222425d88588183030404d8553077e10541b885491add03061f981cd024d02c67b38d8301c607e203fcf4717da29b2039c61f0ad22fb4626403d97da22dc25c88aa804f0064051803d08d2000401380b10069009e00c80010146123c24c803d037204b200cc499014600f4247817f0002028c24c80c1007a118c0a181450266123c00c8027061a01cc48f888b20e63704295807f0c46189c34c857302b2065459184b916b10656491886b036e2b320accac5159221ac557407f8a562fb45628ac9155e21ac25c822480e70c34099852f21121acc30f867901de01cc0fd8bed0a0a07a427c8ca305d21c0445d40738a4a370482f888910ee065433d40198032007403f837705b209840398525033e07a435b4073923e1d8c3d987b10e9e06dc3b840278002028c24c80c1007a04cc247804300122ea403981e903ea009c175819f124e247c44581fb0c461a5c2128158833f370484486b30c3e19ec0fd888910ee065625c88e91486287c0bdc4d306f5056629d84730882222456b8405158901ce24780c1007a11a40a1800502b2118c0a280a3099a14bc24386b71586450403940c1836200f423480010162065400080a3007a)) (q (ReplayFast.packedGroup 6 0x24040518866809b0ecc1d280bb110200dc115849d00f21f1c0268cc50096212a026c0ad11e100de01b8907009a01c4480404d806e241c44080a3113219d44338137109500de1d583b3074a00243e38881093a01e444c88f103d60e2416383d080670784191402d93322c646ab8b20805701c444e4029840600d2001c0030afa161427880cd0052013424b804e805300ac05e850f0a5a00a435b80908053000c0158c5d017a30fc5c1816f009a0bec297853104ce076430b85db0d7e1b340298029185603242858bc28057143c2c480bd000614242be802d100e138401582970526089c06680030a5a08cc8fb8b46805700ac05e850f0a5a1adc11780f317e500b628480bd0a1e089c2c480030afa14b4067829701ca0a4a015c02b019a0f541a88057009a14242be858507520bb46f484ec8057033405e808f009a0bec1ff80030afa161401980df00c6032c01b84f109a201442ef866900be0624016802b018a0214617402d8066013401680df017a018c065803705f6000c02885df0cd2017c066857d0b0a13c40e4835909a21b0c0c480bd0196013406683ff07621ed40428153180d018e01680030afa16142788121238d00ae05e80cb009a0bec0018c6518622ebc0158193235d00ce01680bd02ea013424b80cd0006161c297857d0a62161401982b909e213441ac85c50036018c06583ed17ea0d2430240638a5e14b44d28c9b134100ce026852d011e02f424b8b8d05f603342c385310b0a2e1401980cb00c62e5c1ac85c506862e4400d8327130900ce0478b890a5e2fd40a48b5f031200cc19584e9172100b62c3852f0a1a0344268802d01aa03341ff80030b1216145b981b3010900b601680df8616013206ac5ed1abe039a016c04d017a125c06680d1009e037c01680d501da30fc07b8bce81db02f402682fb0a5e1424287852d02d60df435f81890bba18640ec82670636089c01a40d5809a125c06680d1009e000c62e80f717a500b6014802d0d822f12068c0030afa161427840cf8a5e14b40b040bd809a03341ff80030b1215f42c284f1092e20e4268826b1fea06cc0428c29042e04aa042c52f0a5a14c446a801b010902461178c6a810b021419d405f809a0bec001805f18be0df4621405f809a0bec02f837d188e2f6c624404d809a023c5c4807901222e1417e8b90812301345b480fb0a5e14c416f804d017a02444cd80030afa032c2408492817b000c066857d0b0a13c41ac84dd01d61b0c5b740918a6214bc16f8325009a266c5af800316f607bc5b9408f87320332026c0cd073201e4026809100f214bc29882df01a1013603c804d011e024618185f0811f034403c404d809a000c298852f0b0a161c27980cd0afa13c40488bdd011e0d2407b8c8101d60f7c0458c1a811f14c464b80030afa16142788c6100f2033429782a90bf205047ed8f1d011d0246001857d0b0a13c463085310a5e161c2798079019a10c40678c95055217e47ed808f812202f41ef816d011d033e20e8c970b0a14bc298878d064a0c341af8bbd0cca0a7432d83110782039c5fc80f117b9013629785310b0a161c2798079019a000c2be830101aa10c42498c1f034e2ef401180ed186601340678bde81db14bc1f6404d983e000c63380cd02da013407685dd190e18641ef81cf031615140c08c58834f307c00180cd0bf202441ef80ed190d0356298852f00f20c0419280030a5a0efc0648c67034e327415485f91fb62ec406a8c32834f000c2be858509e214bc298878d061a03ec06683590b0e143426c8d5f083505be0018c3f02d63172068cc8d19220c045c2405f8006319c5bd805f18c90336001857d0b0a13c429785090a5a14346b7875108fe127a065c0cb019a2dcc0b58c22819b05b42f740cb80062dec6138169187102f68fc8c32811f000c6308c8118361b145d64063970a2e245b9862f16ed00de0318b85006e2dca031c02d005630b2001c063000607e4066406380060334287808f03f602f413c80cb00c6032429880d1019e02ec5db40cb819214c45b48b6f0176032a0a9c0c90a5e14c406880cf176e142c5e640bd817a2f52047c50f019a000c0fd815303a214b4047816f045203747b08c2882df1f443da816f0ab5023e28780cd000607ec0d3808e83f70a2c13f8f0e811f000c066852f011e303a0d3c003019a14bc0758bd5011f08a40f083308007033429780030292023c13c91e702572f3407b8c2a811f023c24b807909d603340f291f10a5214bc00181490a5a30a463f8c7911aa0cec35a86b30c3e04ac638830116fd04ae066852f000605242968c2911aa04ac0f2852906760e6463e859518d609fc6078bf1084206da0b0c1a700e20b9a066c0cd000605820dfc169014d0586296822f0a5e14c40a48c2911aa0a8c2e4801b04c60cec1258c6a819b143c06681c1037e1ada066c0031e8614bc0a481d10a5a14c40668c0711aa0a8c00d8bc706750336297814923ce03ac5e640bd96fe033c607408f817a03340b0852d000614bc0a482a1244a08dc46a833103f6023c60780cf17a907ee284850f1fba087c01a4161800602f40668161017a07e6284850f17721424287822282c314b429781490a6208cc5bf8c29014e23542e4833102d201c44c58a3f12a1050603c830118e10336297852d0762127a05ec0031fe606fc297853102c2) (ReplayFast.packedGroup 6 0x734060854b003600942b5809707ee02d41038167029102d68c3809b0b5a131c06884b1023608241214097839a025c2ad86b30c3e006c04e81b6812f006c04e80c10ab63f242a5801b0a4a025c0178113012a006c01289d907f604c204bc01b004a0fcc3688131040d00de003884f107a025c2ad86b30c3e21045f68133006d025e04b841d0036002405a878f10a612ec00c883a816b006c42b4097812e001c4274037806e070a04bc001109901c61fe8052800f01c40b880b50ab61acc34580970266355c0038b0b0bca156c35980070a4a12f48f7816a816b025c2ad86b30d1604cc0b08d57000e23aa04bc207000f01c405a8043000e05f42ad86b30d16034c03c873b1159001e0be855b0d66060c2b880b50202426c34590210572034c03c873b026a04fc15f81290ada0f042ac861f064a3f1c05485c30036002409288bf000e3f1c04b917711f9001e004841d07de001a0c1c31d02fb04042ad86b30c3e07a2094c1290ab61acc30f810102fa2fb409d866d01a601e401790f7003626442ad86b3020205f430f818317da04ec063840d10a5060e080855b0d66187c0be8bed027604a41c3417d816a01c4021855b0d6619b40698079005e43dc063801b15662ad425b92030f4905c602180b4825304a405a416f899e06ec2c181a081a70ec41d181010ab61acc34586b9016a154c0b7817d046e05c481082b901a6060650580bc82e3187c0b8417d874602ec09284130c1105be1d181010ab61acc30f86b9016a05bc209817194f21ca47e3813b12d105be1d18553003600240808237095a043c05d844f096e2f9453c8daa8283156c35e86470c063b341bd41018ab61ae405a84cf111205bc204816f0202060c00d41018202220c2ad86b30d1610dc44484b7089e0502080c16f00e2222425b80b5099e0354080416f800a02d2069c6330352034a0a0c879056a0502080c55b0d661494021817c816b04042ad86b30d1602d46ab416b963619ea0b0c4bd0b19056e36d877482a701e41cc8614828747a4445414198d22232098c24301a104be24785490b5a0a042b6919b181603cc24d90608187030c2e1412b898e16e40294125899e0fe404741239b2e3b2c0c98e948243052405d81e701ae39c2032c2c50651000e00180648207000c0ea40fb8006050a07bc003025d03ce0018bb481db000c67340e78006086200ac0030029039600184e681bf000c3bc40a58006029206ac003118503460018b92819f000c35140cd80061c52065c003235503260018c24818b000c10a40bd80061e6205cc00323a902c600182aa815f000c1774091800637ba047c0031e51021600182b080c7000c14740578006048a029c0030b21014629386d4806b003c008844c805700ac000803500360024013855b0d721a5c028844300ae22243b790a30976014a02bc55b0d721a5c359861f0012006c6e090a300ae081445040578976015c41d405f87ea00ba028c02b091e00ac0138035003600042628a910aaa1ae434b805108d604cc02f8889110e20f4446855d10e9017e00d8a910aaa1acc30f805f1e8e20fa02fc01b1522155435c869700be006c54885550d66187c00490bf152a428c25d88a080a300ac01a82b9004e006c6e08a910aaa1ae434b86b30cda187c00080092146067c02883810a0a06c402fc86f00af21cc436855d10b5014e01388891ed204c2028c6b90d2e1acc30f801b053e225c0288863149d014635c86970d66187c00d815504da42fc0da886e806b00ac028803500a60fec37a8f7306c1014e015800100a202540e180b109163824099848f15220dfa01ac0350b7200ac0288095091e13140f2917880a3009c015c071005300ac014889c805702e4015805100e2009402b86b30c3e412c7054051874201c444e807101720144029802f004a015c3588f030d66018c02f891a80c7187c7a38559169627bc45891c90d4a1d340c883c51261017e129918280af1ad40c7405380e2009448d80530d621ad2029c8b3113a1a3448d402b874e00ac02b805100a62b8c0128071062622cc48d86ab09a20c5c0d6405780e22274012807101720e9c0b8865300a22b8c85e4053876a014605c805100e2056a028c05100e2242c012807112361ad435d86830d623c0c2678241113a014c3d5802e80a7000c2b683f51c9901460388025123602e4038889d122e07ac35a86b30d623c0c17980030ab214d41208525099e314c459802f0d56357412791c909520f2a026c61500f100be017804d120d013e1638078805f013c017801b1212190c457402f874200ba026c3ab005f23fc02780510f8e040c026884b005e043c24e807900963432028c3b30099013e01788c0809b00bc46088ff115e22040268133225a241a026c1ed009a345c483404d920e081c1e78037003602ba01bd1d70e8900be01788ff0002013c01b804d120e009448480510b760e840ca404f910200dc0268907004a242400089ed1d262cea01bc04d120e00944848037009e0134483855b0d66028c0f08a5300a6034c4444053809a241c012820f147212f42dd404f805e23fa01bc53505d204cc09283ce805f220420e804d120e00944848037009e16ec0048043077a00bc7498b1280a315c42b1840d13d500be0268907004a242429a82e9026600bc103404f8ae2013448380251212158c482840d0976))) (q (q (ReplayFast.packedGroup 6 0xd140bc801a819f18c4046805509b216b4067827522c2302c08d40cf892a030c2b585ad098e0f4c004848f019307ac0e18e210035023626384d9054d015626384d90b5a13c402a86310dd607040468418818703241d581450756026c017801b061e0eac00d800103d60ea436580c309a2129a061c01b026601e4227809b0d960e8401784d1018603240d3865702d604f40b840c98d96138467c817e818701e436584d10742006c22784c9000a03240d38c9b02ea4472051c325061a0c3c01788230185024e1ad8078811f3c440b3408b889e2ea42b380090b9a19bc0f590f7003d01be0cd80ee80a70dbc06f40238b72078473f802300a604940378f9100d20bc413d8a0a80df008c029812500764444083819f01762d9a029c023007601bc05184c903620b7c029911108662e1c0474053814601bc01d82df0362008c264807903c216e427881cf0116042432780531796127c2f684d908fe11c413280930452067a029c1e10b72132427884d10146014c0f5408b83c216e426484f109a2028c037803b036207ac1208a4500a705d464d801a804701bc01d80a303d609040f085b90992008c0d882df170e014c1fe84f109a2127c23e83710036116c07b4023811600ec037824103c2028c2dc84c902b2008c20f853309e1022e01d806f001201e405181eb01160b1c09380210b8e006a045c06f014639fc0f085b90992022c03484f1093e137426d8088811716e412084c9170e014c1fa81e1014632841f69155068900ee037803b00de078405185b90992053c27881cf093e1364132407d80f208cc1c6861480df006c05181eb048207842dc84c900de13c4268807d03be022c035407d814607ac2dc81e100de132424b81c709e2104c36c86710c460e8c03e84df191e0d6408282450b7a00bc0868bf10762067c0c38767049a033a086c06f00fa041413d8241076206047934105a22212ac12881250e5d01f6051849700de07842dc84c909e239fc56c84ab22220944092811f021901be8178497048207842dc84c9020a01f43278157235a44f4037415783c216e403e864f0146047e11481cc80fb0ec4082827b0b7213240f082411cfe01f43728a0b00a610cc17a408b82ea13da03ec1cf048201f4084808b02b61cb40ab811e820b125c88884ab03de041489e835d046507be0f084c9048201ba0a1c00103d5001e003814283d7001c48c41e9800e20820a6c0070299079e003832083cb001c3e841d9800e16620eac0070519036600380d8839b001c27a41c9800e23320e3c007123d070e00388d48377001c47341b9800e44920dbc007229906d600391f48367001c40641b1800e18fa0d6c007162d06a600386388107001c04141a7800e1cd20d0c00703e102ae00380aa833f001c1574195800e280a0c9c00721b9064600390c8831f001c59b418b800e429a0c4c00720e5060e003878a82fb001c3a7417b800e1e9a0b9c007150505c600389dc82d7001c5204167800e2b320b0c00710a9051600388ec8283001c488413f800e21c209ac007145504c60038a1a8253001c5064127800e2932089c00714f50406003899e81df001c39940ed800e2792073c00713e5038e0038a8881a7001c59140cf800e2cc2060c007155d02f60038a74816b001c3b140a1800e271204bc007119501de00388b880e7001c4b54037800e249a019c007130900b6003893e8057001c4454029800e2552012c00712b90086003898e803f001c47d401b800e248a00cc0070502020a003c007091e00ac00f800700ee007c00c8007003600940e1401b803e409c2b6802b000e360c7b3834c803300bc2ad86b11e0600b400d8037003201cc2ad86b30c3e3f2429280290976044c07781371105006600c80a3000d007e019802a801b007c0068021046100ce00c80070ab61acc30f802d001200dc01980a1228604dc0dc80a30ab61acc0048096814300cc00380190146156c3588f030d721a5c359802d0012006c4378565012e07b4247887310da14d42208fc109a6352423983ff06c60bac79740978a4a049c33d40338032001c051855b0d6600b4004801b0a4a1dbc071867a8033006c0038033012e006407140978036001c01980370032156c359861f024e450c437848f10be21cc0bd886c80e721bc4398869215621b2019c55b0d6600b400385250066070c099807317f6156c0e386b28067006c2ad86b30a4a00cc6e0867a8067001c016855b0d66187c7e4852500121bd4054818702260094017402d8002001a014c86f1112450c45b4025800e00941b5802b09960fcc2b68553074e15443688f1b1832147c050823701da033c11380e70671009603b802a800f001c012801b1236001c4598885057640e2012c01b004a001c48d4025804a001c48b4025800a00a401684c901aa00dc0128207179602f454987f3006500b62648029000e22cc2db800702822312012c1330b6e1ad435c8a57003600dc01280bd022a05cc0e8849309a22aac34f40258d6a1acc3458007153200940a24029800e242c0038029000e00b44598e610d6a1ac478186b30ab2001c04b88c506f609243b984a319b208f41ff88c7005d025e35a86b30ab2187c003888520723f1c0998bcb02ea1b4c12284ab0452010c825402d800e22cc3c78007240a2c4c5a1899311890096003854f005a40e429e8abe8037) (ReplayFast.packedGroup 6 0x91401a82bb0aca05241d9810f0f9630141568ad10aca1f2c2d440358ad6030c005854b002e0a0400c85ad0b460074316824301a201e4010803305763882019c0090916014c1dd80128043071c00d81eb035a06240334019802e0a0400585ad093a071c0f5801920ba18b4122813f012e10440b04019893a006c00b828103d6070c26887650016071c00c8faf0d26189c01081b6803b005c14083e1003a1274064402197da01da00ec0210016152c00b8281006633e417c8373018a40342b580850296004412d80491932163c06185ad0732168c04c84eb0426086c01a861b12de02fc00e4033804201e42c78281001616b42b58033005e0154034861b00a2168424f825b001615ac2af821c80a3005c2a585ad02a20a0400580c30c5a01941d9855f0292014408781ab06623a3a032c0170502030c03240698b5a00cc06183fd002e002c140854b005e159c03c83e1074a071c00d81eb00cf1c240334055806600bc03c858f0a96030c14380170502030c2d6856b0c360154032c1eb0032022a02ac01705020ecc2af8120806b0ff403a815f074a1c940a2402180163e7c0108033882a3aba010c00b1f3e0a042a5842f066e01e40d2849e802f152400b8002803b3a1406e81ab0f69005e013800b018601542b2806b038e07ac25b8033145200740c4849f00ca005c1dc81ae802f005c3cb81b3036a0b242038020803b009c0f5801d07ea132401a81bd00d2134488584c30691019615c87968067009c01980c300d607ac02a818b1c4204cc03784eb02de01a4032406f80d6009c264801d033100ce06184c90b5a15ac021800500e1005e0608033002e05aa035c49d06ba009c26480c30b5a15ac0218005241a0de40ce811107fa040c605905101f5015601380c3122e027401e4051911201445958abf242220ca028c0090ace01542888051127a1ed44ce8973097e042a028c0090ace01ac03789cb15360144402406f83da2fb4311868f00de278c81587ee80df12fc2fd806f106901ae4588b4d070627c202ac00900d604ec03988b111e607b402a81ff0fd501ce25b856700de1bdc3de406f8ace042c45f84fd21b101ae25b80090ace1ed403581ed00aa40ac499406b9162042c4af406782e2030402a816a80cb00141bc841680270fcc1b580131abd00d62a58a2901e9007605a801b03d601bc0be4003800600742a0800b0b5a15ac24e8cf900ca00d41ca825c80cb03cc17c4035803a00d424e81a500f100d600e849d00ca150424c800b0ad602c43c682e5001e07dc01a809080cb0e9400e4003803a0e9467c801d0a821b1c039855f093a131c03f84990ad604b400184eb00ca08341ed86fb06920d0c03380b105c901962b5800b003a150424e80650d8e01cc03c855f098e12640d28529024202c47ed824100d501ce041801d093201cc16f800b0dd201fc06183fd019605242af8e85086a0ecc044c0bb008e371a041c6c70e0d01fe00e849d003a150400585ad0ad6302c032919a80e7127400e406581e6418202ac13d17da188c30e86991f7207b40e2401d801616b400e91b118aa307200ec01d004608bc00581e9014d0076015800b038e006c220801d012a07ac0e480832036015200ec52b0016071c22080c30b5a00242a4801d00e60574016401d8a9204fc00581c708820074263813700ca02f40e98341048e044c26881d10671019600581c70b5a14fc85f86230c3a1a5c3148f49048a41044ed401d8016071c2d6801d02d600cc060817300ca11d4117802302e242fc30e8629186a091400d854920820d02032c00b0395007600585ad003a13141358065003a009c24d80790b5a02542a481510016071c00f82c300fe05340db8e9908d239e203fc01d004e030c00581c7003601fc08080e31162039c29f81d701e2084203fc01d004e025424d801f00f2006c32f802f025e0072032c01d004e126c03c80c3012a006c03f8089026e039c03280ec811300740138095093601e400d80c311060194093405b80b60534053407f803a009c24d8079012a006c06181010042019632f812f005d016e09b84750141007600581c703d60d1c25e801d0386008c02d8161027604a409881350ad218aa00ec1eb097a002c0e390af03d612f400581c70876030c00e888302620fac27f401d83d6019408b801c80cb07ac25e800b038e10ec22c868f0186040403983eb0cb1015602a8bed00e5015681a801d97da02f2005c0c30b5a1364375863100aa002c247801d04ae125c03c8089092a02ac0f581490386302c00d802f031e43a421e8d570d121a4434986950cc2189c03f82c5061e08ec0328e89066a06dc0c681b901c210e203fc07f02d5022600e8495004500762d684d90016123c00e84c909e1016e0618188803b125c00e8495038601540558149001618c437584d900f207ac2a3856b00b63a1423d8485072a02e200ec495046e036c0a48495038608dc24a849700aa0e9c00e405b806600a42838072803b01e416f81a71bfa03ac728400b892e13642d68c0b19f2002c2478495068e07ac02a80c3031e18c4017856700f2074412286d703ba02ac0e18f23058a023a005c07900aa030c005801d00b6403c0178495091e05ec00d818303d60b8c1ad8ef480ab18c404681c100aa131c37580c30b5a15ac24a80cf03c600141e98009091e07ac1bc808906a2)) (q (ReplayFast.packedGroup 6 0x1ee44cd87cb02763a42010c0070175007600b810e8033000400b83ab1149005e000855f0002005c00e801b000e02ec24e8cc50032012442440198002127400b801b000e02ec00c87b4802f0004003801b008e007424e800300d2002401587ff0042005c00f8025085a219437c802d1e4e266c1f682f90099007e24c8000803b000424e800103ea000400e801b000e000c010802b002e00bc05687ff09320094027842d0f6e0904016899b003d00c6027834a805f000400d8007017600660748001000e006c05d802b198a2f042a1804b0032371c1cb8c99045a021c6da80a5037d0076000849d0002126400e801b000e011c05d81491061007600084990036001c05d80471782090437c84c903c212ac8188c8b006a331400e8f2702b637344cd804b011100b6182802b892a0002014c04f0231009e1d58000804b000400383b32095008e0248cc4803f000424a84990b6a05243f28d3703c2327a00dc3b30001005e00083ab1106127400b809310fa006c00f8023007a017c0954023800620f4446800710fe000424e83ab1106013c23b86710cda1a3c33f83af1ede216407e8c08803f000400d84990006005c0f983ab000e00241d9849d000a004424a8021003e0124025892912a612fc3cb401f8292001c05d8cc501ae347200dc1fd0001006666280511b91005e00081f30abe005600083b3000e02ec26a4013893a0002008c55f0001003e69a8e8b02da3aea005c8bf056e1f12000c007005605840088023000204dc09f400180020024007843f00ed00060b0800100aa007c015800f000207ac03482010c461a3c72a81c7092e002c027845e8023025c008802b027e000c00980368023000c008400f801e07ac25b801a801f009c007401380ee0fa40b04011804e064c00581eb003612dc0158b9d02c1003e00d84bb027d001e1d2800700460e941d383a10746003c11a810f01b2341c009804b00ce399a003c01102920e9c1d2800f04660e9400380230022079400a81eb0746003c0e18d1d0092012c01480250af600b2003c3a5001e08d41d0810f01b2393c1d28011000e07aa00ac3a7074a003c11983a5002e3a4401d8014802f0e9400783a1002500561d281c300230e9c00783a500220e84262848f002e11a41198a0b00ce079c1c6873900c6059400a401787460e94008800f06d20e9c1c9807d001e0e9400883a10dea009c24783a706d20e4c2bc823300060e641ce85e9015e029c0ea802f046607940f38dcf09aa2964200874301a500461d38011007e009c8df4011874e0e4400840159d0a0582008c38f06d200440138641074a003c11984c508d6147c01c81e50002005c00a85e91e4e1c940dd82cc802f0e941d1800f04661314235851302a620b2008c3a5091e071c001800b01520e8c00782d701661f9c0f28233004e006c0c981630022012402d8d1c802708d408780d91cd9003e0098499074e005c009804303ca003c16a82d7074200c400c811d22d100c60018059091e05ec0c180ef0102071c049804900c10066009855105a5003e00984c506d2010c2a88013001e00cc1d0846b0886071c018801306d2010c2a8800f006611ac221851f0072002c00d856503ca005c1d18393015202dc2dc8cd5001a0334008828504e6012411380ff00f601b400c40398aee0a6a019cd83028e02dc02b85790725003e009849b0742004c16e801700860da4001848f0326071c020800f00721bd41c98b9b00650106009848f038e010c1d08369208600c6017803100670fec017800303221e1400d81450282028c81d4019995a04fa008c02d09760062007c2dd001e0614020848f038e1314001800b002207940198191008a014c27580610152012400c40618036355469584d30329006600c802880a7061400d833920c204fc03b8cad024605dc0298eb8808300cc0304017802601041d083a703ca019401c810f01b2005c0358033046e06e40248d0680d7036408782371cd9019603280128083004c02080658dea0e841d380170086002c06c800300c204fc0a28141006e13046108df280c3051404981408083004c2a8804306d2374404f804100c2110c6c1892c80c337441d38060802f126c009c3a5002e0fec02180ab03d600ac09f8145027a00bc2b383e10026019200bc3a500860da409f800b0056000c0c9801680270e8c0094069875a0e841d5819e80cf043c11a839103cd0196293846680ab07ac09d802a80a70bfc03c4051860201e2025c30300f101260258078805f0fcc017403d8ada00ba01ac1a3004500ce1fd8360804302ec3fb401d8b02076a00cc52b03b1005e22e81ea8017005c1d0800a802f058400581430036005c09c813f034206a400584cf000a035200bc017034206a4005843d098e035403b8005027e065c04b831709a212bc0154017801606a404d80368017005c0c581890012006c1b586ef0152002c2b8848f00ee208c0e3830d1df21a7479f8fc70055005e0f5807702c200ac0cd801a801700dc001c00b0005004e16280788017002c14080190026088424f4013803a15ac00980e5002e090a009c01900f2007400b82810a96002c06185ad0ad618b42d1824301a227640108033006a245c01e851100a60eec00980c7065900d62b580c30016152c00b8281003216b42d1905d003a18b412180d100f2008401989d907fe) (q (ReplayFast.packedGroup 3 0x4c00381150016012400a80510096007c000804d05be266c90984c71d1a05a41988005014d0006009839900022e3c70c80f91dbd002e00d8007004100060048087005a0002004c007003e006c009802b004e008400180090ffe145400b8155014e31542fb85bf001d002601080bb001200640118025001600a43dc40218176007402380211b55005e1a78515049600ba005c017001500be00b805c805b005c14a4001843a0002012c0170f95008600b9218800b00144ff40158002127400083b3002e000400a83ab021d005600083ab000239b400380211b9a00543e2802500623b72012c001000e126400b80150f6a) (ReplayFast.packedGroup 1 0x88003004e00ac00080050732108c66f4005800a004c026400580120034000801b0ac2006c6628007003e004c4cd8d1d058200740d540018036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29916 : (runProg 6 (evenMask 217) (s29916,get4 s29916 0) p29916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h15 h23 h28 h30 h64 h68 h75 h78 h84 h90 h93 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29916 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4812,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5309 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,Z6284,Z2404,Z2404⟩,⟨Z3505,(R Z7209 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1641,(R Z5460 u117 117),Z1641,Z1641⟩,⟨(R u116 Z2646 116),Z6574,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3760,(R Z7502 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5030 u14 14) u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1825,Z5701,Z1825,Z1825⟩,⟨(R u57 Z2945 57),(R Z6779 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R Z1072 u117 117),(R Z5142 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2157 u44 44),(R (R Z5992 u28 28) u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3202 126),(R (R Z6912 u75 75) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1390 u75 75),(R Z5342 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2463,(R Z6332 u104 104),Z2463,Z2463⟩,⟨Z3566,(R Z7258 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),(R (R Z5528 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2722,Z6670,Z2722,Z2722⟩,⟨Z3813,(R Z7589 u28 28),Z3813,Z3813⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5050 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1922 u117 117),(R Z5749 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6806 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨Z1110,(R Z5181 u84 84),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6044,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3257,(R (R Z7048 u75 75) u104 104),Z3257,Z3257⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4907 u14 14) u78 78) u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1541 126),(R Z5371 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),Z6416,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z7347,Z3615,Z3615⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4983 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1718,(R Z5576 u93 93),Z1718,Z1718⟩,⟨(R u62 Z2792 62),(R Z6736 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3868,(R Z7691 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z887,(R Z5072 u84 84),Z887,Z887⟩,⟨Z1969,Z5830,Z1969,Z1969⟩,⟨(R u121 Z3045 121),(R Z6848 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4264 u90 90)⟩,⟨⟨(R u71 Z1163 71),Z5212,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,(R Z6132 u28 28),Z2295,Z2295⟩,⟨Z3319,(R Z7102 u104 104),Z3319,Z3319⟩,(R (R Z4739 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),(R (R Z4925 u14 14) u78 78),(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5406 u90 90),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u116 Z2589 116),Z6506,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3677,Z7437,Z3677,Z3677⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5002 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1760,Z5656,Z1760,Z1760⟩,⟨(R u120 Z2860 120),(R (R Z6755 u68 68) u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R (R Z3976 u14 14) u78 78),(R Z7748 u28 28),(R (R Z3976 u14 14) u78 78),(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5104 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5957 u68 68),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3124,Z6888,Z3124,Z3124⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u120 Z1223 120),Z5272,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2348,(R (R Z6216 u75 75) u104 104),Z2348,Z2348⟩,⟨Z3372,(R Z7164 u104 104),Z3372,Z3372⟩,(R Z4762 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1360,(R Z5322 u90 90),Z1360,Z1360⟩,⟨Z2429,Z6298,Z2429,Z2429⟩,⟨Z3521,(R Z7221 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1646,Z5492,Z1646,Z1646⟩,⟨Z2655,(R Z6584 u104 104),Z2655,Z2655⟩,⟨Z3775,Z7516,Z3775,Z3775⟩⟩,⟨⟨Z804,(R (R Z5035 u14 14) u78 78),Z804,Z804⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5711,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2949 121),(R Z6784 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨Z1076,(R Z5150 u84 84),Z1076,Z1076⟩,⟨(R Z2162 u44 44),(R Z6002 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3206 126),(R Z6961 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4867,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1426,(R (R Z5348 u90 90) u117 117),Z1426,Z1426⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6362 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3572,(R (R Z7267 u75 75) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z440,(R (R (R Z4967 u14 14) u78 78) u93 93),Z440,Z440⟩,⟨(R u65 Z1692 65),(R Z5536 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2732,(R Z6713 u68 68),Z2732,Z2732⟩,⟨Z3830,(R Z7594 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5057 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z5772,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6818 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4150 u84 84)⟩,⟨⟨Z1116,(R Z5193 u90 90),Z1116,Z1116⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6068,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3261,Z7071,Z3261,Z3261⟩,Z4670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1557,(R Z5376 u90 90),Z1557,Z1557⟩,⟨(R u121 Z2547 121),(R Z6430 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7377,Z3620,Z3620⟩⟩,⟨⟨Z546,(R (R (R Z4987 u14 14) u78 78) u117 117),Z546,Z546⟩,⟨Z1729,(R Z5586 u93 93),Z1729,Z1729⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6740 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3876,(R Z7707 u104 104),Z3876,Z3876⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R Z5839 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6853 u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u71 Z1171 71),(R Z5229 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2302,(R Z6174 u75 75),Z2302,Z2302⟩,⟨Z3325,(R Z7130 u28 28),Z3325,Z3325⟩,(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨Z289,(R (R Z4930 u14 14) u78 78),Z289,Z289⟩,⟨Z1614,(R (R Z5413 u90 90) u117 117),Z1614,Z1614⟩,⟨(R u116 Z2602 116),(R Z6516 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,(R Z7446 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5007 u14 14) u78 78),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1764,Z5662,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R (R Z6759 u68 68) u75 75) u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z4022,(R (R Z7754 u28 28) u104 104),Z4022,Z4022⟩⟩,⟨⟨Z973,(R (R (R Z5111 u84 84) u93 93) u117 117),Z973,Z973⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5962 u68 68) u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6893,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4432⟩,⟨⟨Z1235,Z5285,Z1235,Z1235⟩,⟨(R u62 Z2360 62),Z6236,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R (R Z7183 u75 75) u104 104),Z3380,Z3380⟩,(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1365 u28 28),(R (R Z5329 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2435,(R Z6311 u28 28),Z2435,Z2435⟩,⟨Z3531,(R (R Z7233 u75 75) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4953 u14 14) u78 78),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1653,Z5502,Z1653,Z1653⟩,⟨(R u116 Z2694 116),(R Z6610 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3782,(R (R Z7526 u28 28) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z5040 u14 14) u78 78),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5730,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2954 121),(R (R Z6788 u68 68) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨Z1083,(R Z5156 u84 84),Z1083,Z1083⟩,⟨(R u108 Z2177 108),(R (R Z6010 u68 68) u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3210 126),(R Z6994 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩,Z4572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4888,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1443 u90 90),(R Z5357 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 Z2487 108),Z6378,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,Z7295,Z3579,Z3579⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4972 u14 14) u78 78) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1700 65),(R Z5541 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2743,(R Z6720 u68 68),Z2743,Z2743⟩,⟨Z3858,(R Z7618 u104 104),Z3858,Z3858⟩⟩,⟨⟨Z859,(R Z5062 u84 84),Z859,Z859⟩,⟨Z1937,Z5788,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6832 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4182 u84 84)⟩,⟨⟨Z1123,(R Z5200 u90 90),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6082 u104 104),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3294 126),Z7082,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R (R Z4916 u14 14) u78 78) u84 84),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u15 Z1569 15),(R Z5390 u90 90),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2567,(R Z6456 u28 28),Z2567,Z2567⟩,⟨Z3645,Z7403,Z3645,Z3645⟩⟩,⟨⟨Z557,(R (R Z4992 u14 14) u78 78),Z557,Z557⟩,⟨Z1744,Z5632,Z1744,Z1744⟩,⟨Z2825,(R Z6745 u68 68),Z2825,Z2825⟩,⟨Z3880,(R Z7733 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z5848 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6869 u68 68) u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4342⟩,⟨⟨Z1182,Z5247,Z1182,Z1182⟩,⟨Z2318,(R Z6188 u75 75),Z2318,Z2318⟩,⟨Z3337,Z7145,Z3337,Z3337⟩,(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨Z296,(R (R Z4935 u14 14) u78 78),Z296,Z296⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5424 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2633,(R Z6542 u28 28),Z2633,Z2633⟩,⟨Z3712,(R Z7463 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5013 u14 14) u78 78),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5681,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6766 u68 68),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨Z4042,(R Z7771 u104 104),Z4042,Z4042⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5121 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5972 u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3191 62),Z6898,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4464⟩,⟨⟨(R u57 Z1248 57),(R Z5294 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z6252,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z7196 u75 75),Z3427,Z3427⟩,(R Z4787 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4845 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1376,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1376,Z1376⟩,⟨(R u107 Z2444 107),Z6318,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3550,(R (R Z7249 u28 28) u75 75),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4958 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1657,(R Z5515 u93 93),Z1657,Z1657⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6644,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3801,Z7570,Z3801,Z3801⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5045 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,Z5742,Z1902,Z1902⟩,⟨(R u121 Z2959 121),(R Z6794 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨Z1103,(R Z5171 u84 84),Z1103,Z1103⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6030,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3233 u64 64),(R Z7042 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4900 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1469 u30 30),(R Z5365 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z6406,Z2507,Z2507⟩,⟨Z3595,Z7314,Z3595,Z3595⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4977 u14 14) u78 78) u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1712,(R Z5561 u93 93),Z1712,Z1712⟩,⟨(R u62 Z2780 62),(R (R Z6731 u68 68) u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3862,(R Z7662 u104 104),Z3862,Z3862⟩⟩,⟨⟨Z877,(R Z5067 u84 84),Z877,Z877⟩,⟨Z1956,Z5822,Z1956,Z1956⟩,⟨(R u57 Z3022 57),(R (R Z6841 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4234⟩,⟨⟨Z1127,(R (R Z5204 u90 90) u117 117),Z1127,Z1127⟩,⟨(R u108 Z2283 108),Z6108,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7090 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1588,(R Z5396 u90 90),Z1588,Z1588⟩,⟨(R Z2582 u52 52),(R Z6474 u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3656,Z7416,Z3656,Z3656⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4997 u14 14) u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1756,(R Z5649 u117 117),Z1756,Z1756⟩,⟨(R u120 Z2856 120),(R (R Z6750 u68 68) u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3884,(R Z7741 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5096 u84 84),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u71 Z2023 71),(R Z5871 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6884 u75 75),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4378 u93 93)⟩,⟨⟨(R (R (R Z1207 u8 8) u23 23) u56 56),Z5262,(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,⟨Z2344,(R Z6200 u75 75),Z2344,Z2344⟩,⟨Z3352,(R Z7153 u104 104),Z3352,Z3352⟩,(R Z4753 u84 84)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1637,(R Z5439 u117 117),Z1637,Z1637⟩,⟨(R u116 Z2642 116),(R (R Z6550 u28 28) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3735,Z7489,Z3735,Z3735⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1814,Z5688,Z1814,Z1814⟩,⟨(R u57 Z2941 57),(R Z6772 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4054 u14 14) u78 78),(R Z7809 u104 104),(R (R Z4054 u14 14) u78 78),(R (R Z4054 u14 14) u78 78)⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5132 u84 84),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u121 Z2128 121),(R Z5980 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),(R Z6906 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4490⟩,⟨⟨Z1296,Z5301,Z1296,Z1296⟩,⟨(R u126 Z2388 126),Z6266,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,(R Z7204 u75 75),Z3489,Z3489⟩,(R (R Z4795 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4813 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1341,Z5312,Z1341,Z1341⟩,⟨(R u15 Z2405 15),Z6292,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3512,(R (R Z7210 u75 75) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1642,Z5462,Z1642,Z1642⟩,⟨(R u116 Z2647 116),Z6576,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3762,Z7503,Z3762,Z3762⟩⟩,⟨⟨Z777,(R (R Z5031 u14 14) u78 78),Z777,Z777⟩,⟨Z1831,(R Z5703 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z6780 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4068 u14 14) u78 78) u93 93)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5144 u84 84) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2159 u44 44),(R Z5994 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3203 126),Z6926,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4855 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1391 u75 75),(R Z5344 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2469,Z6350,Z2469,Z2469⟩,⟨Z3568,(R Z7259 u75 75),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4964 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1668 1),(R Z5530 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2723,(R Z6678 u104 104),Z2723,Z2723⟩,⟨Z3818,(R Z7590 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),Z5752,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2964 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨Z1113,(R Z5182 u84 84),Z1113,Z1113⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6046,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3258,(R Z7050 u75 75),Z3258,Z3258⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5372 u90 90),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u121 Z2535 121),Z6418,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7356 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z496,(R (R Z4984 u14 14) u78 78),Z496,Z496⟩,⟨Z1723,(R (R Z5577 u93 93) u117 117),Z1723,Z1723⟩,⟨(R Z2795 u56 56),(R Z6737 u68 68),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3873,(R (R Z7692 u28 28) u104 104),Z3873,Z3873⟩⟩,⟨⟨Z897,(R (R Z5073 u84 84) u90 90),Z897,Z897⟩,⟨(R Z1971 u104 104),Z5831,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6849 u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u71 Z1165 71),Z5216,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2297,Z6134,Z2297,Z2297⟩,⟨Z3321,(R Z7118 u28 28),Z3321,Z3321⟩,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z4926 u14 14) u78 78),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R Z1604 u79 79),(R Z5407 u90 90),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u116 Z2590 116),Z6508,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,Z7438,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z5004 u14 14) u78 78),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1761,Z5658,Z1761,Z1761⟩,⟨Z2868,(R (R Z6756 u68 68) u75 75),Z2868,Z2868⟩,⟨(R Z3978 u84 84),(R (R Z7749 u28 28) u104 104),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5107 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R Z5958 u68 68),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6889,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u120 Z1224 120),(R Z5273 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2351 62),(R Z6224 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z7176 u75 75),Z3373,Z3373⟩,(R (R Z4764 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1361,(R (R Z5323 u90 90) u117 117),Z1361,Z1361⟩,⟨Z2430,Z6300,Z2430,Z2430⟩,⟨Z3524,(R (R Z7222 u75 75) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1649,Z5494,Z1649,Z1649⟩,⟨Z2659,Z6592,Z2659,Z2659⟩,⟨Z3776,(R Z7522 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R (R Z5036 u14 14) u78 78),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5713 u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2951 121),(R Z6785 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4078 u14 14) u78 78)⟩,⟨⟨Z1077,(R Z5151 u84 84),Z1077,Z1077⟩,⟨(R u108 Z2164 108),(R Z6004 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3207 126),(R Z6972 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1427,(R Z5350 u90 90),Z1427,Z1427⟩,⟨(R (R Z2480 u44 44) u64 64),Z6366,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3574,(R (R Z7273 u75 75) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z450,(R (R (R Z4968 u14 14) u78 78) u93 93),Z450,Z450⟩,⟨(R u65 Z1694 65),(R Z5537 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z6716 u68 68),Z2735,Z2735⟩,⟨Z3833,Z7598,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z853 65),(R Z5058 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z5775 u117 117),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6824 u68 68) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4152 u84 84)⟩,⟨⟨Z1118,(R (R Z5194 u90 90) u93 93),Z1118,Z1118⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6070,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3291 126),(R Z7072 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4694 u117 117)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4913 u14 14) u78 78) u84 84),Z161,Z161⟩,⟨Z1560,(R Z5377 u90 90),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z6432 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7378 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z547,(R (R Z4989 u14 14) u78 78),Z547,Z547⟩,⟨Z1734,Z5596,Z1734,Z1734⟩,⟨(R u126 Z2815 126),(R Z6741 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3877,(R Z7713 u104 104),Z3877,Z3877⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5077 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1975,Z5842,Z1975,Z1975⟩,⟨(R u121 Z3057 121),(R Z6857 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4296 u90 90)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2308,(R Z6176 u75 75),Z2308,Z2308⟩,⟨Z3326,(R Z7131 u28 28),Z3326,Z3326⟩,(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨Z292,(R (R Z4931 u14 14) u78 78),Z292,Z292⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5414 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R Z6534 u28 28),Z2611,Z2611⟩,⟨Z3703,(R Z7447 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1765,Z5666,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6761 u68 68) u75 75),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z4026,(R Z7756 u28 28),Z4026,Z4026⟩⟩,⟨⟨Z976,(R (R Z5113 u84 84) u93 93),Z976,Z976⟩,⟨(R u121 Z2115 121),(R (R Z5964 u68 68) u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6894,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4442⟩,⟨⟨(R u57 Z1239 57),Z5286,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2362 62),Z6238,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3413,(R Z7191 u75 75),Z3413,Z3413⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4838,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1368,(R (R Z5332 u90 90) u93 93),Z1368,Z1368⟩,⟨(R u107 Z2438 107),(R Z6312 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,(R Z7241 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z387,(R (R Z4954 u14 14) u78 78),Z387,Z387⟩,⟨Z1654,(R Z5504 u117 117),Z1654,Z1654⟩,⟨(R u116 Z2695 116),Z6626,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3783,(R Z7530 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z5041 u14 14) u78 78),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5736,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2955 121),(R Z6790 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z5165 u84 84),Z1088,Z1088⟩,⟨Z2187,(R (R Z6012 u68 68) u104 104),Z2187,Z2187⟩,⟨Z3211,(R Z6995 u28 28),Z3211,Z3211⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4890 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5361 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2493 108),(R Z6382 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3589,(R Z7297 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z470,(R (R (R Z4973 u14 14) u78 78) u93 93),Z470,Z470⟩,⟨(R u65 Z1701 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2744,(R Z6723 u68 68),Z2744,Z2744⟩,⟨Z3859,(R Z7633 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z864,(R Z5063 u84 84),Z864,Z864⟩,⟨Z1945,Z5817,Z1945,Z1945⟩,⟨Z3018,(R (R Z6834 u68 68) u104 104),Z3018,Z3018⟩,(R Z4184 u84 84)⟩,⟨⟨Z1124,(R Z5201 u90 90),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6090,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7084,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z4732⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨(R u15 Z1572 15),(R Z5391 u90 90),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2570,Z6460,Z2570,Z2570⟩,⟨Z3647,Z7404,Z3647,Z3647⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4994 u14 14) u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1746,Z5636,Z1746,Z1746⟩,⟨Z2836,(R Z6747 u68 68),Z2836,Z2836⟩,⟨Z3881,(R Z7734 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z917,(R (R Z5083 u84 84) u90 90),Z917,Z917⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z6871 u68 68),Z3071,Z3071⟩,Z4350⟩,⟨⟨Z1193,Z5256,Z1193,Z1193⟩,⟨Z2320,(R Z6190 u75 75),Z2320,Z2320⟩,⟨Z3339,Z7146,Z3339,Z3339⟩,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R Z4936 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1633,(R Z5425 u93 93),Z1633,Z1633⟩,⟨(R Z2634 u52 52),(R Z6544 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,(R Z7469 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5014 u14 14) u78 78),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R Z5683 u117 117),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u57 Z2938 57),(R (R Z6769 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4044,(R Z7777 u104 104),Z4044,Z4044⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5123 u84 84) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5974 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6900,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4466⟩,⟨⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),(R Z6254 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R (R Z7197 u75 75) u104 104),Z3437,Z3437⟩,(R Z4789 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1378,(R (R Z5338 u90 90) u93 93),Z1378,Z1378⟩,⟨(R Z2451 u79 79),Z6322,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3551,(R (R Z7250 u28 28) u75 75),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4959 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1658,(R (R Z5517 u93 93) u117 117),Z1658,Z1658⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6650,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3803,(R Z7578 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5046 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1919,(R Z5743 u117 117),Z1919,Z1919⟩,⟨(R u121 Z2960 121),(R Z6795 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4104 u14 14) u78 78)⟩,⟨⟨Z1104,(R Z5172 u84 84),Z1104,Z1104⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6032,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3234 u64 64),(R (R Z7043 u28 28) u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1470 u30 30),(R Z5366 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),(R Z6410 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z7322 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4978 u14 14) u78 78) u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1713,(R (R Z5562 u93 93) u117 117),Z1713,Z1713⟩,⟨(R u62 Z2781 62),(R Z6733 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3863,(R Z7688 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z879,(R Z5068 u84 84),Z879,Z879⟩,⟨Z1957,(R Z5824 u117 117),Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z1128,(R Z5206 u90 90),Z1128,Z1128⟩,⟨(R u108 Z2284 108),Z6114,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3306 126),Z7096,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4922 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1597,(R Z5397 u90 90),Z1597,Z1597⟩,⟨(R Z2584 u52 52),(R Z6496 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3663,(R Z7418 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u108 Z591 108),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1757,Z5652,Z1757,Z1757⟩,⟨(R u120 Z2857 120),(R (R Z6751 u68 68) u75 75),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3885,(R Z7742 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R Z5097 u84 84),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z2041,Z5890,Z2041,Z2041⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6885,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u120 Z1212 120),(R Z5264 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2345,(R Z6202 u75 75),Z2345,Z2345⟩,⟨Z3353,Z7155,Z3353,Z3353⟩,(R (R Z4754 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1638,Z5441,Z1638,Z1638⟩,⟨(R u116 Z2643 116),(R (R Z6552 u28 28) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3749,(R Z7491 u28 28),Z3749,Z3749⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R (R Z5019 u14 14) u78 78),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1818,Z5691,Z1818,Z1818⟩,⟨(R u57 Z2942 57),(R Z6773 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z4056 u14 14) u78 78),(R Z7834 u104 104),(R (R Z4056 u14 14) u78 78),(R (R Z4056 u14 14) u78 78)⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5136 u84 84),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2136,(R Z5986 u68 68),Z2136,Z2136⟩,⟨(R u126 Z3199 126),(R Z6909 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4506⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5302,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2391 126),Z6268,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,(R (R Z7205 u28 28) u75 75),Z3491,Z3491⟩,(R Z4798 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4822 u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1353,(R (R Z5313 u90 90) u93 93),Z1353,Z1353⟩,⟨(R u15 Z2411 15),Z6293,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3517,(R (R Z7217 u28 28) u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1643,Z5463,Z1643,Z1643⟩,⟨(R u116 Z2649 116),Z6580,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3763,(R Z7512 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z801,(R (R (R Z5032 u14 14) u78 78) u117 117),Z801,Z801⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5704 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2947 57),(R Z6782 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4072 u14 14) u78 78)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5146 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2160 u44 44),(R Z5998 u68 68),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3204 126),(R Z6936 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4857,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1392 u75 75),(R Z5346 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6354,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3569,(R Z7265 u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4965 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z5532 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2726,(R Z6686 u104 104),Z2726,Z2726⟩,⟨Z3823,(R Z7591 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z5767,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6811 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z1114,(R (R Z5188 u84 84) u117 117),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6050,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3259,Z7056,Z3259,Z3259⟩,Z4666⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4909 u14 14) u78 78) u84 84),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1553,(R Z5374 u90 90),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6424,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z7364,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4985 u14 14) u78 78),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1724,(R (R Z5582 u93 93) u117 117),Z1724,Z1724⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6738 u28 28) u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3874,Z7698,Z3874,Z3874⟩⟩,⟨⟨Z909,(R (R (R Z5074 u84 84) u90 90) u93 93),Z909,Z909⟩,⟨(R Z1972 u104 104),(R Z5833 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3048 121),(R Z6850 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4286 u90 90)⟩,⟨⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2299,Z6138,Z2299,Z2299⟩,⟨Z3322,(R Z7128 u28 28),Z3322,Z3322⟩,(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨Z285,(R (R Z4927 u14 14) u78 78),Z285,Z285⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5408 u90 90) u117 117),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2596,Z6510,Z2596,Z2596⟩,⟨Z3690,(R Z7444 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z5005 u14 14) u78 78),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1762,(R Z5659 u117 117),Z1762,Z1762⟩,⟨(R Z2877 u117 117),(R (R Z6757 u68 68) u75 75),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z4006,(R Z7751 u28 28),Z4006,Z4006⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5108 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5959 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6890,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4422⟩,⟨⟨(R u120 Z1228 120),Z5275,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2354 62),(R Z6230 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R (R Z7178 u28 28) u75 75),Z3375,Z3375⟩,(R Z4766 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1363 u28 28),(R Z5325 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2432 107),Z6304,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3528,(R Z7227 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1650,(R Z5495 u117 117),Z1650,Z1650⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3778,(R Z7524 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5037 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z6786 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨Z1079,(R Z5152 u84 84),Z1079,Z1079⟩,⟨(R u108 Z2173 108),(R Z6006 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3208 126),(R Z6992 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5351 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2481 108),Z6370,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3575,(R Z7275 u75 75),Z3575,Z3575⟩⟩,⟨⟨Z456,(R (R (R Z4969 u14 14) u78 78) u93 93),Z456,Z456⟩,⟨(R u65 Z1695 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2740,(R Z6717 u68 68),Z2740,Z2740⟩,⟨Z3835,Z7606,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5059 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1935,Z5777,Z1935,Z1935⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6829 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4162 u84 84)⟩,⟨⟨Z1119,(R Z5195 u90 90),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6074,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7075,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,Z4702⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),(R (R (R Z4914 u14 14) u78 78) u84 84),(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u15 Z1563 15),(R Z5380 u90 90),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R Z2556 u117 117),Z6438,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R Z7383 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z548,(R (R Z4990 u14 14) u78 78),Z548,Z548⟩,⟨Z1738,Z5606,Z1738,Z1738⟩,⟨(R u126 Z2816 126),(R Z6742 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3878,Z7715,Z3878,Z3878⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1976 u104 104),(R Z5843 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6858 u68 68) u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u71 Z1174 71),(R Z5233 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z6178 u75 75),Z2310,Z2310⟩,⟨Z3327,(R (R Z7132 u28 28) u104 104),Z3327,Z3327⟩,(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4932 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5420 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6536 u28 28),Z2613,Z2613⟩,⟨Z3708,(R (R Z7448 u28 28) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z5010 u14 14) u78 78),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1768,Z5670,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z6763 u68 68) u75 75),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z4030,(R (R Z7762 u28 28) u104 104),Z4030,Z4030⟩⟩,⟨⟨Z982,(R (R Z5114 u84 84) u93 93),Z982,Z982⟩,⟨(R u121 Z2117 121),(R Z5968 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6895,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4452⟩,⟨⟨(R u57 Z1242 57),(R Z5288 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2365 62),Z6244,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3415,(R (R Z7192 u28 28) u75 75),Z3415,Z3415⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1369,(R (R Z5334 u90 90) u93 93),Z1369,Z1369⟩,⟨(R u107 Z2439 107),Z6314,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3546,(R (R Z7243 u75 75) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4955 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1655,(R Z5505 u117 117),Z1655,Z1655⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6630,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3784,(R Z7547 u104 104),Z3784,Z3784⟩⟩,⟨⟨Z811,(R (R Z5042 u14 14) u78 78),Z811,Z811⟩,⟨Z1898,(R Z5739 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2957 121),(R Z6792 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R Z5168 u84 84) u117 117),Z1095,Z1095⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6020 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3231,(R (R Z6996 u28 28) u104 104),Z3231,Z3231⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4894 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1445 u84 84),(R Z5362 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2499 108),Z6390,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3591,Z7301,Z3591,Z3591⟩⟩,⟨⟨Z481,(R (R (R Z4974 u14 14) u78 78) u93 93),Z481,Z481⟩,⟨(R u65 Z1704 65),(R Z5550 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2772,(R Z6725 u68 68),Z2772,Z2772⟩,⟨Z3860,(R Z7646 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z873,(R Z5065 u84 84),Z873,Z873⟩,⟨Z1949,Z5818,Z1949,Z1949⟩,⟨(R u57 Z3019 57),(R (R Z6839 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4212⟩,⟨⟨Z1125,(R Z5202 u90 90),Z1125,Z1125⟩,⟨(R u108 Z2279 108),Z6098,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3303 126),(R Z7085 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1584,(R Z5392 u90 90),Z1584,Z1584⟩,⟨Z2579,Z6462,Z2579,Z2579⟩,⟨Z3649,(R Z7406 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4995 u14 14) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1752,Z5642,Z1752,Z1752⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R Z6748 u68 68) u75 75),(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,⟨Z3882,(R Z7735 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z926,(R (R Z5086 u84 84) u90 90),Z926,Z926⟩,⟨(R u71 Z2021 71),(R Z5858 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6877 u68 68) u104 104),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4364⟩,⟨⟨(R (R Z1203 u8 8) u23 23),Z5258,(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2336,(R (R Z6194 u28 28) u75 75),Z2336,Z2336⟩,⟨Z3341,(R Z7147 u104 104),Z3341,Z3341⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R (R Z4937 u14 14) u78 78) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1634,(R Z5429 u93 93),Z1634,Z1634⟩,⟨(R Z2635 u52 52),(R Z6546 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,Z7471,Z3715,Z3715⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R Z5015 u14 14) u78 78),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5685,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u57 Z2939 57),(R Z6770 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4046,(R Z7803 u104 104),Z4046,Z4046⟩⟩,⟨⟨Z1023,(R Z5127 u84 84),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5976 u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6903 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4470⟩,⟨⟨(R u121 Z1277 121),Z5298,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2382 126),(R Z6256 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,(R Z7199 u75 75),Z3439,Z3439⟩,(R Z4793 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1388 u75 75),(R (R Z5339 u90 90) u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2454,Z6328,Z2454,Z2454⟩,⟨Z3563,(R (R (R Z7252 u28 28) u75 75) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4960 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,(R Z5519 u93 93),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6654 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3805,Z7581,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u117 117),Z5746,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4108 u14 14) u78 78) u117 117)⟩,⟨⟨Z1105,(R (R Z5174 u84 84) u117 117),Z1105,Z1105⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6034 u75 75),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3235 u64 64),(R Z7046 u75 75),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1471 u30 30),(R Z5367 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),(R Z6412 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7326,Z3613,Z3613⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4980 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1714,(R Z5564 u93 93),Z1714,Z1714⟩,⟨(R u62 Z2789 62),(R Z6734 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3864,(R Z7689 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z882,(R (R Z5069 u84 84) u117 117),Z882,Z882⟩,⟨Z1959,Z5827,Z1959,Z1959⟩,⟨(R u57 Z3031 57),(R (R Z6845 u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4248⟩,⟨⟨(R u71 Z1158 71),(R Z5207 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2286 108),(R Z6130 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3317,(R Z7097 u28 28),Z3317,Z3317⟩,(R (R (R Z4737 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4923 u14 14) u78 78) u93 93),Z247,Z247⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5399 u90 90) u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2585,Z6498,Z2585,Z2585⟩,⟨Z3668,(R Z7424 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R (R Z5000 u14 14) u78 78),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨Z1758,Z5653,Z1758,Z1758⟩,⟨(R u120 Z2858 120),(R (R Z6753 u68 68) u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3886,(R (R Z7743 u28 28) u104 104),Z3886,Z3886⟩⟩,⟨⟨Z961,(R Z5100 u84 84),Z961,Z961⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5918,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u108 Z3116 108),Z6886,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u120 Z1217 120),Z5266,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2346,(R Z6206 u75 75),Z2346,Z2346⟩,⟨Z3357,(R Z7158 u104 104),Z3357,Z3357⟩,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1639,Z5452,Z1639,Z1639⟩,⟨(R u116 Z2644 116),(R Z6558 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3756,Z7494,Z3756,Z3756⟩⟩,⟨⟨Z758,(R (R Z5020 u14 14) u78 78),Z758,Z758⟩,⟨Z1819,Z5696,Z1819,Z1819⟩,⟨(R u57 Z2943 57),(R Z6776 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5138 u84 84),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2141,(R Z5988 u68 68),Z2141,Z2141⟩,⟨(R u126 Z3200 126),(R Z6910 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4508⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5306,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2396 u78 78),Z6272,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3498,(R Z7207 u75 75),Z3498,Z3498⟩,(R Z4799 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4825 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1358,(R Z5321 u90 90),Z1358,Z1358⟩,⟨(R u107 Z2428 107),Z6294,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z7220 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1644,Z5468,Z1644,Z1644⟩,⟨Z2651,(R Z6582 u104 104),Z2651,Z2651⟩,⟨Z3764,Z7515,Z3764,Z3764⟩⟩,⟨⟨Z803,(R (R Z5034 u14 14) u78 78),Z803,Z803⟩,⟨(R u116 Z1847 116),Z5707,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2948 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5147 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2161,(R Z6000 u68 68),Z2161,Z2161⟩,⟨(R u126 Z3205 126),Z6939,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1393 u75 75),(R Z5347 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6358,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3570,(R Z7266 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4966 u14 14) u78 78) u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u65 Z1689 65),(R Z5534 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2729,Z6706,Z2729,Z2729⟩,⟨Z3824,(R (R Z7592 u28 28) u104 104),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5056 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z5768,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6813 u68 68) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4146 u84 84)⟩,⟨⟨Z1115,(R (R Z5189 u84 84) u117 117),Z1115,Z1115⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6062 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3260,Z7062,Z3260,Z3260⟩,Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1554,(R Z5375 u90 90),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6426,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7371,Z3619,Z3619⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4986 u14 14) u78 78),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1726,(R (R Z5583 u93 93) u117 117),Z1726,Z1726⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6739 u68 68),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3875,Z7705,Z3875,Z3875⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),(R Z5834 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z3055 121),(R (R Z6851 u68 68) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4292 u90 90)⟩,⟨⟨(R u71 Z1169 71),(R Z5224 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2300,(R Z6172 u75 75),Z2300,Z2300⟩,⟨Z3323,(R Z7129 u28 28),Z3323,Z3323⟩,(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨Z286,(R (R Z4929 u14 14) u78 78),Z286,Z286⟩,⟨Z1606,(R Z5411 u90 90),Z1606,Z1606⟩,⟨(R u116 Z2598 116),(R Z6514 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3691,(R Z7445 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5006 u14 14) u78 78),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1763,Z5661,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6758 u68 68) u75 75),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z4010,(R Z7753 u28 28),Z4010,Z4010⟩⟩,⟨⟨Z971,(R (R Z5109 u84 84) u93 93),Z971,Z971⟩,⟨(R Z2105 u43 43),(R Z5960 u68 68),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6892,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4426⟩,⟨⟨(R Z1229 u84 84),Z5276,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2356 62),(R Z6232 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,(R Z7182 u75 75),Z3378,Z3378⟩,(R Z4767 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4834 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1364 u28 28),(R Z5326 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2433 107),(R Z6310 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3530,(R Z7232 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4952 u14 14) u78 78) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1652,Z5498,Z1652,Z1652⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6606,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3780,(R Z7525 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R (R (R Z5038 u14 14) u78 78) u117 117),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1879,(R Z5728 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R Z6787 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z1082,(R Z5155 u84 84),Z1082,Z1082⟩,⟨(R u108 Z2175 108),(R Z6008 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3209 126),(R Z6993 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4885 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5355 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2484,Z6374,Z2484,Z2484⟩,⟨Z3578,(R (R Z7278 u75 75) u104 104),Z3578,Z3578⟩⟩,⟨⟨Z460,(R (R (R Z4971 u14 14) u78 78) u93 93),Z460,Z460⟩,⟨(R u65 Z1698 65),(R Z5540 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2741,(R Z6719 u68 68),Z2741,Z2741⟩,⟨Z3854,Z7615,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z856 65),(R Z5060 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1936,Z5782,Z1936,Z1936⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6831 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4170 u84 84)⟩,⟨⟨Z1121,(R Z5197 u90 90),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6078,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3293 126),(R Z7077 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z4704⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R (R Z4915 u14 14) u78 78) u84 84),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1566,(R Z5381 u90 90),Z1566,Z1566⟩,⟨Z2560,Z6446,Z2560,Z2560⟩,⟨Z3644,(R Z7401 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z551,(R (R Z4991 u14 14) u78 78),Z551,Z551⟩,⟨Z1743,Z5612,Z1743,Z1743⟩,⟨(R u126 Z2818 126),(R (R Z6743 u68 68) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3879,(R Z7718 u104 104),Z3879,Z3879⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5081 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),Z5845,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R Z6860 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u71 Z1175 71),Z5241,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2316,(R Z6182 u75 75),Z2316,Z2316⟩,⟨Z3333,(R Z7134 u28 28),Z3333,Z3333⟩,(R (R (R Z4747 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5421 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2632,(R Z6538 u28 28),Z2632,Z2632⟩,⟨Z3710,Z7461,Z3710,Z3710⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5011 u14 14) u78 78),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z5680,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6764 u68 68),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨(R Z4034 u117 117),Z7769,(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5117 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R Z5970 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),(R Z6896 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4462⟩,⟨⟨(R u57 Z1244 57),Z5292,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2370 u14 14),Z6248,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3424,(R Z7195 u75 75),Z3424,Z3424⟩,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4842,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1372,(R (R Z5335 u90 90) u93 93),Z1372,Z1372⟩,⟨Z2441,Z6316,Z2441,Z2441⟩,⟨Z3547,(R (R Z7248 u28 28) u75 75),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4956 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1656,Z5508,Z1656,Z1656⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6634 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3789,(R Z7552 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R u121 Z2958 121),(R Z6793 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4096 u14 14) u78 78)⟩,⟨⟨(R Z1098 u30 30),(R Z5170 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6026 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R Z3232 u64 64),(R Z7017 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4622⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4899 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5363 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2504 u104 104),Z6398,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3593,Z7304,Z3593,Z3593⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1706,(R Z5560 u93 93),Z1706,Z1706⟩,⟨(R u62 Z2777 62),(R (R Z6726 u68 68) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3861,(R (R Z7647 u28 28) u104 104),Z3861,Z3861⟩⟩,⟨⟨Z875,(R Z5066 u84 84),Z875,Z875⟩,⟨Z1955,Z5821,Z1955,Z1955⟩,⟨(R u57 Z3020 57),(R (R Z6840 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4216⟩,⟨⟨Z1126,(R Z5203 u90 90),Z1126,Z1126⟩,⟨(R u108 Z2281 108),(R Z6102 u75 75),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7088,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1586,(R (R Z5393 u90 90) u117 117),Z1586,Z1586⟩,⟨(R Z2581 u52 52),Z6472,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3651,(R Z7413 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4996 u14 14) u78 78),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1755,(R Z5648 u117 117),Z1755,Z1755⟩,⟨(R (R (R Z2850 u23 23) u39 39) u56 56),(R (R Z6749 u68 68) u75 75),(R (R (R Z2850 u23 23) u39 39) u56 56),(R (R (R Z2850 u23 23) u39 39) u56 56)⟩,⟨Z3883,(R (R Z7736 u28 28) u104 104),Z3883,Z3883⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5087 u84 84) u90 90),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u71 Z2022 71),(R Z5859 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6882 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4372 u93 93)⟩,⟨⟨(R (R (R Z1205 u8 8) u23 23) u56 56),Z5260,(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨Z2342,(R Z6198 u75 75),Z2342,Z2342⟩,⟨Z3351,Z7152,Z3351,Z3351⟩,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1635,Z5437,Z1635,Z1635⟩,⟨(R Z2637 u52 52),(R Z6548 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3733,(R Z7474 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R (R Z5016 u14 14) u78 78),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u107 Z1808 107),Z5686,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2940 57),(R Z6771 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z4052 u14 14) u78 78) u84 84),Z7805,(R (R (R Z4052 u14 14) u78 78) u84 84),(R (R (R Z4052 u14 14) u78 78) u84 84)⟩⟩,⟨⟨Z1032,(R Z5128 u84 84),Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z5978 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),(R Z6905 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4472⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5299 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2386 126),Z6260,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,(R Z7203 u75 75),Z3488,Z3488⟩,(R Z4794 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4853,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1389,(R Z5341 u90 90),Z1389,Z1389⟩,⟨Z2458,(R Z6330 u104 104),Z2458,Z2458⟩,⟨Z3564,(R (R Z7254 u28 28) u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4961 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z5524 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6656 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3806,(R Z7588 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5049 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u117 117),(R Z5748 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z6801 u68 68) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨Z1108,(R Z5176 u84 84),Z1108,Z1108⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6042,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3256,(R Z7047 u75 75),Z3256,Z3256⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1472 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2515 57),Z6414,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,Z7337,Z3614,Z3614⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4981 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1715,(R (R Z5573 u93 93) u117 117),Z1715,Z1715⟩,⟨(R u62 Z2790 62),(R Z6735 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,(R Z7690 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z884,(R Z5071 u84 84),Z884,Z884⟩,⟨Z1968,(R Z5828 u117 117),Z1968,Z1968⟩,⟨(R u57 Z3033 57),(R (R Z6847 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4256 u90 90)⟩,⟨⟨(R u71 Z1161 71),Z5211,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2294 108),(R Z6131 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3318,Z7100,Z3318,Z3318⟩,(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),(R (R Z4924 u14 14) u78 78),(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5403 u90 90),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R Z2586 u52 52),Z6502,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3675,(R Z7434 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z599,(R (R Z5001 u14 14) u78 78),Z599,Z599⟩,⟨Z1759,Z5655,Z1759,Z1759⟩,⟨(R u120 Z2859 120),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R (R Z3974 u14 14) u78 78),(R Z7745 u28 28),(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5102 u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z5954 u68 68),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6887,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z1222,Z5267,Z1222,Z1222⟩,⟨Z2347,(R (R Z6214 u75 75) u104 104),Z2347,Z2347⟩,⟨Z3359,Z7160,Z3359,Z3359⟩,(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1640,Z5458,Z1640,Z1640⟩,⟨(R u116 Z2645 116),(R Z6566 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3759,Z7501,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5029 u14 14) u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨(R u57 Z2944 57),(R Z6778 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨Z1050,(R Z5140 u84 84),Z1050,Z1050⟩,⟨Z2143,(R (R Z5990 u28 28) u68 68),Z2143,Z2143⟩,⟨(R u126 Z3201 126),(R Z6911 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4510⟩,⟨⟨(R Z1312 u28 28),(R Z5308 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2401,(R Z6276 u104 104),Z2401,Z2401⟩,⟨Z3501,(R Z7208 u75 75),Z3501,Z3501⟩,Z4800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29916 ok29916)
