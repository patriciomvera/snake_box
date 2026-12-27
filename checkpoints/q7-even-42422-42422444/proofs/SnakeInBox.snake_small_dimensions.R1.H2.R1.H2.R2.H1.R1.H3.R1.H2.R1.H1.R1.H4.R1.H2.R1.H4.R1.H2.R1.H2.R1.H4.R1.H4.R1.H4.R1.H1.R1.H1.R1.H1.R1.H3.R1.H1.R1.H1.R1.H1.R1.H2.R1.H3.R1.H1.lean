import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40299 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 101165807435784) (lf 90117)) (node (lf 123708011454623) (lf 954857684640038936) (lf 7010510435711887654948) (lf 123708011454623)) (node (lf 5973352519) (lf 819749694074175532) (lf 5973352519) (lf 5973352519)) (node (lf 7449927751) (lf 8855446081551400173658) (lf 7449927751) (lf 7449927751))) (node (node (lf 1269899) (lf 126453166161944) (lf 999910174259494920) (lf 1269899)) (node (lf 3288670217) (lf 119855223881752) (lf 999917876880851032) (lf 3288670217)) (node (lf 7449731143) (lf 954875276826345524) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 137998105182220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 105557411659787) (lf 7010438369321756573716) (lf 10403094675)) (node (lf 1080969475564863632) (lf 9150503880653881835548) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804250415303) (lf 8412634131997808754742) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056411) (lf 1130496975964553252) (lf 2056411) (lf 2056411))) (node (node (lf 711654513434574986) (lf 1035944471588290644) (lf 7231862349700968775702) (lf 711654513434574986)) (node (lf 106115691372703) (lf 116553870164008) (lf 106115691372703) (lf 106115691372703)) (node (lf 8265136760400524181660) (lf 1117019159478976570) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211559) (lf 138001997496390) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3506539) (lf 999889283538255880) (lf 1138823)) (node (lf 11476967587) (lf 131948911951896) (lf 7305676356389798494246) (lf 11476967587)) (node (lf 12101460473105837752328) (lf 8043645201829859950636) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 9076870067985174806694) (lf 9150666047623862812768) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 1008892087766876188) (lf 5903633720499123699724) (lf 112711552868493)) (node (lf 26941055131661) (lf 85765799608348) (lf 999907975236288582) (lf 26941055131661)) (node (lf 6510223377) (lf 1026938369496236084) (lf 6510223377) (lf 6510223377)) (node (lf 16175169712) (lf 1130534358286712852) (lf 16175169712) (lf 16175169712))) (node (node (lf 117108525670547) (lf 7113965579) (lf 828750302298767380) (lf 117108525670547)) (node (lf 105015777091751) (lf 1008892086894460956) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 1035927978309894198) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 1130514568285077542) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 119856096428122) (lf 882787995705966614) (lf 86322065875085)) (node (lf 106115624206496) (lf 954875276826345512) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195735) (lf 1008911878103760960) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309873) (lf 720652908340805640) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 999892582073188360) (lf 1409392645)) (node (lf 125905692565637) (lf 8456192024) (lf 8781541983078813581350) (lf 125905692565637)) (node (lf 927853687049044106) (lf 8412724198492798189612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 827433) (lf 137999044263944) (lf 827433) (lf 827433))) (node (node (lf 647215) (lf 112155286634507) (lf 7969687071156861091852) (lf 647215)) (node (lf 1062946280693858444) (lf 8043555121041219354652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 123153758814260) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1130525562327777302) (lf 2056403) (lf 2056403))) (node (node (lf 118209782145171) (lf 1116992772475125814) (lf 8191102047635353419796) (lf 118209782145171)) (node (lf 136352328261814) (lf 963864884028997672) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622509781) (lf 1035940071326974010) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 1130507971886301232) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 126453166358630) (lf 6272631660065350516762) (lf 4228112411)) (node (lf 1613893) (lf 119855223881768) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 981896877409255500) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 101165002031112) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 9060122648) (lf 909831583300042760) (lf 581639)) (node (lf 88859811120685952352403462) (lf 1035944469373550616) (lf 972881985465417790) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 123151745237044) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 16844980232) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 94567328546860) (lf 7305676342096147333132) (lf 5435957261)) (node (lf 62126769446957) (lf 7084369465202851627036) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 963870381587251254) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 1103472079396962336) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454868) (lf 9329000506) (lf 891794095449096212) (lf 10330573015638421454868)) (node (lf 434205) (lf 123151745187880) (lf 434205) (lf 434205)) (node (lf 122610245066955) (lf 1026940568519524410) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 1130514569895690302) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 1035913683047514136) (lf 855785095008075808) (lf 1318945)) (node (lf 8412670172895966150788) (lf 131949851967528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 1026937271729553492) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 909809593067159560) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286727) (lf 3408225) (lf 87966299193352) (lf 286727)) (node (lf 123708011454609) (lf 1116987273641295896) (lf 747687703466000420) (lf 123708011454609)) (node (lf 5973270537) (lf 918828887084318764) (lf 5973270537) (lf 5973270537)) (node (lf 131407143526599) (lf 1026940570264436826) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740957921293) (lf 85771235426332) (lf 5534689831825006821388) (lf 24740957921293)) (node (lf 58827831894059) (lf 1117015860944044056) (lf 891817185193279550) (lf 58827831894059)) (node (lf 16040714443) (lf 1117004865827602484) (lf 16040714443) (lf 16040714443)) (node (lf 16108085454) (lf 1130488178797658132) (lf 16108085454) (lf 16108085454))) (node (node (lf 12013723795) (lf 116557292929076) (lf 5903651739295679725588) (lf 12013723795)) (node (lf 3959873587) (lf 8486457122796149047324) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 963870384271835190) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007261) (lf 1130507971080994852) (lf 2007261) (lf 2007261))) (node (node (lf 981871590588432522) (lf 981902375839809622) (lf 8191102048734865047574) (lf 981871590588432522)) (node (lf 105565935550622) (lf 126450682773544) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825498701915) (lf 8456585274) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 1130522267282505802) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3309935) (lf 101166210138120) (lf 1204363)) (node (lf 12013854883) (lf 981884780365135896) (lf 8191147093527231856678) (lf 12013854883)) (node (lf 58829979623499) (lf 864785694911365164) (lf 58829979623499) (lf 58829979623499)) (node (lf 6913040425) (lf 1035953267077333092) (lf 6913040425) (lf 6913040425))) (node (node (lf 112711552966797) (lf 94560953106439) (lf 7231799293808627335180) (lf 112711552966797)) (node (lf 97318390292645) (lf 963856087935942684) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1117010363385823284) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1130493676490096662) (lf 679987) (lf 679987))) (node (node (lf 116558702747794) (lf 136347495333899) (lf 7453205263087864905748) (lf 116558702747794)) (node (lf 135802102669463) (lf 8855473069064303984668) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 918839882200645690) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 1130534359494672422) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 1080987064931844192) (lf 909809593470238742) (lf 121506572181645)) (node (lf 5033730115) (lf 981901273039798312) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 1080969471202246720) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522869) (lf 792710503452475400) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 96762392346632) (lf 4630814725)) (node (lf 125355399856260) (lf 954875276826345496) (lf 7305703380186586021930) (lf 125355399856260)) (node (lf 1679437) (lf 1026915281496997932) (lf 1679437) (lf 1679437)) (node (lf 991273) (lf 137999849668616) (lf 991273) (lf 991273))) (node (node (lf 1302673) (lf 119856096297000) (lf 828750301761896460) (lf 1302673)) (node (lf 7449485359) (lf 85765799706652) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 1117018059967332404) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 1130494776270176282) (lf 1728691) (lf 1728691))) (node (node (lf 963870385950048390) (lf 116553870163979) (lf 882806691967041556) (lf 963870385950048390)) (node (lf 4228341803) (lf 1035922479140667432) (lf 4228341803) (lf 4228341803)) (node (lf 1117015867454570708) (lf 112158642372666) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244303) (lf 1130525564072607792) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 8456585227) (lf 882806692369694746) (lf 6375858207)) (node (lf 55531042086981) (lf 1035953265466703912) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 1035940072937799756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162443) (lf 909808493555515400) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13745036271621) (lf 3892510731) (lf 891820483057057800) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 116556688949272) (lf 909834889216999492) (lf 1035927981061849222)) (node (lf 1062970472097464460) (lf 131948912001076) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574827) (lf 1130484879725854732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 918828887084204043) (lf 882806691430170636) (lf 3288604689)) (node (lf 62125695639569) (lf 819740902544556060) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775720983) (lf 100062672142390) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 1130500274231050272) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029859676187) (lf 9329164346) (lf 8781559987581718446100) (lf 50029859676187)) (node (lf 35738356244527) (lf 131948911951912) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224362949183415074970) (lf 1117012562409111610) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162395) (lf 1130534361105285182) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777233) (lf 85770362912792) (lf 1071957877122252832) (lf 53328528777233)) (node (lf 98531217821735768159698950) (lf 864785690750517292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1035953273856082082) (lf 981902374967394390) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539285) (lf 720660604922314760) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 765702099425329160) (lf 548883)) (node (lf 8265006124671624773776) (lf 112155286732824) (lf 828759099465662500) (lf 8265006124671624773776)) (node (lf 5436383241) (lf 1008900880973905964) (lf 5436383241) (lf 5436383241)) (node (lf 135805726941351) (lf 119855224012890) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 85771235524636) (lf 6272559594774731063308) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 125352782102552) (lf 909834882237677636) (lf 90068884532267570048622602)) (node (lf 1071978770998051014) (lf 1026937269984591924) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210993) (lf 1130496974890811412) (lf 7584210993) (lf 7584210993))) (node (node (lf 7748434236364146507923) (lf 119852807651339) (lf 7010456383720266088468) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 954848891365916700) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571222) (lf 981884781439172662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563640414) (lf 137999715794980) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214830107) (lf 1026938371845161046) (lf 882806692101259286) (lf 2214830107)) (node (lf 4362592289) (lf 8456192040) (lf 4362592289) (lf 4362592289)) (node (lf 69825364451415) (lf 8265096213702441074752) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 138003205521488) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3506547) (lf 909818389160312840) (lf 1597587)) (node (lf 1351717) (lf 117653516009496) (lf 101166210482214) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 8855392013067104190508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991335) (lf 1080990362862747750) (lf 991335) (lf 991335))) (node (node (lf 7527046286980976582794) (lf 9060122664) (lf 6051225687487578062860) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1035913683047612444) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 119853881704500) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 134702523662358) (lf 2007267) (lf 2007267))) (node (node (lf 30238247673875) (lf 100059450884107) (lf 6125057704176870785044) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 9150666010240467468316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 1008911876090232890) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 1130511270018580522) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 1080989262411497483) (lf 6125039693076896153626) (lf 990878240020267148)) (node (lf 14161584323) (lf 1008923970718318632) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973726) (lf 8043735291414593568844) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244351) (lf 909804095508938760) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 9060024331) (lf 108863999754248) (lf 11074183301)) (node (lf 30239321546787) (lf 1026932871938015256) (lf 972878685991010346) (lf 30239321546787)) (node (lf 44535388872717) (lf 981884780365135924) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 16845832200) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302663) (lf 126452897726504) (lf 720652911562194956) (lf 1302663)) (node (lf 4228243495) (lf 981870486713958428) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 131948912394292) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007253) (lf 1130507970409906202) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 123154631229498) (lf 999900282278887444) (lf 13745439023113)) (node (lf 532539) (lf 94566456066088) (lf 532539) (lf 532539)) (node (lf 136354476007636) (lf 1117009263874179130) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178773) (lf 138002266783818) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 136348771008632) (lf 882790194729222170) (lf 14966595743)) (node (lf 125908377247941) (lf 125352782102568) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764448) (lf 1117004866230616140) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293515) (lf 693636807732150280) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751668233) (lf 112159246352408) (lf 999906875724562440) (lf 2751668233)) (node (lf 22542605918217) (lf 117654858416152) (lf 108863999836230) (lf 22542605918217)) (node (lf 5436465227) (lf 963875879145439284) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897103) (lf 1130493675819008012) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456909) (lf 94565113888779) (lf 7305766414088694906892) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 981870486714007580) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151174) (lf 7527136373262611120182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 1130511269347491872) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738707987) (lf 1116998270033264704) (lf 8191048005539336503318) (lf 50031738707987)) (node (lf 34638576148527) (lf 864791188308672552) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 123152416636986) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 134703328395332) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293657) (lf 105557411561496) (lf 7453376406470775062560) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 981879282806980652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 125909316706469) (lf 8855464093750886432854) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 101165404733448) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 882795691481792520) (lf 1138821)) (node (lf 2617548835) (lf 123151745187864) (lf 972878685588357156) (lf 2617548835)) (node (lf 729169) (lf 1080958476085575724) (lf 729169) (lf 729169)) (node (lf 1108016365720846502) (lf 8855464099248444571744) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 86321394720901) (lf 954848891969896476) (lf 7453151215494289850380) (lf 86321394720901)) (node (lf 94569476931722) (lf 1117024657037197336) (lf 8191327254005001420868) (lf 94569476931722)) (node (lf 7583965261) (lf 1117009263874179124) (lf 7583965261) (lf 7583965261)) (node (lf 16175186156) (lf 1130512368053829652) (lf 16175186156) (lf 16175186156))) (node (node (lf 46732801155093) (lf 125353654517812) (lf 7969687075554907602964) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 8855419025868775440412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 8486529194683838267446) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1130500274633703462) (lf 3162371) (lf 3162371))) (node (node (lf 2214830093) (lf 1117010364661170262) (lf 999900282413105174) (lf 2214830093)) (node (lf 106115691323553) (lf 105560230330408) (lf 106115691323553) (lf 106115691323553)) (node (lf 105784551419033653416149022) (lf 981890278997311552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 1130534363252768862) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3424633) (lf 792726996127137800) (lf 872488965)) (node (lf 55528894341157) (lf 126450682773528) (lf 882796791798988838) (lf 55528894341157)) (node (lf 120410416455883) (lf 963864886713696300) (lf 120410416455883) (lf 120410416455883)) (node (lf 925797) (lf 1117024657439916144) (lf 925797) (lf 925797))) (node (node (lf 253963) (lf 100064886702120) (lf 7010456379322219577356) (lf 253963)) (node (lf 792728653582860428) (lf 774704901707366428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1026943867054456884) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1130512368188047382) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 1035927978913873974) (lf 7305649324896429572116) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 819749693805658152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 1080969471201902650) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 1130522265135022122) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1080990363466727526) (lf 7305631313796454940698) (lf 2214846487)) (node (lf 15235342531) (lf 1026940568519524392) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 8486466156383682871372) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 720657306387382280) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 85771235328024) (lf 122058139484168) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 963886874261880856) (lf 891809488611885104) (lf 88858040197222780681601030)) (node (lf 1495239061920055308) (lf 1116992771199516724) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177933) (lf 134703462531080) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 131950724382760) (lf 7305649320498383061004) (lf 1187857)) (node (lf 35737416622121) (lf 1080949679992504348) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 131949851967540) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 137999044706330) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 126453166161978) (lf 8191210134026410508308) (lf 48929945346057)) (node (lf 532533) (lf 112155286732840) (lf 532533) (lf 532533)) (node (lf 1558297154224275482) (lf 117654858416186) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 138003608961118) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 819740897712504856) (lf 7305649331493499338784) (lf 12819095703)) (node (lf 1026937276964839618) (lf 126452293746728) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859683) (lf 8855419056655101018196) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 101165136265224) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 119852807421963) (lf 999907975236206600) (lf 221195)) (node (lf 2751782921) (lf 1026940568519524376) (lf 972888582535184458) (lf 2751782921)) (node (lf 5302214727) (lf 105560230330420) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 138001058463756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 100059182432267) (lf 5682272796012252938260) (lf 1543675923)) (node (lf 132504104607889) (lf 7822284264148849655836) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748119) (lf 864791191127326774) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708437720) (lf 1130522264463933472) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85232590957989897410068490) (lf 1080976068271767563) (lf 720658409120333846) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1035927976698888232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 1035953265466703930) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 1130525565414785092) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919787536) (lf 7113867288) (lf 8191327234213792120864) (lf 87046201075363972919787536)) (node (lf 5436399685) (lf 94565113954348) (lf 5436399685) (lf 5436399685)) (node (lf 1099004218327990436) (lf 117656200757334) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473755) (lf 909811792090447880) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 882793492458504200) (lf 155653)) (node (lf 106113677893777) (lf 981879282806915096) (lf 7231871364596804927524) (lf 106113677893777)) (node (lf 663623) (lf 8043600165833586163756) (lf 663623) (lf 663623)) (node (lf 7449927719) (lf 1008926171754922074) (lf 7449927719) (lf 7449927719))) (node (node (lf 1400971) (lf 131950455947288) (lf 118753162035208) (lf 1400971)) (node (lf 1400875) (lf 1035951066443415576) (lf 1071975470918910040) (lf 1400875)) (node (lf 7449862223) (lf 981896874993221684) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235982) (lf 1130525561656688652) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013707411) (lf 105562444922932) (lf 7231799298206673846292) (lf 12013707411)) (node (lf 131954281685136) (lf 918820094346887196) (lf 131954281685136) (lf 131954281685136)) (node (lf 119311441649815) (lf 8486421108292781178934) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056429) (lf 1130500274499485732) (lf 2056429) (lf 2056429))) (node (node (lf 8043492070650799079562) (lf 1117009264881107028) (lf 7305649325995941199894) (lf 8043492070650799079562)) (node (lf 105565935550622) (lf 119852807700520) (lf 105565935550622) (lf 105565935550622)) (node (lf 1826911) (lf 126452293746746) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 1130525565549002822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3539307) (lf 1071946878649925640) (lf 1204359)) (node (lf 12013838499) (lf 136347495333912) (lf 8781415882289246978086) (lf 12013838499)) (node (lf 1663051) (lf 8412580083304722071596) (lf 1663051) (lf 1663051)) (node (lf 7584145509) (lf 1117015861346893920) (lf 7584145509) (lf 7584145509))) (node (node (lf 95118293049477) (lf 1035913685531148316) (lf 6051207673089068548108) (lf 95118293049477)) (node (lf 24741897609229) (lf 864776894657396764) (lf 1071965570347958342) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 1035945568885194804) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974947) (lf 1130488178931875862) (lf 974947) (lf 974947))) (node (node (lf 117108525670533) (lf 9329000500) (lf 7010483405318030360596) (lf 117108525670533)) (node (lf 105015777091735) (lf 8486529180390187106332) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 100064014712886) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 137999850012710) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 1117012563684425818) (lf 7453376400973216923670) (lf 88521223348365)) (node (lf 106115221553312) (lf 981896874993221672) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025195727) (lf 1035933474525855808) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326257) (lf 738667307118723080) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 101166881308680) (lf 2483134469)) (node (lf 94569074278532) (lf 105560230330392) (lf 8781559997477323096102) (lf 94569074278532)) (node (lf 981897982156300426) (lf 8855446056262632734764) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991345) (lf 137999446966280) (lf 991345) (lf 991345))) (node (node (lf 81605370723245044590002182) (lf 116557292929064) (lf 6051252709085342334988) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8412490002516081475612) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1035953265466703924) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 1130534358420930582) (lf 2056371) (lf 2056371))) (node (node (lf 118209782210711) (lf 105557411708939) (lf 6494019607249497178132) (lf 118209782210711)) (node (lf 16644513974) (lf 981879282806915112) (lf 16644513974) (lf 16644513974)) (node (lf 136903762043093) (lf 112157300195386) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 1130512369932877872) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 131948912394251) (lf 6493992588950267789338) (lf 6375596059)) (node (lf 5704884293) (lf 1026943867054456872) (lf 5704884293) (lf 5704884293)) (node (lf 12986944728738332016672) (lf 9150593979034708475980) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293511) (lf 855765297221763080) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 9328558104) (lf 104458973855752) (lf 1237127)) (node (lf 127005875298467) (lf 116555346771992) (lf 999903583229689918) (lf 127005875298467)) (node (lf 1062970472097464516) (lf 125351036928052) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994217999302828) (lf 138003205521416) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2214731785) (lf 94561892663307) (lf 7453250294686092181516) (lf 2214731785)) (node (lf 62125695672337) (lf 7527091322972686172188) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834291348) (lf 981884780365168694) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798647) (lf 1130493677161185312) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573011789929414664) (lf 131950724382778) (lf 8191246162823429537812) (lf 10330573011789929414664)) (node (lf 368669) (lf 125351036878888) (lf 368669) (lf 368669)) (node (lf 122610245066907) (lf 1035947767908483130) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 138001460625470) (lf 3408153) (lf 3408153))) (node (node (lf 53328528793629) (lf 85769020735512) (lf 882806692772347936) (lf 53328528793629)) (node (lf 1026937276964839556) (lf 136347898544168) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789603) (lf 8855473099850629562452) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 82468740972552) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3440993) (lf 972865486348091400) (lf 548871)) (node (lf 864779649745649808) (lf 100059182432280) (lf 8191102056431446442020) (lf 864779649745649808)) (node (lf 581641) (lf 954857684640153644) (lf 581641) (lf 581641)) (node (lf 131407143526567) (lf 1035947768177016922) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42333143965709) (lf 774704907143184412) (lf 5682263784414951669772) (lf 42333143965709)) (node (lf 58827831861283) (lf 123153758814232) (lf 891820483728162884) (lf 58827831861283)) (node (lf 14966972615) (lf 112158642372660) (lf 14966972615) (lf 14966972615)) (node (lf 131957436235982) (lf 1130491477332590612) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161207443) (lf 116553870114827) (lf 6051225691885624573972) (lf 14161207443)) (node (lf 12282388643) (lf 954848890023739420) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 8265123229802647207990) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941725) (lf 1130511269615927332) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 1008923973335646294) (lf 6494019608349008805910) (lf 1286173)) (node (lf 12819284126) (lf 7114014760) (lf 12819284126) (lf 12819284126)) (node (lf 53332690034719) (lf 1117024657037197370) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162411) (lf 1130525565817438282) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3342703) (lf 855775192826560520) (lf 1335435)) (node (lf 15235080355) (lf 105557411708952) (lf 855785095410728998) (lf 15235080355)) (node (lf 58829979639883) (lf 8412634126500250615852) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098343) (lf 9150666049822886068324) (lf 8121098343) (lf 8121098343))) (node (node (lf 6346382602072256233604) (lf 94567060045864) (lf 7305586270103599759372) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 981870486713860124) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 117656200593460) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 1130494776001740822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558232961156) (lf 136348770959412) (lf 720657309608706068) (lf 116558232961156)) (node (lf 105015642841255) (lf 1035913684658733084) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 954868679756480570) (lf 66526426882073) (lf 66526426882073)) (node (lf 3449251) (lf 1130500274902138922) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 1117015861950873696) (lf 999881586957221910) (lf 720662262378037388)) (node (lf 5033746499) (lf 1026937269984591912) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 105561572851776) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408183) (lf 855760899175186440) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 999895880608120840) (lf 10000375941)) (node (lf 1026915284114751620) (lf 963882476215304216) (lf 7453277332776530870314) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 9150620983040286703660) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605658701864) (lf 138000118136840) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 1695889) (lf 123154362794024) (lf 7010483400919983849484) (lf 1695889)) (node (lf 3154468903) (lf 864776894657495068) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 125352782102580) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9224480056518695862450) (lf 1130496975293464602) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870386419851398) (lf 117653516009483) (lf 891813891221798932) (lf 963870386419851398)) (node (lf 4228341787) (lf 94565113888808) (lf 4228341787) (lf 4228341787)) (node (lf 123159866687700) (lf 1008922871206674490) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260687) (lf 1130534360165761072) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 9329164394) (lf 101165405175834) (lf 10805829787)) (node (lf 117111747289283) (lf 125351439925288) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 112158642618444) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 81369229328392) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 9328607256) (lf 909834881834975240) (lf 22541666230281)) (node (lf 126456052375686) (lf 981902372551442456) (lf 107764488208452) (lf 126456052375686)) (node (lf 8707854107422429315212) (lf 136347495383092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929871) (lf 1130485979237498892) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436088337) (lf 981879282806915079) (lf 909828289194442764) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 864776894657544220) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 1080963973643714614) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 134702523744288) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029725442067) (lf 963875882433953856) (lf 972858889278717972) (lf 50029725442067)) (node (lf 69823350956091) (lf 136347495333928) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956382669815962) (lf 119855223881786) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195163) (lf 1103490773510832196) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 94560953106456) (lf 7305793446681575456800) (lf 53330676293661)) (node (lf 127008023044291) (lf 918828887084269612) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 8412724221582542372950) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 738675003700232200) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 792723697592205320) (lf 548899)) (node (lf 1008911880453079184) (lf 116553870114840) (lf 7010555471708161441828) (lf 1008911880453079184)) (node (lf 729157) (lf 1026915279751823404) (lf 729157) (lf 729157)) (node (lf 131407143297191) (lf 1080983765792981082) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 85765799510027) (lf 7010429357724455305228) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 126450951569432) (lf 7969903274725300846660) (lf 90068884532267569981440010)) (node (lf 6510223439) (lf 1035944469373550644) (lf 6510223439) (lf 6510223439)) (node (lf 62129856716849) (lf 1130500273425743892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 119856096297012) (lf 7305604288900155785236) (lf 1220629)) (node (lf 1499191) (lf 8043744272225569259548) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 8855419040162426601526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 1130525563267301412) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15944730714125) (lf 1035945571099918422) (lf 909828289865531414) (lf 15944730714125)) (node (lf 35738356162593) (lf 981890277923356712) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 9150539929242110165056) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 138003608223824) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3252619) (lf 91264834125832) (lf 1597603)) (node (lf 29140078370853) (lf 119852807700504) (lf 972878685722574886) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 8043744281021662281772) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121016361) (lf 1117019159881777254) (lf 8121016361) (lf 8121016361))) (node (node (lf 7527046286980775231620) (lf 3489988619) (lf 6125012663782550487052) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 1116978477548240924) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 1080983764853276724) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 138001058545686) (lf 2007251) (lf 2007251))) (node (node (lf 30238650343447) (lf 100064886734902) (lf 6272631656766815633428) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 1080949680932519964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1026926274868150330) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 1130512369530224682) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489035404) (lf 1117018061242564708) (lf 6272613645666841002010) (lf 990879889489035404)) (node (lf 15235326147) (lf 1026938369496236072) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 9150539935839179931724) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 76971182751752) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 123154362793995) (lf 111063023042568) (lf 13221666949)) (node (lf 30239724216359) (lf 1035940071326973976) (lf 8781541985277836836906) (lf 30239724216359)) (node (lf 1495239061920104516) (lf 1026920777309929524) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 138001460477960) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 126450682626059) (lf 7969714092754625363980) (lf 1695879)) (node (lf 7449468967) (lf 1026906483658752028) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 136347495776308) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1130511268944838682) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 125351036928011) (lf 7305766418486741418004) (lf 48929945346069)) (node (lf 483381) (lf 100059182432296) (lf 483381) (lf 483381)) (node (lf 1794139) (lf 981902372551442490) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 16845832272) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 85764591550488) (lf 891797393983979546) (lf 10671579287)) (node (lf 117111747289221) (lf 126450951569448) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095008) (lf 8265105231896812109908) (lf 123709958095008) (lf 123709958095008)) (node (lf 3342667) (lf 738672804676943880) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 116557292929048) (lf 909835981346619400) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 1117010363385823256) (lf 972886383511928902) (lf 2751782949)) (node (lf 5436465223) (lf 981890277923356724) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 1130494775330652172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879587985) (lf 94567328989228) (lf 7969876222341210996748) (lf 11879587985)) (node (lf 106114751766673) (lf 85769020981276) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 8043645207327418089526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1130512368859136032) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 105561572507659) (lf 828750302432985110) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 918834384642424872) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 1080987063388209210) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 138001863278660) (lf 3178785) (lf 3178785))) (node (node (lf 87045020344130017658339344) (lf 116553870016536) (lf 891800692518862880) (lf 87045020344130017658339344)) (node (lf 1035945575395639430) (lf 1008900880973856812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497435301) (lf 1026938371241181270) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 855768595756695560) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 891802890870751240) (lf 1204357)) (node (lf 2885984291) (lf 125351036878872) (lf 882795692287361060) (lf 2885984291)) (node (lf 5973352457) (lf 1116987273641410604) (lf 5973352457) (lf 5973352457)) (node (lf 1071983720075411622) (lf 1026943868799320160) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95117487743109) (lf 954848888546885643) (lf 666609716033650700) (lf 95117487743109)) (node (lf 11476942986) (lf 136347898544152) (lf 8781623064364780814404) (lf 11476942986)) (node (lf 5436448785) (lf 116556688949300) (lf 5436448785) (lf 5436448785)) (node (lf 132507124990128) (lf 1130514567077117972) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801187861) (lf 126452897726516) (lf 6051252713483388846100) (lf 46732801187861)) (node (lf 105015777091763) (lf 9150566931048665137180) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348821) (lf 8855464076158700388406) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 138001058676774) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 117657073336406) (lf 1071957876451164182) (lf 88521223397525)) (node (lf 106115288670369) (lf 1080969471201902632) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424664121374) (lf 8855419045659984740416) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211569) (lf 666609712007053320) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 855777391849848840) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 7114014744) (lf 7453376409769309945894) (lf 88253503491431971867082756)) (node (lf 120410282221763) (lf 8412697176895033917484) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584129065) (lf 137998104625160) (lf 7584129065) (lf 7584129065))) (node (node (lf 385035) (lf 9328607272) (lf 7305604284502109274124) (lf 385035)) (node (lf 1062946280693907620) (lf 7084324429206577840156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 123152416636980) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 1130514567211335702) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 1035927979182309430) (lf 738671708118220820) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 94561892663336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 1116998268757737530) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 1130525563669954602) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1080990363735162982) (lf 7453205266386399789082) (lf 4228128799)) (node (lf 14161633475) (lf 1035947767908483112) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 963882478899740748) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 738671705165299720) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 9060024344) (lf 130854232637448) (lf 73735)) (node (lf 88859811084653856798556166) (lf 981901273039798296) (lf 891817192172601406) (lf 88859811084653856798556166)) (node (lf 130305886871749) (lf 105557411708980) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177901) (lf 138001997414408) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 136348770959400) (lf 7453223273088327909388) (lf 1140957193)) (node (lf 35737416605737) (lf 1116978477548339228) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 136347898544180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 1130522264061280282) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619751945) (lf 7114014727) (lf 7453367392674450538516) (lf 18143619751945)) (node (lf 532525) (lf 116553870114856) (lf 532525) (lf 532525)) (node (lf 1558297154224209946) (lf 1117010363385823290) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 138004682702958) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 85765799510040) (lf 6494001599448057430048) (lf 14966579351)) (node (lf 954875284410613892) (lf 131948912394280) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181475939) (lf 9150593983432754987092) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 855766396733407240) (lf 3490125) (lf 3490125)))) (node (node (node (lf 352267) (lf 123154362794008) (lf 1071965570347876360) (lf 352267)) (node (lf 26940786647049) (lf 1035947767908483096) (lf 118759604551760) (lf 26940786647049)) (node (lf 6375989323) (lf 1080969471201902644) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324271) (lf 1130507969470382092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812111379) (lf 100064886702132) (lf 6051207677487115059220) (lf 1812111379)) (node (lf 105564995944592) (lf 8043645193033766928412) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610110881991) (lf 9150449851752004452406) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708437688) (lf 1130525562998865952) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 87421711769747) (lf 1117004867103031372) (lf 7969714098252183502870) (lf 87421711769747)) (node (lf 96114251527134608856825886) (lf 100064014286888) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832804045) (lf 1117018059967332410) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 1130534361507938372) (lf 3293473) (lf 3293473))) (node (node (lf 87046201075363972785569808) (lf 8456044568) (lf 6272640672762163413028) (lf 87046201075363972785569808)) (node (lf 5973270597) (lf 1080958476085526572) (lf 5973270597) (lf 5973270597)) (node (lf 9003074083391570215076) (lf 1080981566769725526) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 84667764260872) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 891800691847462920) (lf 286725)) (node (lf 123705863938193) (lf 1026915279751708696) (lf 7305658340891777351716) (lf 123705863938193)) (node (lf 5436399625) (lf 8412535047308448284716) (lf 5436399625) (lf 5436399625)) (node (lf 6912794663) (lf 8486529214475047567450) (lf 6912794663) (lf 6912794663))) (node (node (lf 1663115) (lf 136348502523928) (lf 122052099571720) (lf 1663115)) (node (lf 58827026571307) (lf 123152416636952) (lf 882809985938522174) (lf 58827026571307)) (node (lf 13893198023) (lf 1026932871938015284) (lf 13893198023) (lf 13893198023)) (node (lf 16108085478) (lf 1130534357749841932) (lf 16108085478) (lf 16108085478))) (node (node (lf 14161191059) (lf 112155286732811) (lf 675621313334919188) (lf 14161191059)) (node (lf 1466419) (lf 8043735265026314502172) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 918834386655871030) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056413) (lf 134702523777060) (lf 2056413) (lf 2056413))) (node (node (lf 981871590655615114) (lf 1117009265149542484) (lf 828753600967917590) (lf 981871590655615114)) (node (lf 12886466742) (lf 123151745237032) (lf 12886466742) (lf 12886466742)) (node (lf 53332690034775) (lf 131948912394298) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 1130534361642156102) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3211631) (lf 765703198936973320) (lf 1335431)) (node (lf 15235063971) (lf 8456142872) (lf 828759099599880230) (lf 15235063971)) (node (lf 50032947060803) (lf 864785693569187884) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121016421) (lf 8855473108646722584676) (lf 8121016421) (lf 8121016421))) (node (node (lf 112710479093893) (lf 1080949681804935196) (lf 6272568601973985820684) (lf 112710479093893)) (node (lf 26941055082509) (lf 918820090991149084) (lf 8191327255104513048646) (lf 26941055082509)) (node (lf 1728595) (lf 117654858416180) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1130491477466808342) (lf 811091) (lf 811091))) (node (node (lf 85771907383428) (lf 131948911951883) (lf 7231844334202947633172) (lf 85771907383428)) (node (lf 135802505339063) (lf 8855464061865049227292) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348761) (lf 1080963974583681078) (lf 53332287348761) (lf 53332287348761)) (node (lf 3285391) (lf 1130522264866586662) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682645) (lf 119855828156506) (lf 891795194960723990) (lf 121506840682645)) (node (lf 1597507) (lf 1008918473160097832) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 8855473088855513284672) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 747674506507681800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 855780690384781320) (lf 2483200005)) (node (lf 125355869642914) (lf 1116998268757737496) (lf 1071947978161913894) (lf 125355869642914)) (node (lf 981896882577490058) (lf 8855464070661142249516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121098281) (lf 134701180551176) (lf 8121098281) (lf 8121098281))) (node (node (lf 1187979) (lf 117656804573224) (lf 6125039685380314759180) (lf 1187979)) (node (lf 3288719399) (lf 8855211860285916020764) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 125351439925300) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 1130491477735243802) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 105562444922938) (lf 7305676346494193844244) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1008900880973791272) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930391) (lf 1080976068271767610) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 1130514568956166192) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 131950724382826) (lf 828753601236353050) (lf 4228112407)) (node (lf 6778626117) (lf 1035951066443415592) (lf 6778626117) (lf 6778626117)) (node (lf 1585320401054597152) (lf 1008918475173527628) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 882786895388639240) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 100064618266648) (lf 999903577189629960) (lf 1368199)) (node (lf 100066766635142) (lf 1080980466318344216) (lf 1071961177267748926) (lf 100066766635142)) (node (lf 990904631520952460) (lf 126450682773556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 138003608223752) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 94567328596012) (lf 7305703363693911605260) (lf 3288473609)) (node (lf 35737416572945) (lf 8043600157037493141532) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 1008906378532044854) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1130494776672829472) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573015638421438472) (lf 136347495383051) (lf 909808493958610964) (lf 10330573015638421438472)) (node (lf 1564735) (lf 126450682724392) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 119853881704506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 1130522266477199422) (lf 3424537) (lf 3424537))) (node (node (lf 35736342732825) (lf 1080949679992307736) (lf 101165807829024) (lf 35736342732825)) (node (lf 1630279) (lf 819749693805723692) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 8412697199984778100822) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 972859988789870600) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3473761) (lf 999887084514967560) (lf 286731)) (node (lf 1008894837821505680) (lf 3892740120) (lf 7010528450110397169700) (lf 1008894837821505680)) (node (lf 5973352517) (lf 963864884029112364) (lf 5973352517) (lf 5973352517)) (node (lf 127008828350631) (lf 8855473103149164445786) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42333143932933) (lf 85770967089180) (lf 6051198665889813790732) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 1035953265466703896) (lf 7969885260326791331908) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 981901273039798324) (lf 16040714439) (lf 16040714439)) (node (lf 16040902862) (lf 1130493676355878932) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013756563) (lf 116557561364532) (lf 6125012668180596998164) (lf 12013756563)) (node (lf 12282388627) (lf 8855392004271011168284) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 8412697182392592056374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 137455329968348) (lf 1130512369127571492) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 18143888236565) (lf 1008923970718318603) (lf 792716003158392854) (lf 18143888236565)) (node (lf 1581121) (lf 131948912001064) (lf 1581121) (lf 1581121)) (node (lf 53332690001999) (lf 131949851967546) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195179) (lf 1130534361910591562) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3482023) (lf 882796790993436680) (lf 1597579)) (node (lf 12013887651) (lf 112155286781976) (lf 891813892429758502) (lf 12013887651)) (node (lf 58829979607107) (lf 8855355984270085161004) (lf 58829979607107) (lf 58829979607107)) (node (lf 925799) (lf 1117019159479009382) (lf 925799) (lf 925799))) (node (node (lf 7526974222789667537028) (lf 94560953106443) (lf 7453160222693544607756) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 1008892084880736284) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 1008926169741606964) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 1130496975025029142) (lf 2023669) (lf 2023669))) (node (node (lf 116558702747780) (lf 8456142859) (lf 7969714097152671875092) (lf 116558702747780)) (node (lf 100617327796375) (lf 1116978477548781596) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 963875879145439290) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 138001058709546) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084564) (lf 1117015862219309152) (lf 1071939182068891670) (lf 990879889489084564)) (node (lf 13356277955) (lf 1035944469373550632) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099679) (lf 1080969472141819968) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424567) (lf 882782497342062600) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 104465953177608) (lf 11074117765)) (node (lf 125355869642884) (lf 981896874993221656) (lf 792726998274670634) (lf 125355869642884)) (node (lf 44535388921869) (lf 1080958477025542188) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 138000520839176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 125353386082344) (lf 7305631306099873546252) (lf 1302667)) (node (lf 4228243499) (lf 954848888547082268) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237843) (lf 1080990361923141684) (lf 121510599237843) (lf 121510599237843)) (node (lf 2040053) (lf 1130500273828397082) (lf 2040053) (lf 2040053))) (node (node (lf 7896026205551422750854) (lf 119852807700491) (lf 101165002522644) (lf 7896026205551422750854)) (node (lf 3959775259) (lf 1080958476085461032) (lf 3959775259) (lf 3959775259)) (node (lf 136354006221012) (lf 116555346772026) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293455) (lf 138001461477438) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 1117024658312331376) (lf 972878684917268506) (lf 10805829783)) (node (lf 125907840311491) (lf 1080989262411497512) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961569) (lf 9150666036628746534988) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244363) (lf 972858889278226440) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1677860873) (lf 105562176487448) (lf 107757508788232) (lf 1677860873)) (node (lf 1035927981061849222) (lf 1008923970718318616) (lf 972885284000301124) (lf 1035927981061849222)) (node (lf 1062970472097415308) (lf 918839882200645684) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856929839) (lf 1130488178260787212) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 981879286095626284) (lf 101164465651724) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 918820090991296540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 1116992771199549494) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 138001058627616) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 1026926277485690944) (lf 5903651740395191353366) (lf 50031738724379)) (node (lf 35738356211759) (lf 8456142888) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 1026943867054456890) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 1130512371275055172) (lf 3244315) (lf 3244315))) (node (node (lf 35736342700049) (lf 3489988632) (lf 882793493264105504) (lf 35736342700049)) (node (lf 127008023109831) (lf 954857684640104492) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603336999258325028) (lf 9150593984532266614870) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 747682203089190920) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 101166075904008) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 117653515960344) (lf 7231916400593078714404) (lf 1008911880453062800)) (node (lf 5973254153) (lf 1035922479140782124) (lf 5973254153) (lf 5973254153)) (node (lf 135805189808295) (lf 1117012562812010586) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 85771235573788) (lf 7231790286609372577804) (lf 81000834017446539126980612)) (node (lf 94569476931722) (lf 126452293746712) (lf 972885277557784644) (lf 94569476931722)) (node (lf 7583965263) (lf 116555346772020) (lf 7583965263) (lf 7583965263)) (node (lf 7583965233) (lf 138001058529300) (lf 7583965233) (lf 7583965233))) (node (node (lf 29139004497941) (lf 123154631229492) (lf 7453178241490100633620) (lf 29139004497941)) (node (lf 34638307581975) (lf 9150548916650155622428) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 981884782781349942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563509310) (lf 1130534359360454692) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946378253) (lf 1080981567373705302) (lf 101165136740374) (lf 1946378253)) (node (lf 106115691389105) (lf 1008911876090232872) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451359) (lf 8043744292016778559552) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326251) (lf 138004682096720) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 999890383049900040) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 123151745237016) (lf 999900283486847014) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 8265105209906579554348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 843817) (lf 1117024657037197418) (lf 843817) (lf 843817))) (node (node (lf 253969) (lf 9328558120) (lf 6272586616372495335436) (lf 253969)) (node (lf 130304007577741) (lf 85770363011100) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 1117012562409111604) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 1130507970141470742) (lf 2007219) (lf 2007219))) (node (node (lf 47830836387863) (lf 864791188308672523) (lf 6493992585651732906004) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 1116978477951549468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 1035933474257109050) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 1130514568553513002) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 125353654730852) (lf 828750302701420570) (lf 1302559)) (node (lf 13624729795) (lf 1035945568885194792) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 8043744298613848326220) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309887) (lf 675621309442588680) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 85770966892568) (lf 12348686344) (lf 13221798021)) (node (lf 56628540153895) (lf 1080976068271767576) (lf 972878686393663536) (lf 56628540153895)) (node (lf 1495239061920104460) (lf 100062672109620) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13355938164155175485482) (lf 134703328296968) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695903) (lf 126453166161960) (lf 8191075021639542636556) (lf 1695903)) (node (lf 7449600047) (lf 1035913683047710748) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 8456585268) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523817079) (lf 1130512368456482842) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768329) (lf 125353654517818) (lf 7453340371076686266388) (lf 18143619768329)) (node (lf 483373) (lf 3892740136) (lf 483373) (lf 483373)) (node (lf 52232909840411) (lf 1008923970718318650) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 134704671424600) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 774704900767711256) (lf 6125057710773940551712) (lf 12819095707)) (node (lf 125907840311429) (lf 1080990361923141672) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709958062240) (lf 9150548947436481200212) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375437) (lf 747680004065902600) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1138699) (lf 116557561364504) (lf 108857020432392) (lf 1138699)) (node (lf 26940786663433) (lf 117656200593432) (lf 999907981276201030) (lf 26940786663433)) (node (lf 6376005711) (lf 1008911876090232884) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 1130496974353940492) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 96767761850508) (lf 1080958476085461003) (lf 7453376395475658784780) (lf 96767761850508)) (node (lf 132504104607917) (lf 1080949679992553500) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110882003) (lf 8265006136212335362102) (lf 122610110882003) (lf 122610110882003)) (node (lf 206716307161176) (lf 1130514567882424352) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590831888008332066826) (lf 981896878281670732) (lf 7231844335302459260950) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 981884780365135912) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305045) (lf 1117015860944044090) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 1103500669115629636) (lf 3211553) (lf 3211553))) (node (node (lf 87046200935750735069642768) (lf 123151745089560) (lf 8191246169420499304480) (lf 87046200935750735069642768)) (node (lf 1035945575865442438) (lf 1026915279751774252) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1099008066820260036) (lf 1035945569153761366) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391835) (lf 882790193923571720) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 909817289648668680) (lf 1335429)) (node (lf 2886000675) (lf 126450682724376) (lf 891802891542118436) (lf 2886000675)) (node (lf 663561) (lf 7527136367765052981292) (lf 663561) (lf 663561)) (node (lf 1108012517094375590) (lf 1035951068054077536) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293082253) (lf 954848892238331932) (lf 7969660049559096819724) (lf 95118293082253)) (node (lf 1417261) (lf 774704900767809564) (lf 8781560015069509140550) (lf 1417261)) (node (lf 62128917192781) (lf 981902372551442484) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990128) (lf 137998642053140) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83417800140907063963435012) (lf 126450682724363) (lf 6125039689778361270292) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 981870489130188828) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 1035927976967716918) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 1130507971215212582) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 1008926172627337306) (lf 8191210135125922136086) (lf 88521223397517)) (node (lf 106115624272048) (lf 1116998268757737512) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658228184424395685918) (lf 981890280339488832) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244337) (lf 675616911396012040) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 891806189405683720) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 131948912001048) (lf 891803991053746214) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 981879283881033772) (lf 120410416439491) (lf 120410416439491)) (node (lf 991333) (lf 137998641561608) (lf 991333) (lf 991333))) (node (node (lf 253959) (lf 105562176487464) (lf 7453178237092054122508) (lf 253959)) (node (lf 1062946280693907596) (lf 7822194192156302082076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 1080987063388209204) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 137998776270870) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279848181766) (lf 100064887128118) (lf 6494001592850987663380) (lf 84023517546408279848181766)) (node (lf 136902151184567) (lf 864785690750451752) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769369) (lf 105561572507706) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 1130534359763107882) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 720660608143589402) (lf 6375612447)) (node (lf 15235375299) (lf 119853881704488) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 8265123241897275113548) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 747678904554258440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 2684551179) (lf 882809985133166600) (lf 188423)) (node (lf 88859811120682653817520134) (lf 1008922871206674456) (lf 909831590682116158) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 116553870164020) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 138002265882632) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 9329164328) (lf 828753600296828940) (lf 2214731789)) (node (lf 26941055115281) (lf 85770363109404) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834406036) (lf 864791188308705334) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800663) (lf 1130525562596212762) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945329673) (lf 9060565050) (lf 882786896194338836) (lf 48929945329673)) (node (lf 532509) (lf 117653515960360) (lf 532509) (lf 532509)) (node (lf 1558295504352788506) (lf 117656200593466) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 1130511271360757822) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 864776894657298456) (lf 7231871362397781671968) (lf 14966841503)) (node (lf 1026932878448541828) (lf 8456585256) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181492323) (lf 8855464092651374805076) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 882787994900283400) (lf 3178833) (lf 3178833)))) (node (node (node (lf 614411) (lf 125353386082328) (lf 111056043720712) (lf 614411)) (node (lf 3288670245) (lf 119853881704472) (lf 122058139484240) (lf 3288670245)) (node (lf 7449731147) (lf 1116998268757737524) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 1130512367516958732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 3892740107) (lf 6272568606372032331796) (lf 1812127763)) (node (lf 131954281685164) (lf 9150449837458353291292) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804653084887) (lf 864791192469504054) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521802424) (lf 1130534359092019232) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407194837147) (lf 963886877550231636) (lf 6272631657866327261206) (lf 120407194837147)) (node (lf 96114251527134608588390430) (lf 105557411708968) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 126450951569466) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 1130514570432561222) (lf 3178789) (lf 3178789))) (node (node (lf 106113677910173) (lf 94561490010136) (lf 6494001601647080685604) (lf 106113677910173)) (node (lf 581701) (lf 1116987273641361452) (lf 581701) (lf 581701)) (node (lf 1099008066820014244) (lf 8412724223781565628506) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211615) (lf 738678302235164680) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 909815090625380360) (lf 548869)) (node (lf 123708011454621) (lf 1080958476085461016) (lf 7453232293481722200100) (lf 123708011454621)) (node (lf 729159) (lf 864785690750566444) (lf 729159) (lf 729159)) (node (lf 61029808136231) (lf 8855464095949909688410) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 9060728856) (lf 999917870841004040) (lf 1155085)) (node (lf 58827831877675) (lf 1080987063388209176) (lf 7969876249829001691198) (lf 58827831877675)) (node (lf 14966972619) (lf 1080976068271767604) (lf 14966972619) (lf 14966972619)) (node (lf 131957436235982) (lf 1130485979774369812) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10403111059) (lf 112159514787892) (lf 7969669061156398088212) (lf 10403111059)) (node (lf 3691421747) (lf 8412670146501176623132) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 918834387998048310) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007277) (lf 138001058660388) (lf 2007277) (lf 2007277))) (node (node (lf 981870491076804746) (lf 981902375571374166) (lf 747680006884605974) (lf 981870491076804746)) (node (lf 12886466718) (lf 125351036928040) (lf 12886466718) (lf 12886466718)) (node (lf 53332690034767) (lf 136347495776314) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 138002265931850) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3285391) (lf 792724797103849480) (lf 1597575)) (node (lf 11476983971) (lf 100059450884120) (lf 7305703377987562766374) (lf 11476983971)) (node (lf 58829040083011) (lf 9150449846254446313516) (lf 58829040083011) (lf 58829040083011)) (node (lf 843877) (lf 9150621013826612281444) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 1116978478823964700) (lf 6493929530858903093260) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 954848888546983964) (lf 999917870841004112) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 1080981565829988404) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1103472078725873686) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 131950724382772) (lf 7305631310497920057364) (lf 954848892909928580)) (node (lf 101717107859607) (lf 1035913683316555804) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 1116992771602710582) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 1130525563401519142) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 119856096591962) (lf 8191246163922941165590) (lf 121506840682637)) (node (lf 4765294659) (lf 1026932871938015272) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 1035933475868033088) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506485) (lf 765688905285599240) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 891809487940616200) (lf 4630683653)) (node (lf 1026915284114751620) (lf 105561572507672) (lf 8191327237512327004198) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 9150611975841031946284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 925737) (lf 137999715434504) (lf 925737) (lf 925737))) (node (node (lf 1187975) (lf 117657073008680) (lf 6272613637970259607564) (lf 1187975)) (node (lf 4228259887) (lf 9150359765465805717532) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 1080989262411497524) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 1130493676758532122) (lf 1859763) (lf 1859763))) (node (node (lf 963857191810515078) (lf 112159514787898) (lf 855785094202769428) (lf 963857191810515078)) (node (lf 16644571321) (lf 1026915279751708712) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930389) (lf 1117004865827602490) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 138000521101360) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 136348770959466) (lf 7305658335394219212826) (lf 6375596055)) (node (lf 6778691653) (lf 123153758814248) (lf 6778691653) (lf 6778691653)) (node (lf 123710025212121) (lf 9150611993433217990732) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424585) (lf 891794094777597960) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1630343) (lf 9060171800) (lf 1071961172301299720) (lf 1630343)) (node (lf 126455045701766) (lf 1117009263874179096) (lf 891820490707484740) (lf 126455045701766)) (node (lf 1062962225558880396) (lf 7114014772) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929895) (lf 138004682096648) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 864785695783780396) (lf 855785093665898508) (lf 5435957257)) (node (lf 62126769446953) (lf 819740901202378780) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775721031) (lf 1035927976698921014) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 1130496975696117792) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 136348770959418) (lf 8191264177221939052564) (lf 1269787)) (node (lf 35738356244535) (lf 7113965608) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675162) (lf 1080983764853276730) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 1130525565012131902) (lf 3522841) (lf 3522841))) (node (node (lf 53328528777241) (lf 1116978477548142616) (lf 972878685319921696) (lf 53328528777241)) (node (lf 6912925767) (lf 94561892728876) (lf 6912925767) (lf 6912925767)) (node (lf 15504007331) (lf 8486484176279750525014) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 999881586956746760) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 747687700647411720) (lf 286739)) (node (lf 1008911880453079196) (lf 105557411659800) (lf 7305676355290286866468) (lf 1008911880453079196)) (node (lf 663621) (lf 981879282807029804) (lf 663621) (lf 663621)) (node (lf 135805726941383) (lf 1035947769519194202) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 85765396856843) (lf 6124985642184786214924) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1080989262411497496) (lf 8191246189211708604484) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1008922871206674484) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 1130494775867523092) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 117653515960331) (lf 6272586620770541846548) (lf 14161240211)) (node (lf 100067571941522) (lf 9150539909450900865052) (lf 100067571941522) (lf 100067571941522)) (node (lf 8191327264458147414166) (lf 8486484158687564480566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826438225983) (lf 1130514568150859812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 1008923973604081750) (lf 855785094336987158) (lf 18143888236557)) (node (lf 4362592305) (lf 136347495383080) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701911) (lf 136347898544186) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 134704670638160) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3359091) (lf 891803990382395400) (lf 1335443)) (node (lf 15235113123) (lf 116553870163992) (lf 909828290939273254) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 8412670155297269645356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584145449) (lf 9150666050922397696102) (lf 7584145449) (lf 7584145449))) (node (node (lf 7527046280383705464964) (lf 94567328481320) (lf 675616915288408076) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1026906483658653724) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1026940568519524404) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 1130500273559961622) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 9329164340) (lf 8191075026037589147668) (lf 1237015)) (node (lf 105015642742935) (lf 85770363551772) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 981890277923356730) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 1130507971483648042) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084556) (lf 123154631475296) (lf 6051252716781923729434) (lf 990879889489084556)) (node (lf 13624713411) (lf 981902372551442472) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973774) (lf 1116998269160849472) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522871) (lf 891789696731021320) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 107764488110088) (lf 13221601413)) (node (lf 1368103) (lf 1008918473160097816) (lf 855785095679164458) (lf 1368103)) (node (lf 42336231399437) (lf 100059450884148) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 16443179016) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 125353654517800) (lf 7453205258689818394636) (lf 1695883)) (node (lf 7449468971) (lf 963856087936040988) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 1117019159478976564) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007269) (lf 138001058578458) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768341) (lf 119856096297018) (lf 972878684514615316) (lf 18143619768341)) (node (lf 34638576050203) (lf 1116987273641295912) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007638) (lf 1080980466318344250) (lf 136354476007638) (lf 136354476007638)) (node (lf 3326223) (lf 138001998348358) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 131950724497520) (lf 8191210137324945391642) (lf 12819112095)) (node (lf 125908377182403) (lf 1117018059967332392) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958095064) (lf 1080976069211586636) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260747) (lf 999880487445102600) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2751602697) (lf 105562444922904) (lf 972885277557686280) (lf 2751602697)) (node (lf 26940786663461) (lf 1035945568885194776) (lf 999906881764573252) (lf 26940786663461)) (node (lf 1695823) (lf 954868679756480564) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1130491476795719692) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 1026915279751708683) (lf 972878683977744396) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 954848888547131420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65426780905495) (lf 100064014319670) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 1130507970812559392) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 1035933476740448320) (lf 7010456384819777716246) (lf 50031738740763)) (node (lf 69823350956087) (lf 100059450884136) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 1035951066443415610) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 1130514570298343492) (lf 3277083) (lf 3277083))) (node (node (lf 53328528744465) (lf 3892641816) (lf 8781532972581023940640) (lf 53328528744465)) (node (lf 963883583311200390) (lf 963864884029063212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307497681093) (lf 1008923972731666518) (lf 130307497681093) (lf 130307497681093)) (node (lf 3424599) (lf 765696601867108360) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 855774093314916360) (lf 1106053)) (node (lf 1335331) (lf 119852807651352) (lf 7305703376888051138596) (lf 1335331)) (node (lf 565257) (lf 94565114003500) (lf 565257) (lf 565257)) (node (lf 1108016365720846534) (lf 8486529217773582450784) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017453136398098442) (lf 864776899690758172) (lf 7305577262904345001996) (lf 81000834017453136398098442)) (node (lf 11544125578) (lf 8456585240) (lf 999906875724660804) (lf 11544125578)) (node (lf 6510223437) (lf 1080980466318344244) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107185) (lf 1130507970007253012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190542357) (lf 125351036878859) (lf 693635711844433940) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 963856090620674076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 8486511180285328752694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884026638398) (lf 1130496976098770982) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143888187405) (lf 1117010364392734806) (lf 972878684648833046) (lf 18143888187405)) (node (lf 106115691389089) (lf 1026926274868150312) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364418639) (lf 8486484164185122619456) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522861) (lf 1130534362850115672) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1071947978161569800) (lf 1089541)) (node (lf 55528894308389) (lf 125351036928024) (lf 1071957877524906022) (lf 55528894308389)) (node (lf 113813212455107) (lf 8412679162496524402732) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121098341) (lf 136347898544234) (lf 8121098341) (lf 8121098341))) (node (node (lf 647185) (lf 100064618266664) (lf 828747003226963980) (lf 647185)) (node (lf 130303739076749) (lf 774704901304713244) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 119855223881780) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 1130511268676403222) (lf 2056439) (lf 2056439))) (node (node (lf 47832447000599) (lf 963870384875814966) (lf 7231862348601457147924) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 94561490010152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 105560230330426) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 138000118448170) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 126453166194790) (lf 7010483408616565243930) (lf 2214846491)) (node (lf 14161600707) (lf 1008926169741606952) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 8412679180088710447180) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3350935) (lf 693635708220506120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 882795696851353733) (lf 85763786211339) (lf 118759604551688) (lf 882795696851353733)) (node (lf 56628540203047) (lf 112158642372632) (lf 7305766433879904206896) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 1080963973643681844) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 138001863180296) (lf 16175177957) (lf 16175177957))) (node (node (lf 927828394321723526) (lf 9329000488) (lf 6125057699778824273932) (lf 927828394321723526)) (node (lf 1450033) (lf 85769020932124) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 1117024657037197364) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 1130514567479771162) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233367) (lf 126450682773515) (lf 855765298430066708) (lf 48930482233367)) (node (lf 483357) (lf 105557411659816) (lf 483357) (lf 483357)) (node (lf 1558297154224275530) (lf 1035945568885194810) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 138003206307928) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 85765396856856) (lf 7231862355198526914592) (lf 14966579355)) (node (lf 125908377182341) (lf 1117019159478976552) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709823844512) (lf 8412697198885266473044) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391821) (lf 765694402843820040) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106507) (lf 117656804573208) (lf 972886377069330440) (lf 106507)) (node (lf 3288670247) (lf 1008926169741606936) (lf 111063023091786) (lf 3288670247)) (node (lf 7449747535) (lf 1026926274868150324) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 1130500272888872972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 8191246158425383026700) (lf 1204243)) (node (lf 132503030833297) (lf 1116978477548388380) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 8486367065097252634678) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 137999447359520) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590957989897477251082) (lf 1026932871938015243) (lf 7305631311597431685142) (lf 85232590957989897477251082)) (node (lf 69823216705567) (lf 1026920777309929512) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 123153758814266) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 1130522266879852612) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919820304) (lf 125351036780568) (lf 909815091028377632) (lf 87046201075363972919820304)) (node (lf 8486466157489704943750) (lf 1035922479140732972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008066820260004) (lf 1035945570495938646) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440987) (lf 891797393312530440) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 90165322481672) (lf 1597573)) (node (lf 11208532131) (lf 7113965592) (lf 828755801064947750) (lf 11208532131)) (node (lf 729097) (lf 7896071249239915102252) (lf 729097) (lf 729097)) (node (lf 1108016365720617126) (lf 123153758896224) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479126669) (lf 981870486713761803) (lf 8191020978444014092300) (lf 112710479126669)) (node (lf 26941055131685) (lf 85765396955164) (lf 972886377069412422) (lf 26941055131685)) (node (lf 7584096337) (lf 1008923970718318644) (lf 7584096337) (lf 7584096337)) (node (lf 16175186096) (lf 1130525562193559572) (lf 16175186096) (lf 16175186096))) (node (node (lf 83418980732527781374738436) (lf 126453166161972) (lf 6272613642368306118676) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 9150593952646429409308) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 8855473083357955145782) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 1130512369261789222) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682651) (lf 1035947770123173978) (lf 7453367393773962166294) (lf 121506840682651)) (node (lf 106115624272032) (lf 105561572507688) (lf 106115624272032) (lf 106115624272032)) (node (lf 105785658223678075989245982) (lf 9150593972437638709312) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260721) (lf 693631310173929480) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 909820588183601160) (lf 4630585349)) (node (lf 125905692565667) (lf 136347495383064) (lf 8191246172719034187814) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 8855419034664868462636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8120999977) (lf 137998775795720) (lf 8120999977) (lf 8120999977))) (node (node (lf 385055) (lf 105562444922920) (lf 693631313797922828) (lf 385055)) (node (lf 1062944631225090188) (lf 7895981168451274506268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043744303020015894674) (lf 1117015860944044084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 1130522263792844822) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 1080963975456096310) (lf 747678907372978196) (lf 84023517546408279781031942)) (node (lf 12886417590) (lf 954857684640038952) (lf 12886417590) (lf 12886417590)) (node (lf 8120901657) (lf 981896874993221690) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 138001058758704) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 7969714100451206758426) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1080983764853276712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 8412697194487219961932) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 792714901499052040) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 94567060045848) (lf 891817184522125320) (lf 319495)) (node (lf 88859811120685952419553286) (lf 1026937269984591896) (lf 104465953325118) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 119852807700532) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 16442327048) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 94561490010123) (lf 7305658327697637818380) (lf 3288473613)) (node (lf 62125695672361) (lf 819740897981153308) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 918834384642457654) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 1130534358689366042) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233353) (lf 7114014731) (lf 7453376399873705295892) (lf 48930482233353)) (node (lf 434221) (lf 119852807651368) (lf 434221) (lf 434221)) (node (lf 122610379350219) (lf 1008926169741606970) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 1130512370872401982) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 1026906483658555416) (lf 7305658338692754096160) (lf 8191210140627843104918)) (node (lf 1026937276495052932) (lf 1117024657037197352) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023779) (lf 9150611997831264501844) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 891795194289242120) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155211) (lf 126452897726488) (lf 972888576092618760) (lf 1155211)) (node (lf 2751766537) (lf 1080983764853276696) (lf 130854232637520) (lf 2751766537)) (node (lf 6375989319) (lf 105561572507700) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 1130514566540247052) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10134659219) (lf 9328607284) (lf 828744804740546580) (lf 10134659219)) (node (lf 131953275011216) (lf 864776898818342940) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610110881943) (lf 8043699250522946633782) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905573990584) (lf 1130494776941264932) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 120407060603027) (lf 1008922873824018516) (lf 6493992586751244533782) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 112155286781992) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832738461) (lf 1080990361923141690) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 134703462613062) (lf 3162407) (lf 3162407))) (node (node (lf 123705863954589) (lf 94561892663320) (lf 828753601907441700) (lf 123705863954589)) (node (lf 4765294601) (lf 94566456131628) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 1008926170412744794) (lf 1892455) (lf 1892455)) (node (lf 3244383) (lf 747685501624123400) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p40299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e4c1c380d503ba07642238f991d863e3407e855502e94e4e05c936127231c0c9c7c2bd271b0b049a7c083269d028605c8703018a03241c382f301420af49c5c2c1269f088414d40a1817203241c382f31e960e3499d80cb018a0a7438080a101de110c7ca8efd0746399c7c6935d0642016c03e8f29058a09d49a753898e024b9422e8f851ef60fe47ca538782ea030c9c2c76b270721043a3472582ea1dac3b7871f0e4a1d1c3e780c3001610ba9c0c1cf07320e1a05cc0b91eb54dfe3b788270f9d4df63b981f4a6db03f402e936ca6f70e1c06b838d08de07cc06193510ee54de63809377810206129a4d349031e01fc74253758d861adc0318065066e4d0205ccc3901723d2c1ca9373870e4dc606482fa9873073c1cb838681734d7c79e80b9053e3c541508e85009a01fc16187011dfa4d74733936b031602ac064933b030a0c4c19183211dbe3b0c79480fd043a30e29b5c05b01d24d74161807b26d607740ec81d51f323b0c76f934502aa4dbe07e80c326db1d143a387490e361c7c39187730ed61d6c0fa81750b0a04ea9b5c2c300f60e2c1c3832306420e347618f2902aa4d929b4c1d526554d9e07f8144a6cb09d4074935d00be07cc3b987790e361c943a2879f01860bc424a8f94a69b017c12c877f0e361cc4072935d1872055400180729873017c0aa8275027209645a6c75d1157209c3c24753827201cc3ab883f0e6104764208752817322ac7ad83951e9602e408e8b4d048a3c541378f2911db0c841c548ab870e02e605c88ab187102e638088ed11d602e49af8f3d0d821adc06481dd03b207540e78f991d863b7c07e934d1f1a4b947c2851709da30ca9b1cefd072e3d6a61cc7010d821adc0ee81d903aa3e647618edf0aaa3e349728c391f094d861ca8f5a9873145c2768c38a6bf020c14b52cd810a4b3261ac7290f0d22ae38287010d821adc0ee81d903aa073c7cc8edf0b2216242aa8f8d25ca145c2e98c34823b1c0436086b716a22d0c08e88ab03ba07547cc8edf0b2215545a08f8d26474b9428b48ab91560e1a424c849103b210c40e48ab9eb60e345a58b3b115e0a5c79e8289115222b405c83951e961d569a78f94823b2d2c59d88af052e3cf4144828b115222ac4568701168602e438281d9049a3b7c0b6811d153a3bf40d781ad01fe1d5499183a326af0c8c0a2532383b203c41c580d706260cbc2378f291f2a096407593198f0e030c394874c8eab4c8c1c2424d8e024d5a05cd35d1dfa02e476f81bf1d86047608e8f5a848b091400e824c823b0c8c1cb838481734d7477e81b5017202d45a693190e0202040c281890336062c0ce801b005e03dc0838ea11d0a3b0c02080910e7a1cfc38f87230f361d549af82471e2a08dc08e81511ccd4d7e9ae8efd036a02fc05a8387071a0e641758f4aa6bb06d438081b703723b7c761935b81024d5a05ec0bf017a4d6610e8258a67f4c8c7614b4d969a4d0499f5357820e06229aac2eb26a7030c3cc9351907e1d129a7c70101da0bac3cc871b0e8a030c238847326854d3676f8efd26924d1403c87010aaa30f4607828902ea1dac38f874701864d2e0758f94a693062c0c6818f1d423a149a3c04b01554d16380847f08f64d0e7c292e51f194d06068838aa67f2d341c2838b03b2073c7618efd1cce05544f58f5b072a3d2c13a827b1e524cf699c8f14a67703241c55339843e099299bcf29266709d47334b4d9cce2d3499987030d7e1adc35785f70bea1bec02a832306423b0c794824304f200bc4f581511d421364095533587460e1a5a6d3350e06190c324869916994cd635f86b7169e18d462593250c314cce7cb84191f294cc603383ad264d4cbe00f932d8066090a995c701265302040c453278d821adc1f883f309161442992c3211eb54c8e1918f5aa6431a3406a838684571b442a186fc845308a411586caa63f131c3f386f50e5b1cb441e472f8e5e211298ec6d50e291cbe39788350de94c6e37083e709e14c66609835317e91be636686f8a62f1b5437a5315844a00d2989c7e3098d4c4636f8714a61f16fc986c7e110862022985c4a9098d4c262b8870c8fc720ec3f15307872a1a7a982c7df0fe7211c3f9530381e60bea3d6c2070bad1cae39587ad06314c0627892ff8fbe1fae42387eaa5fb0e8497dc2f901ad4be601780310bd10a561178294a5ef1b9429292f5826e13ca979c6bf0d624ad2978c6b90d62151c37c52ef907220ec40552ed8a3a4bae25384c4a5d3006c01883daa5cf040c09252e5810a12141da8446a5c703fc09252e1a5c2420c2019076a5c310642039074a5bf04940178248a5bb0bb496dc77f107e1e6296cc0cb01aa083296bc7c125ab209c3ae52d3819e034c01a422584460894365450f8dda143c033848507e14b46033848507dd4b3e0428e65259b121c22352cb80ce1be437386e907ed4b2632c866118894b1e34c92c5891e035a961c105097d4b062bb8468a57f1ae43628510a57b11c425142158aee11b2107c2150192083a95dc6610e191bfe36686fea5731adc2888d588a2b145435d850ea56f39742aa8e648b63019c1d683f08b5f16c406a85ae8d671b0435992b58afe1c32409c84310254ace2bb870ca5631c4c41a92af908e2112956c10f03054aae25884b3006919b6335866d01854aa62c284ab0aad370e24c849f1b85) (ReplayFast.packedGroup 6 0x7540198217043e06bc2238b9b0e3e3ba47668e771e063cac7a48f45031e15541518ac08e3f01749928c3d0e3e0a7c1508e70987b01747878c3d272d4c9638281af0e0239d47808ecb1dce3cd479d82a5031e15545604b9b83b203349af939f1d591c960328725043e4c9405c93a5036a07740ec81d5039e0e8c1c2831317354f069e280c2a77f4efc0614da590661d6a5cfcdad1b5219d46d24b9b80fe4e649e08f3e97332e645cf866917354f163ad93c390661d229e0d3af27533acc728805d059203947768ecf2752055407e93bf8e964b5409c53b9850239429d2d3350e4a01fc9cc806501720e1c1c580d7071a0e8c197934d274a0a749d793b91e7e0b242378eb300ba4efc07293a181861d1438d879927420bba9dfc05d08de4ef616493a71cc2030c34993bb8e9a0bbc394c7290f414ee675981bf1d9d4ede9da8edd038e3a8a9dac1bf03863b029d9c2c90e020bac9aa879900120174030871b1d5a3ae43c592e5051e4ec63268ebaa75f01e403d8ecaa74f03b40728e60a74b087c02682428e4b01fc9cc806501721c941c3838b071a0c8419793350746035c9a693a5274e3cb47598f3f1d9e0b3c0df807908de01749aa80ed1ea54e9e79f93a71e0d4eb603f81a3268d4e9e14f8f2c91d720fc3ab47258e4a1c0c03f93990576019405c80c9036a07740ec81d5039e23ac03d82cf275a4e9c132832127454eb67818ea91d8e3b8c78980e909064eb49b781551c8d4eb603f818b031a02ac0258e8ca74f02e403f93990e4a23ac167807b039e07640ee81b5274e3ba47578f4909064d44726536f80ba4dba9a8c05d007a038c0aa807301864d4439853a7817201fc9cc872511d6073c0ec81dd036a019414f9325274e4eae07480ed1ded4e9e167807b274e1e6438d874527533acc7ac805d0906030a9d3c2cf05da4e863498f52a6ff0194992c32104c923ae032826506423cb2392c70300fe4e6415d80b90e020074017803326d223ac9d280c901aa06d40ee81cf015e02ac223844903161c940ec93248e4b00bc9b482170e064e6415d807b059e4e8402e8725187a3b347a48f4501fa120c2aa864d08664dfc0ba476f904e1dba61ec27b053e397438fc2cf00f61c0423e864d187a0a3c3c6871f0e8e030c0748ec50aaa3bea392cf031d8e3b8c7898f0f01fa03a439253a587160c8478393a39e7e09ec72853a18e064e6415d939f07160c841978eb2a73f00bc9b480330e0203540ee81d9088e3abc7548ea31d763b0414f864d0aaa30f2992d3251d5923ae381807f27320aec05c88eb0642098c9c3939f273a3cb299ac0c901de4cd29cfc70317a62f74337869d17b53c2e7858e4707fe3c329cec287172219d45c4538796962d4433a8b4891d700bc9b48033003a1c0c03f939905761c041c2933b07160e3405780ab01aa06d40ee81d9039e11240c58447270e3abc7568ea51d823aa47518ebb059201ec07484830aaa0a7c4759354a70f1c0c15d805d264a4e1c9cbc2cf00f63d147878ef51f160a7c074848326a94e1e3268b4b06aa2e2a992cee71e563b2c79d8f3501d20b2403c80fd0e4b120c2aa872481731c0c05c938700fe4c94050939727370aec9ccc22705354e5e05093611eb54dae2ff83e8a6c70e340f95361872a4d76190838481434c9478a8f29014209c473340a1a64a3c54794821900be02e414e80a1016a02fc0da935d1dfa4e047a5838b070e4d2e189838d27254cde96d82ea81434c9478a8f290432017c9c3807f014202e499b8f4b05563cf403d82cb26964d841c5838706260e5412c878310664dd43a480d708de030a9b0c0b9270e0aac79e82cb00f6017c0ee8f99268a030c3a487230f064d641899360a6974cdc7a5938126963bf29b0d36107094cde9928f151e5208649c3807f01720a7438182d705760a6c01793691dbe01e499b933301d23bf461c8f5aa66f4e1c03f829b004a0284237934501ae07747cc5333858a017c06193550e920e3439183850f060c4c12c5325a70e02e414e82af05623cf47a5807b05864cdc0da81dd03b2073c7cc8ec31dfa4d1402e80e901861d243918783264a3ca4999935526b24cfe1c6831307094cde9c380b905623d2c1578f3d058601ec14e936303164de476f9337267e0e2c1c3832f071a3b0c02e81bf0ea94cfe9b1818b01423d6c99f8efd072e082a99fd38701720ac47a58e67055e3cf4794805f266e0b0c03d829d26ba4cfc1c2838d0ea94cde9c380b905623d2c99b932580ca087c9928264a6c70e1c9b59362a69b06749bc533fa70e02e41588f4b04ea0abc79e821d05860c4c9a6933ea7270bac96d8258a6d707849c380b905623d2c1578f3d070e0e8c9b58e66a70f4e1c0669396a70f3a1405c939127023bf406e80770e0a4e4c79e9387272e03440ee81d903aa3e647618edf035e063c9cc81551ccd4e6607e805d268a4d749b680c305963ca4132831302721d5c3ac871b0e3e1dcc3b581f502ea05cc2c48289165d4e5e05c939727214e1e05c9391270e4e5e9b08386a70f3a1405c939127023bf401793691dbe063c9c98f3d0e060afc10f8f290596017c01980dd26ba01dc38080d503ba07642238f991d863e349a280fd0aaa4e1a9cac8410ed54e4e74280b927224e0477e80dd26ba01dc14e870105520a6c78a802f0066010c9b48edf031e024439d871b0ed2)) (q (ReplayFast.packedGroup 6 0x2ae605e82d727762d2c99b8c39281a4fe49af93af0e024d041c2838b071a03540ee86890d1e2ae47558f17280a3c9c02e82c317364d5e23f847b28152ae6132801d15714d1e2c88ec0a66f07549b4838b005e006c1908e4904864c9613d8efea5bb04049b44b4b96760d4c59b4ab984fa0a047248e47043e090a4fdc353157105ee06480cd268d02f605e89fb18724d7c38293ab02f6006c9b493af26664b745a58275282e390c71f804d00a206bc71d8e3d032e053c4ea417b82f64c94999c06303b24d5a992d35f02f64da49d789fb18724eac05e92dd04ee2d2a96ece4b1dce3ab413a815513d52d2e162805f043a4ccc237868d0d1217fc34792dd279105ee4fd8c39275602f4162824f00be4d7c380802f005200c4a0080c901aa07743468689088e17fc347817b03aa02ac9d78243282e4c943808b4316964d4c21593de82f700a4018870101aa111c01782c5049e017c0bd93af0486505c5a18b4b26a610ac99b5401806200a401789fb18724eac05e82c5049e017c9af8701070e0e34121941716862d2c456935508de10ac3468689088e17fc3479337a7be3cd205ecc39058a4d7c0da80b5187a0e2c1c3831306460e349fc932b005e006c1219417266e02f29fdcef503723aea9c3cc1706a62fe24fdc9fb04ee2d2a4fdc71b036a02e4162824f00be4d7c38086bf0d6e30e461e864d270e4fe4995802f0036090ca0b89faa7f34fec75181b71d494e1e38d81b5280130f60da8ee7036e06e4765824d1d5927ee9c38b510bfe188433492e527bd1c6e16b871a93f30a3c06193830f191e2e41f878a90bb50549fc8e748e474b947c3471ba84202e49dd940d0e3630f405c93bb281a508438d80e90e46392c03d827727391c8e041829705360a749c882af005e085ca0b9369266601e4720471b81d209d438d8083053600bc01993690e46508c03c885d02aa3a8a391c70108de11dc23e84471f0d1c6e13a87230e3611dc23e848127fa3aec0aa89fb0cf227e2a12c7011e6a4b94799472380f621740aa8eac8e3709d4074805f0592030c3a287490e361c8c3988783273a3ab40aa807313f627e4002867504b54e7602f82c901861d2439187830e8a1c6c3cc821d27924d6499985ff06264e741c28bdd071a19bc1785421a776017c05c82c90e3e1c0435f86b718724eac721827528423bd497286211de6120430388d317a62f64a1186691dce4e749a9542180be0b2403e847d01861d143a4871b0e461e643c194211dce508e041829705360a7410b9332a843017c164864d26b24f245ee83130cde0e141c682f0a83f08743038260a83b20cc3c1541b9d5a3a44725941982a204e206fc0e501be38eaa0bc26f04ea391aa0ac2a505423c02a09c777282320cc39a540f8e0239749728e5aa7ef017c13a93f6a7774eeca06c1d928030c8c1c553bb8e3e4eeca028eab280206e4a0653bb80ea01e403d8ec91e2e07549dd5401a81e1c7c755805d0172502416480c30e8a1d2438d87230ee61d6ca088f172802503661c8ee4a8035034a00805d0e0204e409d831309ca0e141c681f90b7216bc79384ed0b0a163c78f8e1125ca1934790541181060a6c1108eff04f63922a07c71f1d5602e4a0482c9281e3c5c041829b27ea00bc1108ee526d23bfc0dc8ec900f24d44724540f8e3e3aaca00805d01725024164807b050630e477280e90372030c3a2871b0ee6503c189838526760e3447993b31ce60a7414f807f1dfe01340558e49031605540f9540f80ba01ec0dc940901861d24391875b027250360aa8e48a8173c849728f1ea81311dc791540780ba030c9e2813ea80b0394724540181ee03f4a00540381da030aa00d3691d914ffe06a838aa7fb1c046d1d2e51f012e7e6d18b9f0cde36aa9fdc1b9037e3b129fcc29f1ce14fde01d8072a7eb1b0c35b81cf18720cdc1c553f39e42181c7be53f190821cf29a9d35305d94fbe1899358a7db3e049d18f92a7d7013405553e980f6017c10e93c9051e4f9e3c093e590821e329e1d3c30f054f8e10383a2a7c3017c9e453a389164e8a9efcf211cba4f2407292dca7bb06dc0c780c301264f6e3a2883f0e754f666c186691af94f5e3808e0d1afe05b459453d588fa12047be53d38e92030a9e8c8330f7d4f360ec824d070e0e2c1c6831305e21e6438d87450efe030c12f93cca79f017c0308f1ea79b05bc76453cb842e0a6a9e4c21d04b54f1e36186b7066e0e8c1c253bd875613b41f453a38e024e8a9ddd32b275300bc14d53a5a69a3ba29d1c50b0b6d4e86380847d09024e7e7a292e51e850936040824c91e701ec15080df27651c969728f828e3f1c949c8935f01721c7c4798f2c95831d6c09c48f381721c9438f807b158223cc1d18385070e0c4c19781b503ba07549d453979daa4b9476b48f3958202e4392871f2722073c1c3838b065e23cc73c4f3f97b60a1c5c64c4d80e6000c09c4b9ba776030a479ceb305420b3c03d8065173606fc4794c43a77a30f623b8e6091e7017406f82a1071a0b3c03d88f3187a035c23793a0987b1c0c38080cb04121a747a985b30d263d646268c3f0b12310a479c08511e619347a84b9b871a3b3c9959379003600bc0c582431e0e037c02193a301220bac39e88410f352b0605c87251e7e1c7e9c8935f00ca1c14380832118720e141c58265071a033406a81b503ba) (q (ReplayFast.packedGroup 6 0x1c1438086c30d6e0cd496e81d5030a06cc0438a1f16972d2c7438a8582b63a92521ca63017a50dc5428a3b06a2290a542c24d01021abc38086c30d7e1adc38187f5062e0a0498f815b02aa3a1ca1f8a851d5d4c7e12687f5062e020435787010d861afc35b87031dd23a940a88e8b25ba2a169d6810106760624064939905f60afc10f8051049204ac26c85f494c739045318ecd050250da531ce4114c650c453180bd0d861adc5428ea3066a0e6c7628155143d2c2e17a8242950b50dc58580bd064e3b3a531d43700e2298c1c381d903ba3b747678a85068d298e5318ed0a5731e4c77cc8030e8535c67638d4d81e20ac417d4af386a62bca66ac07f01e20ac49f54c95a7023b32585c2791d91298e54b8a3b06d6290a50fca3b06a6287a4f1c9e3143e325408b8ad693c7278c08a81191615278e531811b13c532c612680d503ae1a24760870f1d852576413874a8feb1fd4752815f1c7d1fd60ac81571c850c5e75f8ef902aa398a05ec3170fea0c5c05e837319a90c5e3808d891aca257418b8cb11d46353407f8145039a076c76e858919a635c26a6c31719623a8c05e8d2328661c1435787010d823a249a38edd03b64ae46b885af09fe137476d8d4d0a6228ea95cc95d263e353495c814aa63f1c149cd81ad263d4e6e103931fa63e28ea9a3ccb11d121c046b28d89017a348ca1985830b2216246ac8d7119a628ec95c82071a9a4c7e08b8af2a5731c1435786c12869334e38285d299630c5c4b08d89017a348ca1983650e0209346588af3030a061c06480d503ae072c00d81011d820e847528e870e1e065c7618e6b0d120bd40554cb1849a0c5c3808d651b121c14658810103364cac0eb8ec10b12174c6b84cb1862e093438286af0d8232c426e8cd3068650f2669c7011aca36242a185471ab216bc9a34cb19a9a093418b8e8718ce046451d4537895214dc98f472d8e5a1f9a18bcce9147602f418a895d1a4650cc1b29437062e3b3c7648cb107363b341328e41043e331613d8ec699633314762431799d228ec09b8d59025e25843808d651b121b0418b8101030e4cac0cd81d7073e4ae41a185451ae201c42c48e64862f0c5c51d8e8f19623a2c0aa8e3c996325744b08701039606240178264862f319c6748a3b026e356438286af0d82044c0a881191a9a13742a183431ca102f6a1b8317017a510c7688f4d025e334c74b8a3b067e053c658839b1ddd334e3808d651b121b04080932b03ae3d9c2c885891ab24ae46b88545068532c663387031e820e8465881cb269a3c241608233182d02f618b8c6712ba2584a1b8385017a502c3828ecf1d120e5c0d68af3022a28ea05ec70325ba3b3c62a8ecd19a63b1c119826f017a4e6c7644cd3a5ba31547669339288e3b22652c7050192072c65282fa98ab0e541c24317862e1fd61a98c54862f0d443fa831719a63d32a24c1cf27024da49a6802f00364e441214cd3871607547674317862e334c1c5544784ea3902669c317072e07540ec81dd1d8a3a8c76e8343150a33160aa8e40862f0c5ca218ed119623d041cd8eef197633141a14cbb81021c040c48cbb0309331609781d71ece2a140aa8e5299771c14017801b020232941214cb181021c0438182d70742072c0c4934d005e006c121829b0579329615881b2909f4eec78c431786a20c5c3fac35318f11ebe42187f4862f0d4c66a8cc519a61b7c18494370f5e0c5c13b82731e0e3c241ca8f028f5f1c0465886df0e0a1ebc3dc884f0e2a0d5c2c185910b122b5c6528cbb040e15142e84cc5a86e0d4c35786bf0e0618fc2fb8cc499ab0d4c66a4a858b061c0435b86c1152e29f42c48591150a29c42a28510a5df4bbc37a4839907620e2a22c74d0185510e768824d1d6951069c09390a87f3a8c96e8e86a87b3acca1dc24d1d9d50e63f8881110991f8642187e0a86f2e2c1a98b66a85f0a6c7974d23871a348ca178d889b0b1a4c6c254358a821372a19cd231a6d50c61ca8ece9a47348c1b383731b55348e691836b19f150be1b78ce8a85b081c1d0542b8d1e1a12a14c6dd0b1e1c52a13d3fd1ec150867b0847d1ed150560408296a81707541c5424d83a609329d6c0810e024eb29e6c0810e0200e401d8e7b1d2e4eb608081a1030d39a607793ac969705540a88e8b269a39a2422c847108a4c72172c2e51695307e765864d1dad0b9616b82e50e3e02f49e642e5817a307c17293cd9e3609d472853b9a56e3902454c49d08523e1a172d35f05ca1adc361838b017a307c19b824d275e4d0416b838707460e349ba870116a22cec5a188af11524ee4346868901ae17fc34780d9040608249e68a9d0b66164c0b68edca77311bc244848f0b2a4d540768f931f0e155476c459582de165476e4c1f85ca0e2c05e937526be0cbc60f86850d1a099c347846f091e00bc9b493af276e0e2c1978387071a3acc02e8f2d1ea60b0c0768b9a983f0b5c30994052772307aa02c703091e50063508688983f1c045a18b510d6e1b0428b940116810b9605e935f05ae1c0435b86c101aa06d40ea81d903ba073c34693af07464f1c30983850a2e0c4c60f8f4f1eb20b945a88b430b222d02172c47f05b20b947598ecf09da308607e9406983f1c046148c21183e50062c88f58a6830b0c1628f16a66f123c2d94ab98756005205ec0bd16962ae419082811c91) (ReplayFast.packedGroup 6 0x1fd4a438ca5018639ac3a287470e9200e441f884110661cec38e8783126a09c475494591d5a08742138261030e17fc0c5868d01223b0c143870f19dd24d6066935904b24f2c75647f5849a07540068eb505a2072c75280e301761b0c35b824f0676059c18b805b07423abc13a8393126a32c2006c1cb001a1fd4a47c0e327563ba23fac00d017609340ea86c30d6e093c19d8167062e072c0eb81b501aa016c3fa827504e23d047a48ee91e0651ec413875d0ef25244a4a8e868feb02ec0e581d7049a06d402d948f05a21d4c54281551d163bec9d68e6f00ee527c3fa8786a93f03349ac8259292f4f2c773475380b63134401878704b2003c0028752801b02ec0e581d7036a033402d8279291e0b44a4b800d1df6055462688030f0e4d6412c949da7963cea626c05b0e721d7c626549784f2523c16880bb039606d402d80e301b639bc9d694691d163b9c0a880f926b22d3409c400d84f2523c16880bb036a035402d9497104e1d2c3c2825904be00342ff80c30d1a526e2419344a92f02eca4b949129354f0e9e1825ea937072ca4cc41d1ded525e13c80bb049a075436186b7049e0cec3808b74a91f02ec12681d50d861adc127833b0396075c0da80cd00b61c049e68eef1ece038c0aa80730e621cd439b883f1066209c3ab8777292204e409e8d1501ee163ca4754958e0234541b58ce2a9273bd49728ef2a9231de43ae81b5019a016c3808155027204f407b8585291f061c0c581f4a91b030c1be874b104e1ecaa45cee728b23b8aa44c0e32907039c77b4e87836a033402d870102aa04e40f980f7290502ee743827901753a1e0b3831703960754126805b1d4a3ad407182d11d0e0e849b18275072632c44a1837312e532c612681cb1d4a075475a839303ae3b04a4081b501864d543a2829d107e50543cc8ead05e20a1c3478cb11a793a1e12681d71d8252040ea8eb505a2072c75280e3036a0354066805b0e02521c0618745107e1cec6528e6b007252245428e870202061c0c580930892110c75d844d1d7952261268ca51cd600e40eb8ec12902075475a82d103963a9407181b500b6521c061874710821c743a2883f0ee61cc439d8167062e0324066870100e609442138187031607cc048838d053a0bea213c24d03963a9406a80cd0e0200c407b8101088e00547438ebb084e065c0494ca5849a075c760948103aa3ad416881cb1d4a038c0da805b290e030c3a2883f0ee61cc49d68e870076056c03982711d52329466a548780f601dc7569485a8d239aaa40c70108f611fc75d92e51d7102ee0e581d5019a016c3808315279a3bbc071815500e61cc4399883f10821d143ab873d290202ec16282cb1e823cbca0a946905360a7473d802f0122520e0c58186a90307540e58eef02aa038c0eb8f67036a016c38094811d2e03e409d84ed1ebe4b947b0807d08f6030aa40c1d503963bbc07181d71ece06d402d93ad1cf601dc061947f88f611d423f9426a6c73d0418a8eae994b062c0e5824d036a3aa47529363194951f60da80c90e060afc771936305f551ee165821d00f61d2c3c280c304c217fc33b868d268a3e62a3cc0fd037e01ec1a7831502e6513c6d2876ca8ef348c69b5383802a030c9c1871ca69f200c3c94f039e064d3c795547586463152a38d4711dbd51661109458a8e7018c0ed84ff028d51c61a78f3ca8df111c7a247b5838201e43da546d84420af2a35c0ff266551a603f82ab052d1ed61bc81730f6a200c3b853dba7b6030aa33c04d055e088412154659082518e3a380c2a70b0d3c061938502e55186795834f1e81517e0419398a8bb03c417d545b8316063c66a8e78a8b3020c1548298950b0544542545786420e829bfc21f26fd51561a781729d2b054474a545381c6036c7748ee319aa39baa28d4110e7d513e07e8138a89b0d3c1464559895616142ac544b8b0a386aa1bc0f3286d511e0329338a87f07541c3543783964cac011802f049a020436186b7270250fc19d4a438952131250fc07b05190c5e05e8a63143e290ca1b8317049a020436186b70e06072c995934d0046510419a833b27320af4079839b287f0c0c06b8267263f1a0438186989487287c5318081062e072c995934d005e290a50fca1f062d061604087050e020bec06480f1030a3a3699581010365287e531824d263e50fc75480810e02072c0c2819b1d1a054450f543f94c602f49cd8243286f093436186b7005e087c9b4833aa86b05740ac8e86a737020438287010036014402681870312072c0d9531fa63e0c5a4e4c9c918cd4c7ea1b931f04664e1e1aa8c66a63f298c040823103964d34995802f270e290e381829b057d27261a88c78862f016c531824d010202f418994370e021b0c35b8a43071a4c7c19e939b036a07540eb833b2732287c03583171c222724a1a815b02aa3a1ca218ec11d5a0404166818706fa062c3da88030e9a1dec061858703ed50d602d8eef1df63b9c166837d0f6a1fd6401874d018611d423d847f27fa3bd218bc24d0fea0c5c0ea81d701aa1adc360943f1dde3bec38794351df950fe12687f5062e07540eb80d50d6e1b040aa94431d821c3c761943599a61a3430985170a9d4e6e5318b4b143d4d1e02d80e3037207cc09c8da50eed2d2e0408701030a1c1499581010366021c1268b4aa63f298c1268081017a)))) (q (q (ReplayFast.packedGroup 6 0x1e407180d50192087416580c304c217fc17d868d053a0a3c146947b0cee0d3c0ee8f688f7705540da805b0f76513c3ab875d107e209c398878504f22a1209ec1b501aa3c0c10e82cb018609849d085ff0d1a3d2a05dc38d03c2003438281af01761eec03c870503c200340d7805b02aa06d43dd944f0eae20fc398875d104e1e14542827104ea1d6c419876d01fa062c09e817502e615546588f031e920a0c0ee9460996351a46a68f131e020774a3c8f08950b055407181b501aa016c3a98073058a0b2c1698005007a3c0c12e94690bfe1a3479e47bb82aa038c00681b50f761d4c16282cb1d9a51a476547bb801a09d41388cb0827b062c0aa80e3001a06d402d87010f76209c3ae8779289e04f40fa8ed709ca16e497285af1daa13b476e47bb83c205540718737150a1eea658cd711d992a163c2874b0e0a078400681af01c606d406a80cd00b61c0401f8a8525ca110c22e80a91eda3dcc14b84731e620b2c0614a85807a00147878cb104ea2a12658c15501c606d406a805b0ea6097416882d30bfe3d8434680a08f771c1400681af035a016c039827504e21eec7878a859a9a3d123ddc04b01aa033438092e50886111c22e8f0b01524cb205dc00d03160554071812f036a016c3808ec900f203f4a27875d0eb6209c419874b0eda05cc0ba80bb1e424b9478f8369880a3c8a05dc079036a1b0c35b85551e4e077419d8f1d1a460da421580c2801b529c05d81cb03ae093406a945f0f762634658800c931b1c1438086b70d8201ec03e8ee71e6a509497284ed0a2e174c79b85bd131900363dd945f001a02ec0e581d703aa09340da805b150a3cbc77380e302aa37bc06187491d0e20cc0018ac09bdf517c77380d50e0a1adc36082d51e7a1a3430985d31e6e145c79985bd09da37bc1ba8d549d0f02ec0e5945f1dce055407181d51e5e1eec00681b50192033402d87010e8a1d2441f88330e761dcc3ad81391d0e03dc1c68393030e3cac0c582fb29220a740484a858176072c0ea824d036a033402d8701296e51f454281551dde52e474582cd0072040406181870e8a062c41f873b01220a7415194b51dc551f6a5b800d017607540da805b28fa000c9e68139059a4f02a3ed4b70f76003405d81d5036a035406880cd00b61c04a3e8187005e00c407b844702721d74413874b0f82030c16682cf04ce3d847b485ff0c264ef47af547d839651f4a4781d528fa52f40c587bb001a02ec0b38317039606d402d80c30e8a1d243a59491107e20cc41394ad0ee61d6c3d982a1050e04f47748f4103ea163c1bf54bd859a0b0c7a0547d83161eec05d8167062e072c0eb81d5049a06d406a805b0e0a1adc360947d296e524406182cd059e0a247778f690d1a184c2e98f630a2e3d7ca5dc5bd09da3552a48c00d0176072c0da805b0e021d143a4874b107e20cc41387730eb604e409e80f92972524474381f50b1e0d446b554b99cde4eb474554b783965222a3ec18b28be059c18b81cb036a016c04380db295a0a7414282a301861d1441f877328fa52d610f939b048552b606d87bb001a02ec0ea81b501aa034402d80910e7e1cf441988410eb61d1c09e80c309ca13b416682cf1ebe3da430983f48f77517c00680bb0396075c0ea81b50192033402d87011ece3bec79d80e302aa01ec16687bb01861d143a4883f10661cec3b9875b1d0e04e41c6839301ee000c07c8f49030e3a7c17d818b275a0a740488e828f77075c38094b11f164b947c184731f25003605d800d0396075c0ea81b501aa033438083130f763c9c7b38efb28be3cec03d82cd194a3c4ca569351296252ce7c592e51ef3111c7c183af07fe3de2a58c0d508f211f47c18f99295f184c34654ad8f76075c189800d1e4e329413f8f12a95719347c547bb8f76529aa54c27b26a9529e00694a5883a3c8aa43c039007639cc9d68e8ea6af1c049ab47bb81aa1eec658c48308ea11fc9a287f58d1a184c7c047bb8176072c0ea805b0fea1eec41f8731196200f4a4394a51ddd521e658803d0fea1eec41f873128be02ec0e5805b290e3b9ca52c0e302aa528e13f8072a9430b5479e54878fea1efc4198749039606d402d807b059a52240614cb18fea1efc41987490626072c0ea81b500b632949b58f091dc601ec16680e301851fd618980d10fea32c499c93cb81aa03343808f0f25ca111c1d78f0aa6d7517c6528f0099631fd4658426d81aa034406687011ec24b942238f5f00660e94276936b04d932c6a2f83130176072c0ea81b501aa0344066870104ca00cc2238ef51ec23cd403d82cd19611fd6a2f83130176059c18b81cb03aa06d403e87f50c9a3cbc77382d5194a4cf67808cb184fe4d42652c0d126711fd618980bb01a2016c3fa8ca5196217fc9de8eb70c264ce47864eb78626034499e4cb181aa0344136868d043e3c52652c07d28be02ec0e581d5036a0354658868d00fa517c02d85ff277a184c7af8ef3194a3cca658cf691dfa3cf4652c2cd26a11fd6068805b04ca09ac10f85ff277a109c13f8f14884f184c13f8f0c817700340b38317049a3aaca2f8ead049e3aec32680bb1d85093e06a80cd0e024b942238eb9075e0ffc75b40bb81aa1a34309840b1d7100360b383170396075c0ea824d036a0354066805b0e021b0c35b824f067602ec0068ea51d6a3b0407182d12902) (q (ReplayFast.packedGroup 6 0x4bc36186b706ca0c5419d82790e691d0603c82d1019a016c1a7816d1e760a6c14b9469042e0a74741825901b600e40488ef90f0d1cd65bd836b16dd164e18a82d10b251c6614e828c8b2707442c986719de6101477b459383a201e40da805b0e024b9477a842b1dee039c061874910661d6c3c1944f00e2527a1b8cedd03a23b1212ec41d1db1094e07e8079036a33bc2c98591280e01b45134003800204bc00680d5019a1c0436186b70d823b2477293f503a20cec78e8f27000602ec2aa8f2125ca111c78f8517006613b414d8f17069e33841b78d5c81771c04a4a836706de35aa001c0011dca07447939357025e4fd478e86c30d6e0cec0068ec900f206d406a80cd00b61c040018f290d121a3c05d8f1705360a5c019829d088e3c842aa825105ea3c6407282c7173509463808cf31b3a0dcc69740bb80023b940e88f27025e4fd478e800d1d921c0435b86c1069e02ec69e8d2f0aaa164479093231a5902ee09780011dca4fd478e82cd01aa000c79486890d1e0744793935703fa02ec78c813d87363c6a05dc00d1d9201e40da80c9019a016c0728b9b053a0a8414f8e7327d63bfa001c0011dca0744793812f27ea3c7436186b70676003476487010d821c3c0018f17069e33bc6b5855514823c8409b92e50a2e3572001c0011dca0744793812f27ea3c7438782d526ae00347648079036a0354066805b0e020a6c14b803304420a742238eff1e4215546ce8f1b07363c6407294a8800302ec1b88001000604f41898c551e3504f605d837100020774793800d1d92055407181b500b6513c3ab883f0ee607e42de8f2280070dc405d800103c204bc06a87031e324f1ca0093ba800307740aa80e3001a06d406a80cd00b61c0409e825d1cf21c643bb87791066209c39087350eb61e0c3a5879f000201cc13a825304a23b347a4807901fa030c00a847b074a51ba000c15501c606d402d8001000604ec338827504a63d2406184ed08ea11ec9fe8f448ce313940aa80d501a2016c3388f031e920b2c9e484ed0bfe0fd47a1467180720014000803701c606d406a805b058a3a2417880c304b6062c34786710d124d9238cc25d03ba055407181b500b607e40f9818b0e321d5c3ae883f104e1cc43cc874b0f0a1e8403980370002001401c87411d1306d406a80c9019a0b1417582f10186096c14e868f0ce202ac3448e848f43077413a87419e9216f47a34719836a038c0aa81f904ba0774006805b0e021c6413a8ecd1e9203f409d85850b1e2a0238cc1b501c605540f9818b03f239e412e81dd001a016c744807901fa1d0409d87a10e32200c7a4874d058a030c2498f929d133b1c76e8719027603dc07c8e8900a2049273cc25d02aa038c00681b5019a016c1388a850e621cd441f88330eae1ddc3ce81f903e61d0476682c505d60a7414f82971d951d060c581dd036a03f40c6818f02761c647a48e831d3e0b14175829d02f51c6638085850b1e2f0212ec13d062607740aa80e3001a06d406a80d100b631547678f5900f203f412e8f07007a08645428731107e1c643ab801502760e9427284ed07de3d3a12ec00d1d9e01e40aa80e3036a016ca2c945b1e5a4db416580c308ea11ec23f93fd1ea104f600681b51bde04f47668ecf072a097209ec1b51bde0554071805b00f203f4a2793470eae1d740c5818f107e209c12e87310e961e14542813d072a1d02542c05b04e200f403947419cf2335478343719d1606d41b8874102aa038c1688a848e830dc40f0812f001a077c05d815501c606d402d8ec91e3a03f4a278741268e1d6c739818b031a20cc74787b102f650bc78b82cd1ebb0d3c1bc437183c204bc00681df1eba3b2478e819106e150be14e805b28d20abc78c8eff058e09ec01e82eb00e650443ce43718e8239cc0068ec90176055407181b5019a016c0f982d90ef20dc41a788271e2e1e7c14d829728d2088414e8f191dfe09ec1754741801a3b2403c80bb02aa038c0da80cd00b6063c0f982d90ef20d3c4138f170e820a5c14e803901210b6607e80790eda05ca05dc38d01760c4c1c282d91ebb0c547454f0b819a085c10e942e9d170784743c12f001a077c7b1840508363a1c7af84fb1ec93a1e06a80d1080a10447af8f5d075a0fba6b8cf5f080a3d8a3b6c7010eda1dac41988410eb61dd409d87bb83ea13942dc85ae85b30e3405d8313070a055478e836706de290205dc38d02aa038c097800d036a016c05d825d1d9201e4a2787570eba20fc413873b0e621d2c3dd80c305b23bfc01e94a285b3038c06480cd00b60b640398037007239cc66a80ab1e320abc9a042d9801a3b2403c838d01c6032416c8f1919aa0bec739829d189b00e46b847bb81aa1c0436186bf0d6e50249ab8f291e4e1a340ee833b1e3a5254691842b1e424b9430e425d82aa038c00681b51bde1eec766825d1d8e516476582cb150b09e43a9425d82aa038c00681b501aa016c13882190ea6313416988031dbe1e1c12e47bb836a37bc3dd815501c6016c03c944f0eae1d7441f88270e621d2c3c28a851cee04f401c827100e537be0aa80e304ea0b143a94a8580b605540da944f0eba209c3c28757107e1cc407180d5150a09e43a9807305a6001401e8cb104bb09742ff868c9ae3063c0484cb19e7a516478a4a8580b605540da944f0eba209c3c887850e96) (ReplayFast.packedGroup 6 0x16f49fe87438c0e3c8a3a0c4051ebd09760da870105ae1d0412e8f608e831c3c1a7839106f50b5e38082d71ddd19b63268d648b2f093c0e6948885af3bd41a7864d0aaa3592127c003000200340da80cd00b63a8c7558ec100f2094ca40824f1d5a0a6c01982211d5209c416b8ec305a6165c2c980e501b65214757459781aa03442ff860707e23ae216bc001001a3a8c0018ec1019a0354380824f1d5a0a6c01984471d76155475582211d5209c4a40825300f206d402d87050d1a17fc16b859305a23ad49fa8ea51d7a174c2de8bb68b274c6412d424f8002000c76094811d56094c0068ea300f206d406a805b0596093c761868d0bfe09e412d878710061d3406182d781ce3af2127c00100063b040068ea30e02093c75d825d8aaa01a6326834d1ac9000e00081db1d5609e400081db1d56094c0068ea300f2077475a82d103a23a9407186c30d6e0cec0da80d500b61c0435f80031a4602ec0348ec30d1a17fc12d861d1d7a1e1c97288031d761d3423880c280d3094c0068ea300f20b4407181b500b601a43c388030e9a030c215847709024ff475d406985a209641b3836f1721000e00081db1d56094c0068ea300f2077475a82d103a23a9407186c30d6e0cec0da80d500b61c04001825b0bfe09743468eaf1d86181c75c92e51d7611f406187450e8e20fc420873b0f1a01a4756834f0c9a0a4a12ec253001a3a8c03c8ea501c63ad40da805b05ae0e84a198b731d8619dc5cf4253819a085c10e829b1d59000e02d800103b6077475a800d1d463aac0e88ea501c6000c03c82d10d861adc19d81b501aa1e1c3bf8803107e1d343cc825326c60e8417894330d1e19b43448ec284a7076c00081d11d4a038c0068ea300f23aac0ee8eb505a206d402d878710061d34061878310661ec43c7874301aa1c0435f86b700d23ab410e834f06f60a4c33c8ec30d1a187475e92e508e23aea034c00d03b63a8c03c81d11d4a038c066829728d20a746268e6a800701e416881b501aa033438089350f0e1e0c40188330e9a1ec40618379069e3ab414d8033088e3aec2388ebc800306d402d86c30d6e04bc00080030f3e01a41b282d1062a0cec13c825d0eaa165c06d825303a2164ca4f8e6f0f0651a44198ee70f623d72129c31506ca04bc00681df0e8203f418a82d101aa033402d8253069e1c9c12f82590bfe085c10c868d05363c0c7808f3d1cea1c3c66a81fd19f91c9e0da87010f0e1e0c40188330ebe1ec409f837d0b1e164412882011a15165e18a827904ba03f403c82d106ca04bc00681b500b61e840ef87410e4e086412c87870f06200c419874d0ebe1ec4061813f0b2e0df23d0c1d129311e76380847d0902524a3a0c365001a077c7ac8f49073609443a08cdc8eab0004001879f00d20c5409786c30d6e0d9419d827904ba0b4402d82d701ca1e743aa85930f423e622c9c31504ba0d940e883a104a2164c67c47a180f20b443d08f3b069e2dba3d0c1b501aa0334380829b052e00cc14e844726aa11f47c5475580b60b4418a827901ca1e7412e8079001a06d406682530eaa1c3c241948c8eab1d54a38829d052d1e7606a868d0d1217fc347879d04bd0976006825c8e4f094c1a78f030e4e0e6c1288cfd02da162457081ff19e91c9e79694591e0d094e380825319c501a60018279001a01a476880011dde000c09786c30d6e0cec5bd87a10f3e1c9c7a688f319c23da406a868d0e021afc35b8b930c3933860068ed100f23c2c09781b500b61c041698483173e4d8c73c825b0f0e200c3a687c30186338406d8f611cf61554a348d991d1319347974e798e02181c7af8b93a5ca3d842aa8b92973f0b4c02d80e501861d143a4883f10661e643c182f104b61a3c33385ff173d23ce0068ed100f23c2c0da80c9019a016c0fe839b26c603941628b731ed2120c9aa829d052e3cbc479829f1cf64fac7844b73858a035434686890bfe1a3c12d879da5b60bc2034c12f00022dec3d0879f0006003406a93f51d8a09e4034879d058a0b2c1698ee91dce3bf49af82f50d111e760068ec500f206d406a80cd00b63bb41ca8ee901ca2dcc77e868d0d1217fc34782f10f3a20cc3c1825b2792525a679c29b1dcd2dce774848328464e74773479f800204bc006879f16f62dcc76893f51d892dee0e881dd1ddd2dce0018279025e00043cf87a1071a000c06a80cd0e0a1c0436186b70e0601a419d872716e60b1416593631e5e0a6ca3480331cf6111c7b184691ec211342aa8ba296e73c2c07e805b16f6096c3c388030f8633847b0855516e5338606a80cd0e024b942238f5f074a13b423f83e896f703542ff868d0c063da25b9c079036a1dc4455c35d02e91c9e78580fd00f206d402d87010e4e09643c388030e9a1d7c09f84ed1ebe4b947b0847b0186039c7b1472781aa033438287010e060b141658f411e5e0a6ca3480331cf6111c7b184691ec211345b9406981fa000c000812f00b61c14380870327ea0e1418988ab1dea155403482c505963ba477394691cde3bdc234844d174501a602d80fd11563bd42aa847b00f206d406a80d1293e1e1c401874d0e4e1d7c3b880c3289e04fc0ba93ab00d21394276818b1de6514c10c83ef074a0052455c1b501aa033438092e5088e3bcc01984ed053604fc773875d059622ac9ac47a19ece4fd477d479f8006))) (q (ReplayFast.packedGroup 6 0x3bd497284471de60ebc1ff8ef091570354066870129651e76380879d090612040e887248ce74b947c542e1a8be4ebc0da8b7b1dde3b447b381cd28fe3ad406180fd0e8e21043b5826d0aaa22aa136c1b528fe030c3a488330f7e1c047b0826d25ca0c4c7af824f89da501a11ec00101aa2e4c344871f19ea08f41c986911ed108f65c9800101aa1a2438f81e1074233d4170945f00060034381823d0ce63b7c79e824f0576087c000945f001a51c476f81b501a2016c1328f5b06260c9c1bc8ec30f62055407e8833158119ce006800128be4ebc0da805b0ce60a049aa423d801a0004a2f93af036a016c7688f690ce6030c11e93548ce719ac3398daa85c3035434482e105be33e45cc8f6899f30b7c1708b7d05be0b8406a8689001a0004a2f8b9928e133d60f0800101aa2e4c344871f0742517c006870119ea33e46d68d9b1a7236a41438f3d1d963cbc387817102da0dcc79d81db1d5a39e60aa934699f3517c1c982db1e7e3cba67ac00128be03545c986890e3e000c0f083a1001a06d402d8cf5275e2e6c6d68d391b5219e4a388f6899eb0e4c7b48cf508ee11f4240942699eb0e4c0068ed10002517c9d781b500b64d4c061823d84f61d24784823d1066329475a875b062633ce0aa944e99c34f547c284791f1931367b381db1d692e4e38186a08b2f1d14061424f87260d3c603423d9e123d341938ca4800752f41638f2e800352942cb80d5047a1a342ff824f039a000c006805b00023b7477d807901c609e45c98bb781aa1a3438086bf0d6e18747c992e508e23e2a5c9c1b501861d244198783019a164c9e4949c8003165c06a823d0d1a17fc12781cd001a06d4066805b0e0209e40008ec501c62e4c5cf829b0066085c223859300fa3b5a5cfd3af1d9608742c94b938e0211ec23f9396800309e42cb80d5047a1a342ff824f039a06d402d870100f200045c994830b2611ec23f94929727033410b821d19e5000603c82790002165c06a823d0d1a17fc0da80cd00b61c0435f86b701c618741f292e51726085c0078005043a0a6ca12847b0aaa030c3a287470e921d2c41f88411066209c398876b0f062004039817902ea097c1b981e70b352e4e2c9897388ea24d623d8f8691e70d3c6af40018b2e035411e868d0bfe093c0e681d9000600040da805b28863bbc7858f6700f2038ca3f875584f2164a2cbc24f039a07640018001001a1c143aa82d1058a0b2ca218eef1ece3cbc7a09469035e39ec2e98f6304f2165a3aac24f039a0764001800d0e0a3b247728f1d1e4e0b341638f171e3251a4a2c81af1ce63bfc2e98f2304fe165e0c785bd155908f612781d9047a097612e82d305aa3c7212ecf2905a23da211ec597049e07340ec8003001a06d4066805b04ba3ca476f8efd1ed23e649a2807901861d1441f877d0eaa3cf414d8297042e088414e8f1504e200f42c9862704791d560068edf00f206d402d934501861d1c420878d0ed6035406480cd0e020d3c10e828d053a4d240bb85551f1a4b942238f85075e0ffc7bd425d8b2e093c0ec8003001a1c0412e8f271ece3b743aa8f3b069e23cc23e84810e4b1c947c548f38eaa3cec10e800d1dba01e40da80d5019a016c38080c30e8e21043c682930c9a52ca3aac00d1dba01e40da80d501a2033402d8701053600cc10b8221088e3c4c7c5827108fa164c2ff860707e23e0a12ec597049e07340ec870111e60e8412e89350eaa25cc7728f1d1e423c643878b9292e72e7c4b9827504e23c0a5cfc1d9039a0e840668701042e0864785829b1e061c3c7738f3517270e4c2aa8d9c92e7120c0da805b00f2030c3a5882710021d2441987830e8a20fc3cc81d9039a0e842c982590c0e0c4c5cf870f12e62e4c77a855501752e7e2ff8483036a035406880cd1ec23d7c7978f410aaa0a6c14b8033053a0fdc17684e50cde167a4b9c70f17260e4c4b980ba972701e424187011b3a2e7c4b9c5551e8924d612781d9039a0e84241800d036a03347648ed11d8a3b34765870f04ea0e4c14d8973042e2e7a12ec24f03b2073447983a1090600340da807b04ba3b247688ec51d9a087413a8393173d23ce2418597001a0354066870111e60c5c7648935183e4b942238ed5075e2dce1ff8ed2926b00340da80d501a2033402d829b28d2516401982171cda3b1c03b82710b2617fc30383f11da923ce2418597049e07340ec81b501a2033402d807901861d243a58833104e1e0c400825d0eaa23cc7728eef1dea3b9ca45870f0aaa0a6c138859f005e527c2728313029123ce2418597036a016c03c80c304ba1d543a5882710021d1441f87310e76093c0e681d9001a03344798b730e1e24d42aa8f35052e51a414e8c4d1cfd2dce03c80cd1e5e0a5ca34829d189a39ea49ac597049e07340da859b0b7a3cdc00687050e0251a4a2c81af163a079c0c78a851ce123ce38287011e3a3c8478b870f0aaa51a40d78e73031e2c723d0c34b1ad51e7e3808f2f1e6a1c3c2aa8e0e8eab035406687010ce3108c2238033075e0a6c79883ff284909762418597036a016c03c80c30e96209c3d9824f039a076438086bf0d6e097497286210e02093c0ec81cd090606d402d807901861d2c41387b304ba4b943388003049e073438285d30e02076424181b500b601e4061874b104e1ecc12e92e51ae21c3c1a78d831aee) (q (ReplayFast.packedGroup 6 0xde473780fd02e539be1a787211f161c3c1ae837a8e430d3c326836305210de676085551d750b5e7cc8555267d09b6a2f8f0b069e1c047c28f830aaa1c3c7be837f088e0c4c13640b1881600040da80d50e020b5c0ee81db01621e3c39087bb01824b94a579421069e1e743b683788f3b3b0c23e8eba8edb016c3ce40c183b60774205800d0002517c9d781b500b63bcc75c80c101fa05543b647bba8be3ccca5784268f1f1e3c16682cf1ebe52bc7b4478fa8be3cbc79994af15811c8605882d703b60774205800d0002517c9d781b501aa016c38080c30e8e21043b5878d01824b94a5782d90e4205cc00780fd05264ec4761472185ae02c416c874910661d6c3a2883f0ee607742c181b50e0205c41a787bb1ddd0b663a488330eb61d1441f877303ba0004a2f8f2f05b23b9a060ceb91e663d7c07e945481630b5c0ed80b1264603041bcc3791df90306000945f0816109c060816b02da062c11e800d275e06d406a80d100b606340c78da908ee11f49fe8ebb1d3639fc7be8cd502f63c3c14e803d04360a343c788330e421d6c00a8dab074a13941f74da9a67e31362388f9496f720cc3904427a84a11f479e40b185ae076c0ee800128be109c058819195823132058c2d703ba076c213816d0316102c11e800d0002517c9d781b50192033402d870101861d1c420876b0f1a1f2c652871925ca064477e8b7b1dea0b84326843105221124047829d016239ba38cc18b1de606340c78e991cfa33540bd87191e193296006800128be4ebc0da805b01861d24419875b0e8a20fc3b9840b047a3cbca128ee71d5a3cf46528cd52679109e0c5840b047a0034000945f275e06d406a868d295e3bcc75c8f331ebe063c1668e7d19aa109c9a88f0c85af102c006800128be4ebc0da805b1e164d0c16b81df1b5202e416780c30e8a1d2441f88330ee61d6c74f8eff1d823c0c77d4eff9d3e0004a2f840b1e16003416b81df1b5202e41679343275e06d43808555268a4b9477a8eff1d754d16205800d0002517c9d781b51de63ae477fc15526dd3a7e006800128be4ebc2059343036a016c78582d703be36a405c82cf01861d1c420878d0e02062c0b68eff1d3e3e0a77fc16d03160034000945f275e08f42059343036a016c78582d703be36a405c82cf01861d24419875b0e8e21043c687010aaa4d149728ef5031a063c74d8e7f19aa3bfc0bd534582d605b40da87051de63ae46d585850b22174c6bb4da9847a000400681df26c2102c06a94af1e9d0b5e000840b2686517c785800d275e06d402d870103b23cfc1a782cd01860b5c3a388410ed61e349918173001e0a34149829d1b523e0c7cc92e5295536a6006800128be4ebc0da805b01861d2c41387b3081608f40648555267e1c3c6d4837aa6870354380934329363e0ca588672a68752bc7c184751f010b5e0c5800128be102c78581d91e7e0b341a7800d275e06d402d870101861d1c3a58841104e1e343d9932305ae3e0c7cc8e9f9df64b940c6818f1f163a7c741864d02f60a7414842d79e7e0b341a787010aaa4cfc387837b26863bcc97282d6a6870794520533f8e024d0a991c40b000203547add4af083a3e0279fc7011ebe3d9c97285551ec13c2ea1285551e753c263268f609e0f03f47564c4d9e5e0b3c7b447bb989a05543dd8daa9e0705540f9933f289d3bfe14e8efe9e03035406480cd0e0a1c0438180ab0162007c027844708c53bfe006800128be4ebc146829104363c5432693ca9df313642a84ef19dce06347484eb7a8be3a2e2028f369b5b054409d471984361c626d5c05b02aa04ea6d4c38d05f5366e36085830d6e0f9428b87011ad635742aa84ed1d7533e6000945f001a33d618b8c1f983e3b7a662c64d08690b66006800128be3b2c0da805b05b13296000945f1dce003476581b500b61c1473a81af031e2e6479d82d983b63ab40aa944f05b20d9c0f94b998e021c3c2aa8b1c95830b34a5048ab862609923cec15505b10dc69b08f58847b000406a823d06e23d0438f94af08163d0a1b8c23d01aa1c0c1b893a128023d2a1b8c00128be08f479582cd001a3b341a793af036a035402d870101861d1c420876b0f1a102c7a192e51e8a52bc7a5834d8c9a0a4c148800f06c605ca170c2cd069e00440098179085a0a4a136c03304c908f606a8703280208f4006800128be4ebc0da805b0e3e000c1708b7b1dde3b447b48f2f1ece07341bc8eb5018603f43a3826d108215543b5834d02f10b86170800128be1c7c001823d001a2e641bc83711d8a3b9c1d0834f1a7a34dc32688aa86f311f43ce437183a208f4000871f28be000c1708b99001a4ebc0da805b01861d143a5883f104e1e643d98cc50e1e0dc479d834f06f20c4c6528ac11e253316006800128be4ebc38f8003036a016c061874b104e1ecc0e682e106f63314756834f1d453316006800128be4ebc38f8003036a016c061874b104e1ecc170837d06260dec3a2883f0f321cc40e6823d17321c0c662936b194a00f413d82bb05d601cc42e81511cd23a42662c00d0002517c9d781b5069e0c5c1438ca5198a4eca5ccc00d0002517c9d781b500b63bf479e947103a23e649a280c30e8a1d2c41f88270f321ecc1bc8eb7158309ec14f82ea85c3016c0068001047a1c7ca2f8003071e0b82455c0d5019a1c0438788ab03a2) (ReplayFast.packedGroup 6 0x10147c194af1e4e0b2c10e875481631a24347806d1f26039c05880790002016c381808327320a5c14d8f27053a009411080d71e260bdc1388f4905820b149a9809d02d22a824a8c06d1f2612342028f828edb0e547ac471981ca036c73b42d9a5ca111c1d782d9080a10447b642d98e323e0205bc2750b2501b600087050e021c0c16c868900da021422180b7088d1c661ff8f7280db0b6434480b100da155400087051ec23e1c1c38b932702109c2e98ef50b7a2542213d2fb072a4dd216cc0b100da109c2aa81c300f2000438286b70d8211bc24684891efa3d8416c8f870716145c1bc8d9b01ce0c4c07e84ed0b12501c6aa82c30ba64e047a244278aaa070c03c80010e021c0c21386890e32021416b84471e5e009c1c392fb0d411c660008f611f0e3cd41c380e708ea020c9cc82971e420bd47a282752845109e03c81670e0a033c23784891ec23e1c79a80e727320a6c79082211e1e09c4a118f4528d24e0473f8ef5035e063c550406d80021c14380870300da02142448443088e1a2405bc027075e1c6406b406d80da0b342138555038601e402d83791f0e039c23a80c30e9220cc3c180b70d1a17fc2028f7d295e3c8418a821d04c1109e03180010e0a1c04381806d059a109c04284890886111c06b8689075e1c663b6846c884f15540e1807900b63e1c073847501861d244198783084e1a342ff84051efa52bc79082792791109e2aa80b79f0e12342028f7c80db15540e18079016e0b5c0369424816f3cd404193990536003410b8221016d02c60b7816d02e2109c0588ec100021c647b3838b070e0c4c1c68e791df630e47ac4ab9804e035a3ffcf63080a3cfa058c70301620214380848908861c1422383af08da009c000868901ae1db607886a08e9f0a7c17240b181621554213817102da00041bc8f6107160e1c189838d1cf23bd461c8f50884f05c40b784270e323d9ca068f588e3301e41a78f3b01064e6416b829b1e4e3e2c10b822105a23c4c138803d1f26016c07384710b26030c2ff87470d1a2104246871d15723e0a213c0630162109c79f8001070e50342aa87050e021c0c16c80850912110c22380d70d120ebc17c933508d9109e05887030aaa0b6404287010912110c3828447075e11b4031800101ae03c42028f63281a4cd216ccf61281a3d42058c55502de01e41a780b11e16020c9cc829b042e088405b82d781060a6c01987010912111a05bc05b1efa3e1c7908f0f091a039c23a82d104e21a342ff859281630d3c036c5550e0200340428489088e00cc202801185363cda006c4051f0d0006006801101ce3b6400880e70002035438080b1039e074420593fd05ae1fd403680b71ece3e2c7cc834f0cd902de03682d70022039c20593fd0162073c38080b71aca35ac16c870f1e110b6606a80010022039c20587f51f2902de05881cf0022039c036834f1ec501b606a80010816517c0688f3300da0fbc1d684171e6101b606a80010022039c20587f528be3cf405881cf1e5e074479d870f039a3ab407e82d7016e06d402d84e50b3e1ffc419806d0eb604ea16bc40b0022039c9fe8f870162155400880e703a23e4a11ecf9909da3b0a060c4ed1aa502c6a4480118002003406a87010816004476a92e5295e33e2008c40b001a0004a2f93af036a035402d80b1002207340e781d10f1e4d0c061874710821dac3c687cb047a52bc060817505b23c1a060c701047a4b9421380c105ae3292060cec301823da2213cead05af03f41ab8178847b3ae47998f5f018303f41a78178802302c4205800d0002517c9d781b501aa016c380801103ba076c3c79323047a030497282d705b21dac420874701861e74a10834f1ad635943b686791df90b660ba817701fa0d3c75a42d781aa000420581dd0f1e0034a2f93af036a016c21382d9018508f6991801103ba02c4205870103160b5c11e871925ca50841a78d6b1aca19e46d447199f0a338423b93fc847b062c16b932301aa0004205801103ba1e3c0ed80b1047a0034a2f93af036a032402d870101861d1c420876b0f1a1f2c3a7871925ca329407e8179069e3a1a652ceb51d760b8466247199ebe0d3c38c42d7a6460354000840b002207743c781db28be109c65240118002517c008932301aa102c3c780b9059e08f49b08f2c80234c8c000823d08164d0c058800d28be4ebc0da805b01860b5c9b081d901720034000945f275e06d402d80c30e8e21043e580b10e023a7c77f92e51e06004407e8cc51d753c0e77f8e9f1dda1c04972800d0002517c9d781b500b6030c3a488330eb61d1c42087cb01623acc6d584e51e0633147a84f0381aa03441d283ee9dff102c7a74e9f8002517c79642d78e96209c400874710821f2c3c6876b275e06d438082d702ee05d40088e9f069e3d7c7b492e5198a3d8274fc74b104e20047978ee71e763cf4387859b0b7a3cda16bc1b501920334380818b05ae1d3c74f8f5f1dde4b940c6818f1ec23a5c73d864d009610cc22480ac9d3f1c041a787191ad635949728e6f8e1e52aa3a7cefd1ed24d241a7829d02f2003c14642d78e023cbc7738f3b1e7a1c3c2cd81e7150109b63a780c28163102c006800128be4ebc0da80d501a2033402d8701016207340e781d11e7e1e3c7859343069e030c3a3874b1082209c3b5878d0f664c8c13692e505ae))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc39d807900b63c3c73883ab007202c60588090964f0b5403c81c100021c0478b8e8b1e664e8c2458d771d59165603685951f1a313479e808327323ca41b2825d038201e40008701164e3e149d1848b1d8635de2db80fd062a1394a034b338e9220cc3c18f3d01064e64794836504ba000402d8cb104e2086414d8259004a00bc1898315028a3b0a2cac48f0b2a517ca578e8b1e652cae18a87528fff1db47be84711f011db623c84731f0d1c8616382d11e3116560008425280912463819400884b1c0424785b709ca16cc0e080790e0a1afc35b868d0c3a019c9d184fb0bae03cc06b80831e6a3c5c79b8ead05a211c404bc0fd062a501a036c09700da1c049728f83080a3e4a036c09700da039c7c9437f9e4e3e6435f86b71f060dc631082e78c0e35f2036c06d012e3e647c5847d05ce3d9c1bf8f3b0c9a109479383710e3d109603680971f320dfc79d807902ce0e3c7a4827517ba4e742ca8b8a871f00043b6838686ff01e4000805b01064e649af8f2705360e2c1c3829d05a6085c1108313071a3c4c13882590f0e1dfc401883f0e9a1e6406182eb036e3d249c08efa85cf01b404b8f9908fa01e402d81c105aa030c3a388410ed61e34173945f1e7619341a787210526003c0b942e780da025c7cc847d00f2070402d82d501861d1c420878d1e4e0b9c79d864d069e087414942e7812e3c9c0368f9908fa01e40e0805b05aa030c1738f4904ea0dfc3498f9286ff0b540618745107e1e641c782f085cf020c3a388410e3a1d1441f873b012e01e402d9469052e0a6c741829d042e00e40b5cb3301221094058c16b0029025e04b806d01621244173837f0e3e1ffa1bfc06d012e02c424882e71aee0dee7b182fda6c23d4a173c1c300f20d3c17380e71f2a1c3c5c8806b14810b9e16682832936016c061874b104e1ecc17e8b2b0e1e0dec1bf87030d3a0b9c7a3437f8e024b94381869d1b1a1a4c2028f4285cf36341738b9085fb526c02d80c30e9a200c414874b104e1ecc0328b2b0e1e0dfc1bd8313071a366c03287030cfe1a3c18180f126720afc17e4d9b8bfe09aa33dc0cb0605124633d849119f3038c07280e71ec63d1c662d3811ded124604b806d0cf63554167870101624b94a4d81c300f2016c0618749106633e46628490909f213c78d4cc58f06101466244919aaa3d7c78f84911e8533e6036949b00f2070c04b867b1aaa0b3c02d80c30e9220cc3c1870101624b9467c8d778e024b9400084051abb3d7c1c38d59872a3d3a67ccf81198b0b3c000805b1e463d8c10e860707160c4c130467b80da1adc38080b125ca1afc3108097038601e41a782cd16561c3c6c1867b01ce35da33dc70f2936016c061874b104e1ecc33d837e994b0ebc078846c8cf71c3c35b870125ca1afc3108d830cf6181c1b4467b8cf63c7a595c70125ca3e14593c4051f292ae655c84468cf709545c840978e0202c4972806d2936070c03c80010d6e1b0404b8d55164e517c7858f2f07160e1c38f8ca506260cbc1c693811d5a145c77380fd09da39e4a03816d1ab219ec6ae4b27998a01b404b8d55016200046528b2704ba0b2416983871e320e5478d4b278e02021414d8033088a112414b829d0d6e4b9435f86212936070c03c805b0e06030c3a2883f0e761f745998cf908ba51a4054869d1656162459393d7094635de79186071f012c9e334866f27b205b45934d5581723da2662ce8b1e152cae382870308da1a740548b2b02da36246c186671b19025e652809728be3adc7854ca581ca036c0738f371e8e51a4740409780da0d9412e86b70e0202c497286bf0c420214a4d81c300f2016c38180c30e8a20fc39d8ca50e1e331414b829b053a00cc2228449012e05b46c48d830cce363434e946919f22cce01c8094812f112414e805b01861d1441f873b0d6e1afc3108703012e33e4a3480a90d3a2cae5998b2f0cce2caa67cce81080a39f2662c70f00da1adc38080b125ca1afc3108f0b1e2e181c1a58d82994b021403c87011e7a0a5c14d829d006608842228f1508924e2401e80951d0925461cd8f50892309d49ce40b18aaa3e1c073806d1f1a526c0e180790002016c05881691e6a0b3c06187470e921d2c4208833104e1e343ad87830f66124403289511ec20e2c38f8313065e4e041bc8cf31de925467c38f8d0e060d3c387896901ae2544079869d1e8a1a4c6c649519f0e1c142e98ef50b7a35da248c2cf00023c842488f6107160e1c189895089233c8410e82cf038601e41a7870f051a0d6c1bd416980b6020c9cc829b1e420094019821704420b4c78782710b2617fc1f893f2816315547c380e700da3e34a4d81c300f2000402d80cb09220f940588f35059e030c3a4874b1066209c3c187b302d23cfc1c583870626254479083211ea1254602d935904ea3d441ca8f4482d315547c682cf1f0e070c381834f0e1e0dec1c686991b1a1a4c1818f448163034c067806d0aaa3e34a4d81c300f2000402d939905363c84017821704420b4c78780c304e21d24419878304b20c4c0a2838b06f20c547b0406d8e0201b4058808525ca12247bc40b180da3e2c7c9847101ce000402d89510d121a3c0588f3b02d202fc0e093b5036e3d9c77d838b070e4e04189832f071a3d247938b9384ea0bc496d935882d31a342ff806d1f1611c4073807900b6) (ReplayFast.packedGroup 6 0x33c0368079267e2ccc217834f0892112c22681771ef63a140c5804f015923ce78b94691ce51f1638285d300da1c047cc8efd166616f4479437b81a6051c037c1c1019e01e401780f701fe0a6c0bc8175069e3bc2036c06f19f201b43e2837b1e0e501438f437b883a0dec380806d00022f6c2d985b700de3a2c3828eff1f011f1620e837b00da160c78187c51e1201e400087011e463d1c7c08e7704ea4b940df8f8708fa4e74a118f369e131f14036800117b633123e2cf030cca0dec03787011ebe1f1497294209e071074380806d00022f6c2d985b700de355478184909e0f01bc20e8f629e071c142ca8e8b1dff13ec2eb4c218bae13ec7998eb9059e30826acc0010e0652bc3448f5f070e356435047c584ba1f12662c7010b6616dc38286c30d6e4e041c3838b0bae0e5427f83368f8b0dec036870100022f6c2db84e500de01e402d8f5f274613ec75a8f6501fa06fc0ac87a381864f1409d437b97b601bc1bd84050f46124438f8f628f4710141bd8bdb00de01b403c805b0f463554240874301b21efc4198749018605bc35b83e50d7e18843818f230d3a181c34147a3880a0dec3808bdb0f8a1e8c23c83ff001a021422383af1ee51f1679182c51e8d1e8e202837b00da1c040008bdb0b6e1394037805b1ec60e1c344868d071a1a3c2ff8cc51e463d1c1f482750f8a0bc43db87a2998b0e941d58d5d1f0d0dee0378cc5080a0dea75bc167036e4fe4777832f07153a7e2a083da9a87517c79b4cc587ca2f6c037806d00f2016c2ca8d55090210146a187430f7e20cc3a480c3036e3a2c6628eee9d174e047b147438e860e941d5800d1abb1c046a4c085088d350e1698f228e87120438080010b6e139402d874307d12f6e037806d0d7e1adc381848b091e35546a18f5f06e235247a1869d0e3e1a4c78f862104ea2f545ed867517c13526000806f00da122c6ae8d4380de01b42478d5509161afc35b8703080a3d8c6a18f470d3a1c7c79186210c0e09d45e98bd50cd22f626a1c00100de10147b18d41870e0e547a94683a7b235fa06cc2c905a63c62058c7050e06021c22684691a86352433a8d4080df01b400080b101b2039406d80e71e8e2e2c1a78e8100fe01bc1b88e7127fa1a0a743c3151cff1934674468386e20d942c186c30d6e3e047c393ed1cee3c8c033833b062a1a0c674864d1f290dc62458f8080df01b405880e301b6039c740807f01ca3d1c5c5834f01b20004380806f0b6639c41b884431dee11742e582d89ce3019406b406f80da121c037437187ca16547c38f950c9a0dc25c5ce8128d23cda3c8cf3d28d23a122cac6bf0d6e1652037c0b101ce036c072806d02d63e1c7a38e8128d23cdc1a7864d00de2e2a1a6c76b0f1a0d321b8c3e50d7e1adc1b88f228edb1c0c23b9401267d0b6620483ff1eed02c6380806d0162121c04282d886d302143808447075e009c221870301ae03c410a40b181620d3c0e0806d00f2000402d870106d211bc2db84e50eda39c47be8067274613ec75d8f8901fa056409d875d104e1e4473f94af1f1a11dc7c34e7f9d7611bc166836500021b0c35b8f210676087418a8293126633bc3a9867904ea3e343418f449ce301b405883690eda0d3c238842b0e02000423785b70b0600047c084fb147639dc0ac8f909b370e4c69b46838d7e1adc3468d770c390da605882cd038201b403c800100b61c0406187470e922104419876b0f1a1d6c1b48683069a3df49d1848b1d7616dc07e84e509f604ec0ac8f888d070da405882cd00f2070402d80c30e9220cc3ad806d00021c046cd85b709ca1d547ad8d8d0d06025c7be93a31d751d5638080011b3616dc272805b1f0a39c427d80fd027605647cb46838e0201b40008d9b0b6616e42db84e501620b3403c81c100b6030c3a488330eb61d1c420878d0e8a20fc3ee834f0b06363410e82930852025c73887550d061a3c95e8e77a7da3af23aac05b0ea939c67c293a31d85025e0e08079012d36a602d868d0eab17fc3aa4d9b8916123c7c2467186c60a321b4c36901620b3403c81c100b6030c3a388410f1a1dac006834d869e0b340e0807906990da61b4800c8b2b1874346436981620b3403c81c100b6030c3a488330f7e1d1c420878d0ed601b417084050002016c380816b0b6e13941f485ff0d1a3e520b5c48f1f2902c603680b10e02121c042867081631654058847708fa3e1a058c59505aa070403680790002016c38080c30e9220cc3ad80b128be3adc79993a309163ab42db80fd09ca13ec09d81591e7102c62ca82d5038201b459380b102d601b40e082d500f2016c061874910661d6c1b48d8d8002016c3808f1f2746122c75585b701fa139427d813b02b23c921b4c2d500b6030c04180010e0a1c04381829705360a74012821704420b041b4848b0b6e16cc06b84fb01de175a1b4c745107e1e643be82d51e863c3413a803d04760d64175416b85aa070403c8369016f020c02d8607080a0a6c7a38217016d02c6041807900b6030c036800128b251a414b829b053a009410b80b11aee05ac7be4d778e0a1c0424585b70b66035c27d80f30bad05ae3a388410e3a1d1441f873b00f2016c7868e7d007a05aa058c07900b6030c3a388410e3a1d1441f873b1aee00f46c68f211ce60eac0584d8d80b6181c13885929aef1d1c420871d0e8a)) (q (ReplayFast.packedGroup 6 0x3a747408f110922014406580aa85d7020c0618745107e1e643ce85930626085c05d8299053a0baa3fac299053a4d4a3aac1c11ec505a63aa87c5083a01b43808f2302d23d8a3aac7c5083a3c8c79b8f6305a2020c14d82970382085c14e87548f8b10740348f468f770d3c18a8ce282d309d40b447a18e024e7a3c7c275109d1d5603c805b01861d24419878300da09d49aa8259062602ea338c7010d261c3c709466d9e86123424844738e1e181c70740d98cd2359a050c25d01b202821b4d34105963c62170c5ff285505a61a78b8280d300040b4806528be01a423782e108e61eec3fa949b0cda355423e83688cdb526c03680010e0219b41a78f81129e35da239c2e108de11e423f83698e023e4c7c383690b650b86237870108e611dc2388ef1267e16cca5783691ef901a60b4800100d20b840e08e8b1d6d142e380834f0e1e35aa212cf9505fb12347c042e180d205a417e82e086e3123c7c942e180d205a4a2f806d00b601e47b186711e6d01a60b480010e020b8403481c1037e3adc9c0838f1d6a16dc285874080d30b840b4945f00f20004382870100d20d949c0838b06260cbc20284251ab202e41b885b70b661394610437180f2016c79d8371059e4f02212c40500d205a4000838b065e0c4c1c3936127020d94170945f00da1c1438085830f42174c6aa94af0d123bcc21385bd133901a6170816900ca01b403c800100b61c04202878f01861d24419875b00d23d6c3aa8d551ece3d7c9728d77084a3d823aad45f00ca01b400087010cda16dc2d9875506d21f141a78d65129e19346bb8f7c8f8b139402d8f330a1613ec7568f3901fa056409d466d8e023e0c79d8f9925ca0d3c3368f8a80d301e402d82e102d210143c780c328be01b438089350f8a01a249ac2e11eb605a23e2c2e102d2517c032806d02ce000438087c501e6035c4a789a70e1e51c23e2c74b104e20042c1816928be01b438087c50e1e35ac2cd834f0b7a3b9a3bec44d12e90b860b4945f00020b841b2938107164d8475b8313065e10143be87a101710dc602d83711df51e8603c805b1e5a0b3c061874910661d6c759944f02aa3bb23bec48d1e9d1d0e3808d6b1abe163c6a942e1880a0b840e0838f09163d7a170c40502d2517c3a1806d0e020b84034cf2f1ebe355497280691ec10b860b4945f0e86064403c805b0186101403687010e060b843be87a1069e35946b586690d32359a3d0cf3b09163cca3bec7010f411d0e0b4945f00da01e402d848f091a0e3c2028f5f1e6619c61a782cd01861d1c420876b0f1a05dc0bc800f0ce10e3e0e081c31ecd0dc66798ec082d3000436186b702d20e1c1c58395066e0e3c23787430efa16549d183708efb02e4a4d848127d91d0e2378473198a3bc21c7c9350efa05a40008387270201b43828701198a174c1c78ee51e4e16f47018dff133a109c3448e010cd202e21c7d3810e8600041c3836500da1c041c78d550d12109c13c88c88efb1df449ac169000235023bec0cf02d200041c3839526ea4e0449a877d036e1d0c6bb8ef28efb24d40b4877d0172033c0008387072a3c6c0008387072a4dd41c78d771e9d0e3e4d0800107160c4c1c3838d27021c142e9899f071d26860008387072a4e04776499f80f2016c16980c30e8a20fc3b9806d0e0216f47018dff03f219d4038879c926b05a40008387072a4e0449a81b71dd924d63be8169017200041c383951e3600040b4838b062601e402d82d30c0e09e43ce477d800205a41c383950efa3d4a3ced3c301851df60b4848d00020e1c1ca84051e9d1d0e0e181b71df519ce165935882d310740b48f62884b1c040418e89134105a620e806d00021c0436186b702d211bc33984250e863e0497293a306761e747ca9409062a345433c8d108e8712047ca467388de1c041b8949b1f32120423e867313490dc623787010b2a4b9449a8f9282d3070420e806d00f2000402d816906e2109412e80c30e9220cc3df875b1f2a1d0c6c68169083a0dc40e0807900b60004036842504ba030c3a488330f7e3e543a187010b6e13942c180971ced0dc603687010d7e1adc067848b091e121c0b583711e463e1c31086071c16358c707864d06d619a45938d971c1a08ee17a829682d3107479181c100f2016c20e823b0efa0974061806d0e02267c9728f9502d20d3c6b28e6f1ad505a638092e507ca070403c8f93166605a4a124b3380ce01b400087010e1e269c06b81670e0a03c40798b8b1dee06bc0c78b98933f097403680010e021afc35b8621134a2ccc303899f1c16358c707834f0e1e19a479d8cf91c192cce3a388410f1a1dac0e0806d00f22cca3bec0010b2a1a240338cf91e463cdc168821d1b5108ee0e0841d00da01e402d8701019e3c9412e80c30e8a20fc39d87310efa3e4c7918f950e1e35ac1a78f371716516414d829700723c4400e802f042e0a741388a850476024408a818b024a3a72599cb33069e0874798c67102ed3c9620e848d08163e02786c7bd1e1321043e54f07810a110a212c7010b2a019c9728d77084a3c0e1a7894e9de31c0423a84710e49269638086bf0d6e3e0c7c286210e1e383c6b58e11134a199c1a78e131e6633e6041829717b70bdc06b42e18e8e21043c6876b038201e499f8b3305c22f6a3d0c70f0f412f6e3a388410f961dac0e0846f0196) (q (ReplayFast.packedGroup 6 0x10140084b999d722e6474c47858f0a05ac2484be19e423aec74d827517330c540a8875296e701a400087010d6e1b040e281bb0f1e3a942db85b30b96144a38cc00101c603949d28718934301a42028ed88f0b05ac034800100b61c0406780d308de123c24680e70f1e1e141268189005e03dc080829b0006102c7a18f7d1d723a6403e815101861d143a4883f10661cc43ad93f7027222ac78f4003a97a000c795478580d2110e24683759db2101476a416b80d20c5c380837502d63554221864d1ec24b946b844438f8a05ae1ba80010e0a1c04381816b0f0a517c3918425010a110c2238ca51ce11e160b5806900021c044d08785010a4b942238ed5006206223c2c9a106ea09740b580010e462dca3aec05b1d863cf47948f85038a0c5410e8b330eba209c3c282610bfe0fc25c9c701010200040c4810101ee0934034831700b601f423e864d1e2e3a447568151062a04e43ae88270e96030c07180db1dce4d3473a4b7380d20c5c000805b1daa3b7c7648ed7084a019c03e847d01065164a348cf91aee3b1c736878f1dba086413880db0e1e164c3338be0934305ac03480010e0226840b5870100022e4c2db84e506ea097439183e519c201a402d8edf1d923b5c2128607075651641f48ec70f86086413888030f0e096a4d0c085088e00c41d7932b16e51c8e3828701134110960348cf482d70dd403483170e021074008878f02d6517c5608b99084a3cdc32687229733034ca2f8b99049a1c040678001031200bc07b801108de099418980e71f263af479b84ed00f6501a5decead1cf23b9a5ccc0691db105ae034841d00221e3c067837500021c0412e8b931db209340c4802f01ee040414d8da301ce2692008c0cf00d20c5c000870102d6121c76c8f8703121934017801097271adc1ba86bf07ca188420e80690d823e5476c8f231f26181c126870f1d7a145c2768df6934b11bc034831700b6269403d80c30e9220cc3ad8b330c9a3c8475d87411d352cce02d8ec31d421d0479449a588de033c02d89351e2e3ab403e831501864f14a0d499f838a3b0c75d877d8c9a3ab23a0c315283110b679e86071e2d0dd603480010e0a1c043a0806900021c14380837516660dd4216806900021df420289a50b2a267c0338d771de12696344806900020194a578e7125f63b5407982f70309267e1ba86890d1a17fc21680e700d2000402d86c30d6e16540338d7719f24bec3c780d90676093476482d104f22e7a3bec7050e021c0c040807f010a39b4234877d1dad0dd621680e700d2000438086b70d82033c2378489091e12343c7899f080a3b641b88f87049a062403e8ebd0a2e03dc2768de91aa60dd45c9499f80d2123c3c7848d08de034c06780e70002016c380899f1daa01ec166824d0312030c75c80f702021d2474c883302a21d6c09c89a5062a3c7a5c9c373280d2e2e2768dac909f0b4478b442d80d200043828701085a1d067688f6301024de40c480230202213c2468740885b039c03480010e0a1c04216841d16673b644d0c08126f206240118101109f268406b40e780d2000407180db01ce3bdc740934d1db110b6034848f0f1e123423780d3019e213c166807b0002016c38080c30e9220cc3ad842d134a101476c8371049a062475e80f702022c9e2768dad1d392696034800100b61c0476a824d03123ae401780f702023a640a887bf915604e2216c84f00f60b34034848f0f1e11bc02d80c30e8e210438e848d0912033c21684051e461efc7c3442d80f601a418b800100b61c0476a8f1f1efa062410e842d01ee040400a803b1d31213e03480010e0a1c04427945f1e6e3b2c0409379031204044ba8e71134303c407981b292eb01a47658081091a10144cf47c580d200043808ed11e5e02043e2484f800225d42ca868900ce33e44274975934201a40678489091e12344ba899f126a1e3c16887be9343036c0738b8a8f7f01f4237806900b6030c3a488330f7e101476c83710c0a09349de8ebc933f01a400087011daa1f14799497580d200043808ec90f8a3c5a49ac06900021c0476b8f350f8b4ea40c4478f838a0724760824d1db901ae79a94591e1d01a603480e501ce3d1c035806901c626823bfcf1d1aaa1c0435f86b70c423d7c3038e0a80db4e543de406b80d2039c06d80e500da1c047a38f6317160d3c5c1806900da1c040358a328eab016c5c94251872634ba06cc0bb04a101a603480d88e4b1c0439240d981b210743808f95090211f4391c7231f010bf69d08f4a80d30364034824f88de124206cc06900da1f1406c824f01721c7c05087550f1e016c38086bf0d6e2e0c5e08bbd0cea0a1c326866917764f7c9728620849f03643e2841d00d200041c5875505861dfc18980791e460cbc2488ebd05fa0dc407e81bf049d1dfe3e287550586000406c838b06260e1c1c6841d00f2016c13a93590f0e1dfc401883f0e9a1e6406182f103861a3c1b886888eab03643e2841d02d300041c58313070e0e3402d8f3701064e649af829b1e460a7410b8275058a4e4a06cc41d1ec605a43aa841d00d201b41a787011ad63594381869d01b23e520b4c16928be213e20e8f368eab10743aa807900b61f14034816928be000c061874710821e343b58d431ec61074034806d00f21c041a7894f02f205dc00780fb03160a3414e82a1053e) (ReplayFast.packedGroup 6 0x19402d870106d202049bc818925ba03dc05b83a30406035c237859d018601ec03e89348b3b0034000838b06420c4c02d874910661d6c2ce8e9502711676006800107160c84034943c816f1c040408001031203dc0179379031600341c5832f06260e1c1c6945f00ca016c9c0872316962ef4065846f00f64dec06180b71d490da6006816b0002097e1c5832100d23b3a0b5c00d0d861adc0b5825f049a1c6416cd43f28160e5419b425f81ca038c0068069192a3b120b5c00d00021c0436186b702d60e1c1c5838d0626097c040824d26f206249fa8337031600bc07b839505360da45de425f801a00041c380691d920b14a188ecc82d70004380816b01020624017829b04be00fc0068069062e016c16c80b906ee120423e94090cee19ac33c942504ea2e4414393de85b3097c237803f0921097e0b5823d8e020204000818901ee00bc9bc818b049a003402d838707164fd414d838d06262d2c5de807b01861d143a4883f10661dcc3ad81f302723a920b5c03f00d23b3476b8ec902d611c476c416b84ea01a476b807d001a000402d80c328461d2476588330f064fbc1c5403f801a01a400086c30d6e0e1c1c5839528760cda006c0690002016c380816b001a3b44a218081049a062438c802f006203dc080803f1ec24b942238f5f08de122424387c5053606447b3807b038e0b64061403f80d20034a218ed10e020204000818902023a5c0a880f7004600bc0b58719062e01f401f8f1d28be3cbc001864d1aaa08f412f81c7280a3d9a12fc05b016e030a11ec46f08f252bc7af403f80fa01a400694431da21c0404080010312040474b815126f2062c0b58719279a3d049fb873310821cf401f81b91dde3d8c9a68e7b089a024a01fc16b001a3d0403494431da21c0404080010312040474b81510e324fdc398883f0eae1d14162807d01ee016c061813b08de11ec27285b71ecd00360b5806900021c0400692e5007e517c0018259047a1c049728085084601a4000805b0d6e1c0c360825f267e1e8476a942501ca09340c4807b0062111c222846f090e11240618f810d3a1c9428b87450d2619c4387883f1bf61f742c284a284bf1c04042800100b6097c4d081890e3200c407b8101088e11bc24382d9018601ec03b8ead1e7639d49a6898c85b3016c3a488330eb6101475e8b271f25097e12689a084b31224248403f8e0200349728069000200fc11ec78f090e16dc6ae8b73075e093427f82d91da900fe0b587210e0200349728085084601a4000803f0f423b5478f80e5049a062413a8101173100fe00680110e024b9404280010d861adc36089a1049a062419d8031088e10142438ebd1e463e547c98517062a1c3c2768d0880231c049728069000212246ae8031075e4cac76983ff1da9003603483170f0a0044a2f8425049a267c3c2801128be109438080810002062408080f7005e05ac38c824d1582003402d803f1d763a6c79a815100f608f4061846f0eda3e1a11ec065016f016c3a488330eb61efa01fc7850022517c2128701010200040c4810101ee00bc0b58719049a01a418b83771582016c03e803f047a030a01fc069062e517c3be806500b61d24419875b007e1934455941a807f1d1441f873100b63a8401d8151050201ca008c00d0f0a05ac03480010e0a1c04381825d002202041268189020200fc0e281bb0f1e3abc7618eb91d763a9424585b7269a13ec34e8ebd08d239ac75f8693089a50d452a403f82d61e14006825d00221c0404080010312040438c824d007e2f843d0403f8f0a09740b5800d0022020412687190e0200040c4802f01ee040434186c30d6e0cec01f80b7047b11f462640b7a82a0a7403e8701010200040c4810101ee4de40c58719049a016c06187450e9220fc419873b0e621d6c59980b7047a521c7558e8f012205447398073055e4c9211ec07d00b6030c3a488330f061d1441f87990e760a74034831704ea0bb49aa86670176164c12f8429000a086418a80951d520abc73540b780b63abc74987411e3100fe38080810002062408080f70062008c1268b930eb9004603480011dbe10947668ed71daa3b2403e847d002207143c793a31d45004613a80e5010601a418b805b01861d143a4874b107e20cc41387310f321e0c40080111d460c543ce82590cce085c3fa401184ea0394041806900024e8c76e870f002200bc14c829d05da1a4c76c401180ce020c034805b00222a140398ec7006e00fc1108035075a3b4a008c06900024e8c76e8067028e1394281859d0a763b6a006c78502d601a418b80b728be10941268719133e109456083e519c208f40068701010200040c480f7049a2b041f28069062e016c35b86c100fa1df4061874910661d6c00885b70b66139428985cb169604ea11ec4250e0202040008189020203dc12683e519c201a418b805b134a01f4061874910661d6c3be8b8b0c9a08f46d68ea09717016c7488b8b1e751df63be8ec2934b016c79a8ebb1d363e2c03d815109da1e8a1bbcf451e5619347a540b787ca1e140b5806904ba0ddc12680b70f1e00445b940b782d61e1412e83770e320f946708405001a3e54791807d016e2e4a341c29b13490dde1f286b70d7e188467080690e063b7c2128ecd1dae3b243038c210d3a3b64341869306ee38c2610c07d00d23b3407280b68023)))) (q (q (ReplayFast.packedGroup 6 0x20c14d802519f21a2212fc07904be00340418297053a51a4a2c93cf0ffe0da2212cf931f063c4c741837f8756010c22680e1012a00545bd873e86f71c0c38284690e020de475e8e6b089a34fc6e0837319fd0da60008e5d05cf00047248e611c8e38ec1688043089a03840f7d3db0129003635f86b7001a097c0f781c1037e0e3c7b08f1d1e5e355475a93a30c9a18847af877f0c0e05bc6be425f85ce3b440e2878f04be3a8a173c1c1037e0e3c75a825fa74602da006c001001a097c0f7806f06d2394c36186b7067600fc380834f05ce3c8475d8f8d00be087407e831519de33a438786751f16098424585b70f0e13941bac8030ebe04fa173c34f0d861adc17343718aaa0de418a8f2686d3000472986b704be1afc310806f03de1b0c006833b069e0da47908ebb1f1a4fcc18a8ce686d301bc12f81ef069e1b0c35b800d05cf0cec0b44259862a3ae4761877d05cd05ae791816b1dc905a60008e491c7e3a1c73340e7869e1b0c35b833b0d82145c0b482590aaa039c7cc43178e1e3452142c6bf0d6e3ccc310842d0696339a12fc0011c821b0c35b800d06761c14380870300de097c033848d047a35dc2d985b700fe13ec23485d7050a3d8c20c8f64850b1c041a7893312d2253c4b0894706de10a44a8894484bf02dc11e42598e0203646718d53073628cc09b8eb2847b1b0c35b833b00021c047248e3f1ca64ee43dd400d80de003400881ee82d30d3c0b4864d1b121c3c1bf41698e0a3e642aa85d302d23e520f7cc1f14c505ae0759465069905a6380834f0a16357c2de8efc81cf19341bf401180021c0435f86b71c92394c72e8e67069e19346b293b9274618841738e5a801b01bc0318001001a03cc008859501ae4e8c72080010e024ee47818e5280230004720848f000202d40088e64816b000472e4011891a4f3c237806f007e4ebc05a88410e8e1e043fe80c30aaa12349e7846f00c600047248e611cb60874250859909ca052c1898010816b123c3c6876b0aaa000405a8e52801b0004720806f000200342ca93a31cca4e8c00093b90e0a4e8c2e9800101ce0d3c72940e780021c046af87430a06398c2dd8e60801b01bc01f848f001a039c0b581691df603ac1b8416b9f0e03ac77a4169869e1c142e987010aaa357c51981ef09423bda073cf6301d63bba05ac34f016a3cc205fc0011c8603ac730406f8002392a034cf3d0d7e1adc7998621085a1e7a01fc03f059a0b2c78e403f909e3cba006c48d279e123c23780cb275e030c3a287470e921d2c41f88411066209c3ee876b0f061ecc006806f007e0c4c0348a631da23b5c76c8ec51dba03642de842909461a3c181406988de12349e780c30e8e21043c6876b091e032c17d829d017e0d3c7b184031ebd00fe237848d279e030c3a488330f0600fc237848d279e030c3a488330f061d1c420878d0ed612349e7848f01960bec14e80bf069e01a205fc28d016b003c10e81791e421554793406f891e000405a83131c8200047298063000205149dc806e816b0e3424693cf016a3d7401fcec9007e3b5205ac48d279e01a678e8f5f007f0874008c60504c100363a5882710021d1c420876b08de3cbc79a8ecb1e6e3cec77385550b7a1664272837a800300040068011007e0e1c1c5838d06260cbc03480b527024fe405f84870e4502d6034803f02d60032034c00d007e00041c58321070e517c03480b507464d349c880e705ca512442e40e7807e003405a871f000201a4040806526f20e1c1c583210746080c06b848f065e004475781c71e9102d6034800d007e00041c5832f06260e1c1c6945f27021c8c0b480bf091e02e2034c00d007e00041c5832f28be00449fc93b7084a4e04a02403f801a0004380803f010a01a412681890062111c243838707164fd41c68313017d01a60348701007e4b941ba403f80021c0405a8081031200bc14d8701016a02040008189003600bc126803f001a01a418b80e701720ddc0b4934d27220b94121885c82d300440348317187a19349fd40e7801a0004126803f070e0e2c9fa838d0626501405fc701010200040c480f726f2062c1268011017e39e40e38efa817f3a940de8ec0816b00fc00880b5017e0034034800100b63b24766827501ce020c9af829b053a0e1c1c582172695039e0348011016a02fc0068001084a3b2c1c3838b071a0c4c3aa868f08861a2205bc48f0b290046006816901ce004405b816b84b21c7a05bc00d02d2039c008800107160cbc1898387071a517c0428701270205ac9bc8189016e1c8c0c580f709122ef416780b882d7000400680e704be00460b4808500021c0401f8011031200c4223846f0912028411e401182d200fc38092e5001a01a402d86bf0d6e3b2476a8ecd04ea0b1400880b90c4212043038b9f11a6508a0b4c0e7001a05ac000838b065e0c841c3945f00ca0da4213808126f20a1438f83a30406035c2ce82c312ea05a22cec40b0cd90a163808427010200040c480f726f2062c00692dd07160c4c1c3838d00d20c5c38293810e462d2c5de81b3059e0a2414280b9146627fc24780a905ea174c5168a3d115228d2213c00d00020e1c0348317084a3b2c1618289050a3b349c0859d0d12109c17a88e48b3b3b647628ea30e0a1adc360848f091a3b7428b85d329763b521b4c00d02d600041c58321070e) (q (ReplayFast.packedGroup 6 0x4d54334826f19fa0c54754428d9e523c5402f826f26a90a0e36186b706763c649b1839105c1097636186b706760e84390825d051a3b947738efd1d4a0c54141428d81b2070403c839301d250cc215877d00ba030c3a588270f660a343268f17062a0b82146c1c11e523cf418a8f5c84bb0ddca30947683db00341d0806b04ba3c6477482fd1e963d2402f81ec82d7000472e800d00d605ac11d828d05d7000472142e186963372146c0011c920a140e0807900be0e4c0418001052e0a7462142858002399a12ec00d074201ac00087011cce390c9dc8e6507261c3c6ce425181061c0c9c5829683db1c840e080790e0215543878d9d150207c40f6859b01862574400416b801a0e8403580bb0002399c7258e430c9a0d3c6cd40bb8e421b0c35b83771e323caca308f4b12b6362469b870f06de0d346918f4910820cec3c093a3283e3d0a035c251001a01ac041829b044205ac10b87210d861adc06a81cd0d1a0cec2ff823b03a207340008e4927723994a0b8e3f00be02ec12d80fd062a1c9a128c703001a01ac041829705360884160816b01de009439081c100f2093c06b848f091a4f3c11d80830536088414b829d000239249dc93a7282e0bac170935282d700340358083052e0a6c110829d0e42070403c8001049e39340008e491c864eaca0b805f07264d52035c06b02d607340e8823d847a01ba0b5c06b001a1b0c35b83a102d6076c19d806f069e00047248e4d1c8638fc1c9831519b901ae000806b1cb908ee0008e4c836b1d2c061416b801a0e8400087011c96393472193b9069e0942035c00d00d505a62389402816310a4604406b8e42070403c80011c9239847258e4d00be03b4238834f043a030c3a3874b1082209c3b5878d0f660a3414e82a1053e38ec723807f009a01ac73480ef1c7a02ac07d818b02e501ae1a781c100021c143808e4302d60e4c24785b30b6e3d742eb831509fe38fa006c2e700020034729403f87360cfa006c0011cba00fc12e800d0e0a1b0c35b80b1067601ac0e8816928b251a40d7807900021c047248e3f1cce390c7238e3b00be0c5423e8043031e037457393dd08522b920b4c6c30d6e02c419d803f02d104f602f947880d71b0c35b80b1067600fc034c0010e02392471f8e672772399418a8316807f01a403c800d036a035406686c30d6e1a3434485ff007e3c8402f82d1027a0cec75d80fd062a01ac1a7821d047609847c587870f06074440188331dea1d7c3b887b1027205cc0f28f5c80d73cd4035829704e60bd439a8b7084770c5407e82d100be1c041a7821d19c633bc130859106ea1e1a09ecf8701aa034420784191ede3e241d6850307dd00fe00680d50d12033400087050d861adc38180b1067600fca2c9469052e11a417a80d9027a07440d782851c920c547528e6b1d5208ec0c7827306ce2a8a142c0d901ce05b4213413d8aaa035434685ff00f206d4789837b1d060dc45db8f271f2609cc02e82d101c21e7201fc6c30d6e02c419d800d00f2000401f813d00de0d3c72481d100020a1418a8e3e850b087402f80d50d1a17fc0da870119d2338c130842b0f0e200c3a68259817e030a11dcea51d7a08ec735413d8d861adc058833b00d20f94006800103be04f412c93b901b1096606a868903fa0bd4780413d8e0a1c0c1bd846904b20d3c0738371062a04f212cc7011e6e3c5c73a8f0b089a0c5467f40b1801a07340ed80b128b251a403c80011c9238ec7328e611c8602fc723805f05a211ec2268472816300340ed81cd00d20f9405882590e0a174c3808f371dce3c2c79d85bd1a16380c1b98d5e84b30d3c0b5423b831e1134576416b8e0a174c0008701277239947308e430b7a357a073c70119d2338c2148cde816300340ed8705039a174c0a1800127723994725834f0e8501a612f86b7001a03542ca86bf0c42033436180691e423e349f980b106763aec18a8ce71a3a34841a7836b0cd23cd467b823b1a3d02c67c38705039a076c77a85d31f1616f43878e1c80d3003406a859504ba1adc35f862119c24f3c03c81b50d860da419d806903a202c4043946901ce0a1412c816b11e5096618a8259069e3ab2142c28505070d3c73f41698002392c1a7816881cf1adc35f862119c201e47948ec31f2a3e1477e9471062a03f40758ce707ce501a058c6b70d7e188467093cf0e0a1c0c23481af01ce0a0c7918e731dca1134058818f15c60dcc58142838e061c142348443088e10b2073cf291d863e547428481062a11341a78cde80d31b0c35b83690676003406a85950d7e18849e78079019a1c1438180e703be01a4a2c9469052e0a6c234837b053a085c07e837f084a0a0c2aa8443027b04f406c4369801a03542ca81db06d101a60348f3a890301e47ca879119623bf422680e108e7010c9ee400d801a0b9e0008e40801b003412fc0011ca5003603c825f001a020c14b829d28d251640e080011cba0004733847d1c92017c17344438e061c1423483151d7a39ac75c844d0162181c1b98dc8850751a4141842d088e23cc2218f22885b1c042168d0e888f181c7c08e7d0887113468286751a0d10b668e84291a050dfe03c8ec31f2a1e446588f8501fa0dfa213cae915be0dac57043698d6e1afc31080010e0239247338e5b277211cc732425f800239040068369091a000412f8e5286d3) (ReplayFast.packedGroup 6 0x1fc05640ab80fe02aa0a4c0630291051e031814686fb1b3c2fa437b8d9e17f21bcc6cf0bf10dde36785fa86eb1b4427143718da2137a1b4c6d109b50d3636884e086971b3437d43498d9a1bf218bc0812559060e0408182830302040c041878102061a17ec7010ad50bc603383f285c3019c1fa42db80ce0fba006c42300190a6e041829a85b30004a0742c78dce1be2146c3b525a109760008e6484b3000473142538002398211ec0011cb507ce0008e5683df000472441ed8002391a0ddc0011c7d06460008e3c8313000471d41859f92064c7d8416b839a05a6031936681bf03949fb40d98cba1c32061c0c3031e063484c40c3a19e064c89440c183a2172c10640bd80ce0fda05dc5b30b6a12d42b44069a45e0c548c9400d80061b0c35b800d049a0b62006c003001a315407340118f6e1f4a006c0e70626000c9c0807d072a51d41c393f903ba003403483130022000c1ca838703ba03249c0947527f202c403e80011c923994725847b0596087417d829d051e08f43c64011801a000c1ca838703ba4e04a3a93f900fa0044034d45928d24d7c14e80011c82390c9dc8e471c7603f4021818f01ba02440ba873b107e1da2008c003072a0e1c9c0947527f203340008e491c960b2c32680111ccd00360018395070e077406a938128ea4fe405887011d563a8c75282531d820de423d8069001a36641a88d6480d3000ca3a8395070e0774751837927023a94382870128d206bc735818f15f601161a88af0801b01f4756877d05961a3475e85ff01d64c64130400381ce0114006800100063974729807d03964de40cd818b269a09340008e4d1c7e037c71d8e3d058e01740e2804100d2024439e88410e8e05a4730406980020a7415094151c95000e0008e5300023974022806928be000c1d0800d00fa09340008e4d275638fc721805d038a0e4c05d8e3d01f2053c05e81d71cca11ec06187450e9220fc41987730eb607e409c813b0626161406c40bd8002093471f805d00fa1c049bc818b03e61ddc3bc8833104e1d6c3a5813b01861394237847b0b6e399205dc0011c96393438193ad1c760af41508349180d01a6006824d0d861adc19d804507420cfa022c06900ca003412680810e021b0c35b8045039606240178265066a0e6ca1b404584be00340b38045017a01a4a2f80011cba392c05d864d1ccd0116034800d0002397405d8e670002517c725864d08fa0b341268e3f00ba390c0dd807d00ca398405f80c30e8e21043c687cb008a061414e828f0026086c2188e47089a353471d40458e96209c3d9874710821c741668001049a38fc02e8e43037601f418980810e020e341be870f1cca075c6bb81891976396c07b81011c8e0eac71e821b008a0052034c00d00d2093436186b70676000472981cb269a059c05e824d0182039e0008e5081830e6c06c80010e0a1c0c7248e5d1c7e0c542148469018101a612f800d049a1b0c35b833b00d103060738cf08163017402f8eaa80d3059c05e824d010200043808e491cba390c71f805f05a201f40dd83150022399c23e864d1c965054a2c946905360a747238e3b005e037402181ef265610a40eb8d150e1e3992008c07d00be000473080bf08e2030c3a488330f0600441308217043a0a6c7254011800217fc346848d0c0a396a006c2e704be0a341a7806904b20034a2f80010e021c0c72680c1016205ac5c18d2f05b6303c72882bb043e00420b5c001280a4ee2058c00d073a004400e80b0818300047268e5d0e06399c34e81ec8163517c05880ef00fe000472680650e021c0c008821f1c8e0aec14f80ab181e07f496293b8802300040088e5b00ca1c0435b86c104ca0c9ca028e3f2772399428b80c0816300047268e5d0e0a1c0438182bd1c760a8460b8c0f08d202c2034c259001a517c0b58191051a0d3c0e0945f275e01940008e5d1cce01a432681d112c20d346bb88411cb61d1c1d5825d00023984733864d08fa03cc14b82fb053a0a443c988030fa2126c218429780020e6c728428d801a0a0ea2f806e84b3097c05a816b001a517c9d7825884bb3384061806112b619347c242598382517c0c880011cce392c23e864d069e256c1a6823d90821d1c12c416b801a02ee008806b800239842018e5a80231234a57400d85ce097c0008e5d0002392403c81c1001a1c84035816b00221c0c34e823d050a11f405d823b04ba000436186b71cc21a4c14180ef051a0cec71f831519d60dac692428d800239840e893a31cb6084c2e584011cc50a0e0008e610e0a1c0c71d8469089a35141b58dce81cf039c1b58d0681770034035816b0022074411e80bb0e061a740f68284847b1c840e08079071a0a1423e823d0476097604180011c924e9c730805f01861a4c6218745053a20fc14c87990442505c178423d850a1c0c34e823b03db00047258e61069e19346c240698002392c9dc850b1cc90046006806b0002004472482850476094400093b91cca1c3c3808bc128ce505a008c01102d6073411e401180d61b0c35b8011067601a2008c06b002201ba0b5c0b502d6033400683a100d61b0c35b81ed03b60cec12e829704a20abc1418ee51dd23a94771831504de1cd41704283853a1b0c35b833b01b21c840e0807905060e4c074943308560a3417e8eab00ba2e6c334834b1a790bf6a19805f1736))) (q (ReplayFast.packedGroup 6 0x15f4386835f18420d4c4724c21803200ac610865f0491310e6218cbb069e480480b8275242532ee906917d062a47ea658c07f005200640418081025606c438582bd06a60d7c4724ca58852155a61ec531261523ee47d8932913b0214040856f187921d644e8ca510c6046c43a4ca5822e0454486489d90b2224408c889c96e32dc45d0889496e30d5c5b844c7894e147c2634c959726259a626c59b0fd11c7603f80290032020438e81aa988701fc04180812162470415091c2987b12bc1c94c2180fe020c04082b9057e0e6c60fc70b035d305e00c802b0485303e31d88da97c3196c15e4bbd80fe020c04090b52366065c8874bb7803200ac1244b4b96962cce59991230326432a395c72b10952d2e5a591b697430d4c4484b9f810a020425a839291f70d4c47d4b9986a225c25c9c35312552e4601480cd02892e2e4a2835911fd2dee374834896e7065c0c690be96e30d8447f4b4ba222065c85c4b33831a063c8494b278326434a113c22704cd2bee02780ae845f2eac1e28ba0845b08b411786ca95df01ec161944495db087c133443588f20eac1f48f0d08692ba62e585b495cf03cc1cd82fa95cb15c441f4ae381e62b860e780d695bf03cc560c1d101ad298e936841124f5269624682e093430e6c1cb9256908b211441a429380c60a4a4cfc5db0bd91f66226844b21290a4e033851482e701440954013837e03f40b9400b88fa193416780e1089a024c39d878b0b3a10c4219800b00261f640b7829291cf239c1ac88e0931b5144048497581f203f484547a380ba1e8a4aec0550069256e10d82a3143d255e2f289518dde1b2a4a3c1d3020e053249ac4fb09160b82418c4851061159e2b3884d0ff21384334864f0d461c4248ec2b511e703c405741a785760af40d3819d056e0b9c037834f04bd234e2bf80a9036522ae42e858f0fbe4abc38847e786ca1f9a454caef06ba34aa42ec4a70a36131a427c5691099211e2ba870c908715d41b448418dd60d2a41fc4b507dd04b60808180825304b400d812890771adc3864833895e0da2418c3b506fd0f8e32b86a087b30f6400f83e2905f1afc386482d809e1174415c3af07b520a62c485c0904f15bc25783f0903f1b3c386481b895e0d3240cc3d106992056378851686e312b41b843b18d8a0fdc1be805507620f6a408c4ad07e119463348650901f081c1cf4805901216fa401c5e30069200603c807d0aba12a498987f68fff048c1a647fd8bc6178401a4205895e0e420ffc20503fe035a3fdc2f507411fd648e835312ad1fc626f87f88fdf0bd434e422184420a623edc07d00f61f6a3f3c1e1073d1f7641c86f48fb7176c329455d895215723ecc07d08fa165a3ebc07f01de035a3e9c01b04851f2e2b883928f930eb416d47c7809e02b23e2cf071a920ebc10a47bf80a209223ddc7bf037e1eea3dfc7bf22de071c8e747bf838a07040e491708f77070c0e0919c8f73017427686ab25ae04fa3dbc57903651ece3d9900701b6433a3d9c0e301ba3ec23d8c56d0aee060c00d80ac8f5316ac25a83908f43074c08381808f3f1984235479d8ac60c5a3ccc0910eaa07d23cbc1d302891e4e08081cb033606023c8c6090c1e1b2a3c7c69706011e362bd87878da21c323c2c07f03611e0e2be870c8f030ee41db86ca8eff01ec166938480d301a492e477d8e460f6a39fc1cf0e7d1de625485568ee7018c0ec80d68ee30144971476d91d64df23b5c6590e191da617d87678606196c15f476583ba4b123aec4e5028d1d6e02a83da8eaf051c01882da8eab4fc43ba4751a82607d23a6c48b05b51d2e1ee803304911d2611282488e8f0eb41ed474580660f723a1c6cd0e191d0609d88eb0ea11cfe0d1820a8e7b0c4ca03473586260e0a15bc2b70e191c9e2bd870c8b6312342d84725875a0f7a391c3b307621b2a390c5690b7d1c7609587198afa06ba19cc1470de20cca198c3310d7a0ce22c9c05f0b251bf60dc93508a1f143c28846fb80f6513204bc2d1012d1aae23d93bc8d27019c99346838d9a4b2a33cc05125bd19de0dc8daa8ce706e46f7467185964fa2336c001277119ae02882428bfb1c0496745fb80024ada039c05b00e505ce03c8172812b01dc04a428f80f60a3a0bac07902e905e603c8178812301dc048443180fa10c21f4c06107d105de03c817684c3017c130425b80be096a09fc05d027d04ee02e813a8273017409c442f80fa10ba219c07d0865024e03b8092852701ec149443580fa10d2148c07b052117e641d87ee8bef20ec3e345f590761d922ddc8430fad165e41f85968b3b20fc3e4459b8f721ea22cac7b90f2d15ae3dc87668ad32044407456790221fea2b2c8110fe1142e40887e689c720443ed44e1905a207a26fc82d0fb1137641688148883211c22044db908e206a251c7b71055126e3db88048903200c414447390062062223c827100111164138778802b210400a444390621aaa220c82f0d55005638e8014887f017c339422b8dd208aa14ac083052910b632e92c8884f01449734425810a10fa059c07f016502be03f80ae87ef1b3c2fb426580ca09921fac08508810fce042844484d30194134426780ca099a135c06504d50a66041829887e31b4426e43ef8e02159a1c9c7010ad10e46380856486ff019c1f8414580c605120a5c06302950536031814c815b) (q (ReplayFast.packedGroup 6 0x3f9c275907882af018c43280670a2a0d244c588bd1b2e421c0ab896b10ee034406381f1042640320abc0631fce0cf443b893702ae35041cb900c9b2f219403180670a2a21dc03888c496f71a2430f48bd80c6019c28a8065248e40d48c4815910ed0d2643288bd00c6019c28a8065250249d48cc923509d60d2437386eb132624dc12a88c4917b034c0688b7b0b6921b682b81571fb1219643288bd10d935c669e8d711f82018c6c6c14f1fb135c603190011a7b34f40aa815b21fd34f6890815122e524e67f1814f1f9523460118017025522f606980d10b661c042da854309fa1b3449c8d3d11a235c42b888bd0e1935c6013801707b635c46cc806700c605546cb4d7180ce35c245ec0d300ce019401380170cb219741ef86890c3e22f46b8d0751abf0ff483648bd8cb2031c33083010cba018c01180170256367445e8d9b1abd24e606980d10b6a150c27e80c70046005c10988d1127204ac8a6493980c641540a8919491a30cf46b88d8d11a121b643280d1018e018c436854324fa1bdc49c8213067a46ac6b888b69273219449c90849b53135c38649399b52019c6d6486da4fa21942a586e900ce018c28b86c500ca187443689389b5b05546d1c40b23e924e60118017025624e46d4815102aa44ba49cc0631fce368c806486d90da034406380670046005c1098397067a04ac6d690791a8224e26d6c0671b5205448ac9163062a24e630289389b53019c031840b234d368e0a78fce9a83018c7f3831520c921b603280630046005c81a918902a204ac8a0486780ce49d2432c51901a6034443d888710da2104432834b0dd216d443383651a81219e931837310cd3506390931090db21ec4438519002e009437b8d411b52219419e886d0492368c692887f0db636ae39087149b53221c6d486df002e009412482431a4a197c43f85bf100e4abc38886650cde1a6c4414da98dbe0c4c03380650b7e201c95787110cca187c43f8b0b0cde220a6a0cd4110b51c86390884c9b470dac4334d9d802e009432e86610495345668a92f69b3705540ad91049b33105c8f64d97881646926c6c8b110b6019c0118017118604ac08c8d8588164582468c06700ca018c013801720ea3f8c81983fd116e1814836854311a235f669283de9aef18147de4d7180ce019400b80251a8209241218d2500e241d4819860504ee412432382f5137135960338065081609e491e4d639a4a21f26afc0651abe3ffc1398ffc9abf09e414091da913321841a98866911b223444c4d598ae61c326aacfbf04f244f2585c017004a2c2c19f4d4180ca35046a1d20904f2407a6a0c06504e609fc81948cd90fe0f9c43b48b790b6231409b88b6917b03440638213117a216a465c27504e2484245ec027002e0f7c03380651196230c46688d1117a0f1c0f891ef23ba181c8f54d3d80c6465482a815523c9349603380651a47177c30e4d1d8b7e34563f588068e4f19643934d11821a040c0d64d0f82560494685c57d06d13426969837e8f5312341bf479581aa032c1094789875e109233ec0fb032605d22b1c563265119c6114826482f315540bc4593837e03f409f4481877a1b2a21cc2cb04c10ba602983dc85c7068409642dd8ae210e43d4425b80c2181c03e864d043a0b742c9825b0ce21e2417184a30cf90b7616e828f0f2a4f94251946305d219f216ec2df05ba120433e4d0586b231a2681c1af0f6e04049944cfd89120ef41fa4cf983fe3312583c4e10ff124264848cf913be04645834cf9822a046c52f490994362b4c08b8c9091332154439811b10c12236484888d02322262484c117022a242267ac4ad19c31bc43654cdf878e132c3f287e909ba166c2f686a7062133162bc85d2972712d41c888310a2d273e38581af035a012c057482b87ee0df402a882a938b1bc428649638b12155a4a0c66101520af249fc04f0165235e4df862f11b501a603488e517c2235c46c86351375235e03486470c5a2352034c96311ca2f840d38b91019e03345c986e7071601a446b894113a20dcc49f89c691af033c32288b911ba0dcc46b893f8d1219a49324069805609940678085010624fc4e7806906e6493c4e286890c9a49925c9c96311ca2f8466f8963172619141a988b49727069c1a58b9312c723945f081a712c622ec317864512b2269c4b348e599c23314472499b822e131a4c7c989131e16244cd49af935e42bc22590a8935f113422791a0934f1b9c1a5499d935e26742c789a6935f16142c889ae99e700ac1324cf1819e033404280810d7616d417e4ce186aa33825dec5771779110e221850b098933be32b870c99d315fc23441a7834e0d0a5dec659177933861a988e099bf0d4c4934cdd80fe020c15e82b90cbe2eda5f0c07f01060bd45f048fb80fe020447d4cc586be23fa65dc08f0852436a658c5750a822042621c67f09031204a224c21a236063c8464bbd810a01fc2344b7181062ef45b8818f0326447a5b8cbbd00fe020c848818d218d23ee2bc8207035d069e5c8808500fe0064041802b0d9a09945b8871d07360e5c103800311f632c447f88b5034e090c4708c21046a2464491828718861c342bf8573120e244c21490e3054a492a621c9150106197432b8907124e127416f924c9843020c62141a7872e0e6c0418c21034d32c6042871d072e000c1cd86cd1962) (ReplayFast.packedGroup 6 0x3fdc0ce8fae88e3019c72c823d01a6034423a849308e2125483c9073135216cc2af8b0a8e83019c1a4907710e2130c103834689870194033902f00c63f7c06880c700460304105907907360e5c823905f20ea03b423a809703023fda21fc6f106750d2603380d1018e009c00b8349098214b4261906907b61d043c7843f0aee08323c7c06700c63f7c0a9851901a2008c3c7887710f63fdc28a85a103051d061a484c1004e005c03384c320d20f6c2bf843f9c82019c72c8e5c8693019c0318fdf02a6044c21f83491f5e396411e80c7002e1d0405680ab0cc21c34033845f20ea1034834478f80ce018c7ef8153200a063442a474180ce018c7ef81530a32044c43988770afa20421a4c06700c63f7c07c878f1fee06fc3a083488f1f03440119328887f14640338063104e25f428a85830b4202dc4bf8539130504d60339075026a106483b43498082064c08f42d1804e005c2ba8e4a826b019c83a88b1111a018c7ef90511cb208f40138017069204dc0a78135200a17342e590790e1a0b44330865f07ba39da168c47500ca019c81780c7110610fc16282d105a6411c4d0878f20f510fe726806500ce40bc02c802527a6507421f8d709c9b019c012807b1ae30a6481e4883818e019c00b80e101da3ebc82380af0cb20e6c180443f843a0b2c21f863504c121c603385cd1cb208f42a38e4c869322c46b885750a8e019c83a8e59047a1c3473f88710932220c6cb834920d2112c8394e7f910a196432188829ae3019c72c823d1ae215dc726ce4d1ced1dae2bb876a9ae321cc0338027002e21c41ed83c320d126ae1be86c5069922c6033888d11624142274c4e90a42149c05b89aa9163139403380631fbe396411e80d1018e262c83b854b0a9e02dc73b907509aa39fc80282130e1a0cf44588d709cff053c2de887a9cfb15ec256834c9cf70fe48024e7780ce39d66af9069081e41d2739c1e10b06174a738c06700ca1bb430e4e6f858a39ba6afc4031abd261e2c180d301a2019c031802700461b0435b870103763574995851709da19b44c34e6f859640e23a8c1550ea201ca736c41d251539ae32b8e698bbe0df2700ce0122c1399e03380630d8a1ae428b4e6581ce1c32731c8d10e191b6636c86f48e5b1cb42624e6180ce397611e870c9873034c0138d5d1872000a72dc41b24e1265e033840b25c1265627689950c86265a709ce13083e4a32709c4151c25395e7bf84111ed538f66cb870c911b38f4205888d1c7a394e0338e0a90b7216c90e4e5185964f82595c1c5165538f64468e3c9c9715dc1ed4e438cb61c321c1c38320bd38fe725823a91a3009c00b86d10d9e0f7a446c88d11a238fc7214e4d9c821c323a7c74f00dd392e0698065004e3574724c00d0169391e83e844f1f6538fe20183fd1c7e41b2721c8d1111a019c83a840f1c7e41a2468c417111a234426c8067083a102c9454e41804e005c1ef865d07b538fe26c88d09c7b019c9704e3b880a4a52718d077251a384e208929e9c1f0c549444e0b883a107c94f488d911a019c8b080671c0310747e3488d881622347e54d63910a1bd431886d310fe18f46b14dff8bbe0fda6fdc6c50d72144a30fc2d11655186e30f86b90c3537de06880c7042537be8c8815523c5373e1ff926a8943100c03384a11b9310748284dad9b5a46e40c990cc9b5b065c0c690ba8943107425048198af6206242dc27110b5128605b84a10a7214ec44244a180ce100c83b8065205e018c7ef8493094202dc06880c70a9e13946d69005041a084c1cb905f038a0c5416880971fee06740cd8faf1f8e01dc07c94069b5b02dc033840320ee15440318fdf092e103c8348ef91f8e053c442887110fb18f41e8887c9b3b1984054846c9b2f009c00b86590cae0f72585c70d0693034c013834892d7034401192b50305219e2b7870c90c3217c7dc8f9b031e3eda42fc85f1f42064c7f4485f832e06347cf413381a2031c1098132869319641fa41579a82414205bc0b70692055c42f88670a86218245bc06708064142446c0671119218606880c70426019c0118017025610744308865029e22362018fc690cf03440ab80d30b6a365a432c06700c6100c7ef486180ce100c802485f82ae365c36680d301a216cc380887b1ae2125c9848870816f219445b886110b621ec19e81570d9a019c0328023002e25ac6b88d97092e1a8434c887116160bd405b885f0e1a08cc2bd857f0256223420e8fba90cb22dc1a586e710ca21fc43380650c0a48d26ccc65706f935c643d896b092e1964438413380c635c2098c13302624e0a6a0c4050822499a45bc8b711871bac19e834a916f0d240ab8d41080622c637b806700ca005c012841d205e22c4323863504e609dc80d904704922c2c69289b89163019c0318fdf0046005c45888b70a8604ac46181191f8d365e0338403083a41e26a0c157069621942018866950b197c38649378232132a1a4c93702ae0d240339087080a4a924b5c87b093e220a12bca850e62095c2cb4937926e1ba44c54937926e25ac4c5cd410a5214ec4c54d4190f6148443b496b80ce018c2568512926f24dc43d852d10e524de29a853b12fd219606980d10dd216d20abc15710ca0d261a488bd8dd21be21a4c0d301a216d20abc865254e018c8d5886502ae0d240ac852110f50d260338063210e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f403b807b0ca2194c41084e30ebd1d4e1038cc48ca3176c4a945958b2a197c32e87528b2b16544bb866106be23ba2cac5950ca21d8432c835f11e91d86328875386be23a2328c65b0cc225e22cac35f0b2a198431d88c08b2b18ec45644c78232131a153c651124a0a9c3a9807d00ee197c33085948ea7237c16f88b28ca301f403b86590cae16564908905122e115e3ed882109c60f1422b42a780ee01ec32889250cb6195c46f8921122e1f6c4118595054e08d44594651924222cc3a988df116601f403b807b0ca2208c410859509c60a9c11a89170cba24143afc49908a9194603e807b0ca224b23a9c65f0cb6245c31d89248e8300bc00d82488e6b0e6c10847338e16196440883d88e5f087c13446d78d8e187233bc48f0b3307742d94439843a10e22cbc35306a2283a2c6c8a906a20d5c57c456386c20d8c5fe41b5836a2c9c8df455f8aea0fc2295c0f30ba913a631c827489871bbc2ef861689434b842058e0a84eb191c3218bce807300e413a449b821e158a24ac4af07dd11d6365872308e3179c01a42d199920d4c6bd427581b626340394167820e4cca09fc13f02ce2adc11b8ac282cf08cc11a8ad2827f2a745578239153d04d617d865b06050476079820b04260bec18185791c8503ae07f831f0289031e02780aa80b3147c292852b1bb5005e00b80c700c621947f1401780b2102c00b40e58af60d3205bc3f92109025e0ce80ac802f39dc23a8135023a016444680e5012e05440b38017016e03ac26a88d100ca40cc30289bd0c8638f44dc40eb82a2005c05b80f9022617fc0758d9708e2402483e8479075604fc65885cb132a421209fc0652066153c6fb84e5072e0fa483187c1038a0c5496a813e81d7054400b84d502ce398a00bc027002e0f7c07585df1a4a39c437b854c82cf30e417540eb80ca03ac4c08119123502de37b85470a8602dc276816713221904462416780ca34944c980eb8c0a40ca04bc13500b203ac0b385470a86025c05b4167823a04d407586f701ca11d41e0851900b2019c0318027002e0f7c4398d25119a151443d80b70b06145c25284c50fc220242e24139872a1a82075c027002e221407583df02ce349409c416781d604d446885511c820b4441d40eb910a039423a81350a3203ac43d8d6302ce20f2072c275111a053c09a851901ca358c41e8569110a16e42a784750b7e160c7338e71027318c443f40e584ea16e4446814f03c2234409a811d00b2019c0318027002e1bdc05b8583130e13b443b85430a2e0f6c72084b512d61c3407280c7027109d6446814f026a047402c8027002e21ec13a86f70a8a151c6be88cc84eb22340a7887b03720f0409a851901f201640138017110a03ac1ef854d10e6139409d87610936128424a86f508fe09d42cc44a18da61b5c692887e892b04d4446814f110a146402c806700ca1bd441a92af110e1c44332861b0c0221fa075c87d026a146402c888d0226019c0328027002e0f6c74f854701d6233444284ed09de186c332888709271cbc388447588060162238c0d3004e116c1fa430184860dda176ca1f269e2bba13ac4a90e5906d60cb818d2181059e2b485c48273044c42f81ab10a904d64cb8058823b031c45b905481d732c443b40e5804e005c22f80ea818f102c02c409789da21da02cc09700ce016420e927080b30164729809680b3223404b80c700b1037e0e38138818f031c068806700ca037c0a8811d072e37dc2e5841d1aca48f492c92a1058a03940e387350ea5047606f806700ca10746b2923d24b24a2416280e51655037e033806301bd031e03380c7023a234472b40c78736019c063811f882e39b2063c0c7004e005c6cb83010cc2197c1ee411d80ce382c1cd8df70b9a398202cc09700b2019c20e91f280b3025c0338063036a047402c81b901bf10748d24059812e22340ad80e30076019c0328063026a48f48d2925901f2037c13a82c50e621d4447585b90cee13a494f885100b1047609a811d036a025c446806700ca018c938923d234a03e408f838d072a383c73c411f80ce047c8e980c705f60c0c32d80671efe08f406880230e1a15cc994411f80ce019491e815b0226059c0d58d4d10b504760da8097111a056c42a4059837203e40ad80e30076016439887330e6e23ac2cb811d088a19dc08f81f509ca13042dc858d016e15220dac88d01a2019c011818b031a04d40c091d2826b107404b40eb89aa0f6a04bc067111a414409a8097200a06d483a85b900ce018c7ef81b901f2053c09d8da50eee396411e80d1018e005c07581f50316065c0c68faf1fee02b405587b1257506d603380631fbe22348288135012e40140dc80f9029e04ec6d2877720ea03ac17681f50316065c0da8fae85db16f425041b581d6019c0318fdf037203e40a7813b0ebe1ca496a8065205e031c02c8017015611c481e82ed0556127c24a904710a60b140da447181d6019c0318fdf037203e40a7813b1b4a1ddc032902f01a2008c03d82cb0f46124c0fa8181031a3fda176c0c7002e02ac14e806500ce40bc23882ab2036411c13782c501d20bb2049c197012511c60638017055e02aa1a4c07b043a0052049c0dd0125025e033834920ee018c7ef80f90e8241d46fb806700c63f7c1cb905f038a0194817839b208e0b1418a84c301da11c4a03809700ee) (ReplayFast.packedGroup 6 0x3ace33487109d5f16242c78a6a960f08d44f64abb960e193a229c42908a526e64dc8aba983b30741af8c6c9d5b0f0c94a9293089a43ca755c1ad035e012c0954ea99cda295a752c37d00aa090a751c0cb0b693a8695886f49d3f042c0a44d159a2a16fa74ecd6b25513a6e2438f069d3312dc3654e9786961bfc374854a9d2b0074017812a9d270f0c24b852d261e290a748c7f70fc6290a747ce631d17013c0d84e898956161497b4e8780aa4cb41ed4e85890e0fd2741c3c325d93a0625a8da49cff046461e4e798bbe0de273bc6571bfd39c632b837a9cdb12a4214852d0786125c262845309be1f92733c7f108a5398e0d681b101de02ba5d6c01d00660f6a4a8c6cf0bbe254244cc631175904ce099889884b749e4941847d04b5316e29a8dd2984f309c62d4bad8c922eb271ed2e50a19214e2bf865d014a214a6c8c5391b211cb639686f4997f38f465f852d193138f629c8533191d374e544852d14cd01666e9852d0a72299c02c8dd49ba7374c2998e3c9ba7374c2938dda9c7b14746f6425ba5024a0c8cb9273246649549289279038e096a61cc4291871201624b8e3c8fe715642c288048ab716fc3f9855a9cc314ec2908a149cbb397465b8585195539762c785891939159e21485669caf190c3248b689ca7031406682130e39393629f852714d91e16040878494e3032c17f4a4b94e210a45254e4b835a06c407782129c8319944604cef8d9e33ba71fc3d1075e0fd271ec585100a4aa2709c2030741383e32b87429c171aec26786f89bef178c2ef8d089bd712b42a183689b4b187430c8d9d891a0b6a2b3c4ab0b22159c2ab4d978cba4ad26bec3af07e523c625688f09ad717e43fb4d65a52e4a841ff908493730d644dc4d638cb21d0a4c1c58913052d1611c8237168923c62a188f098b7316c63e4d5f8dde179c3654d4d847208dc5a74af395e62fda69cc4970b7d349611c8b429a0716446f54cf5846a2db2678c6ed0d9531fe1198bc2967b122434f4ac380aa01441a643018cae0c02531c6570d311fbe32b8f0707e612243f783009093298c4248c6695772b0c5fc49a9957626a255ec239046e2cf24d4c9a915792aee1ac83611575270e1b089c298f326c47834c2786b2309a633c6750db61c42613c35f184d316e1ad8bfc987331cc1ad8bf0985330e41ac835f185130e65ff835b18fd309607780aa96a3045c5124b3f89121a62595c23317552b365f6836315992c9e0a28516961708dc5a84af98b1e1c42579c36315a92bbe1b18ad28dc7032c17d869e88830c1c371844090070dec1fb83d5100522ae11b8b3e8ad315a42b2850b0dba129c2c788aa95d7176411883f695d3152c37c4ad78c922d5a565c4b513892b0e1ad8c7895770d7c55d4abd956e0d6c565448187761202180c033003e0c024d8c0cb1361298e2ee86750c9d26a61ae89a893bb0d7c55e49c386be2b0a4dec48901ad26e61af8c2493630bec43949a986c62fa2180c3bd075e0c024d0c04d0159265e1de85e8932b125c22949938dda185a4c8c3b5090a0fd24c6c98d06c20d4c449498d911e0d5c47e489b86c2226a4c3c11b1001234632486311791233646888cc9307163c6f247ff8af60f4c3ff498186a634e24bfc02f05351e66103879891c7035447148058f5e20124becc6106a231d24bcc3531aa125de1a98d3a92d70d641a98d2e92c70d4c6b5495f98be0d446394953860e0c424a1c4b7006914de08c8536924b0d1c78249218dbe0dbc389491b8062007c0954905909a1c4247ac35715a123c6374850c902f142c40b48ef9a9223a61de83af06f9238e14d80331a91237e0e98107030523461b0835915f9233656d835d18f9231624486889183177c45948b78db619bc38848b38dce185a458c11b023227a2456c4a912c522ae26284f107f216fa454c4b90d952236254855d260a1312443c4b902822052442c11b02322772441c59124c521fe531905690fb170c3f9c7f3100d21ee00f824890ef072c1d0487389121a72297c52f099521c61a98d8690ab21541a983591a55215662e835118dd211642286f48cab177433a865490432154410486584820dda429c3d508d91ee642987b890b70d4c4ed485586c22bca429c35906c20d4c575485198c60d5c56947b98f72208e1ae835115912086633835715ad1ee6565835718b51d46071875084b70b0c12d47998af2340a3bfc0dd0f3107060e0877e8e67195c39947b18dba22aa3d1c1c70f711cd607987348693017c1a4479d8816357a3cbc40b1c2505e60e181788f1f1b4467a473f83a22ba237dc0ef0e7d1aae16686fa8127018435540418082024a39ec57f1b39181e3748cf08bfb041c3cb42d7800217f2033c0790e0201f476b92e51daa01ec765945f1d920b5c76f86bf0d6e181a013c701030e00c49bb80d51a9207540014023804a0a6c01180d126564ebc03181bb05ce03f4033823d004e1c040698d49016a11e471f806503de0b144c3825d0b6e13940df800327ea4eac39e838a8937075c24d476183ae1e72271c3dd06d1115e2718457054d181e30386210fe9165624584fb0f91115e1af87610b2a01f403b878f11ea195c22b88ee8f1f165403e80770cbe196c22b89b08ec3270c32d88f08ebf12742df465186b20d4c4a144e3854e138c1a9895e89c70d4c1af84e30cbe238a271c3530b2a)) (q (ReplayFast.packedGroup 6 0xf441fc81f2808f018c32b8047014215fc738804f1bb506a617a829b057503ee65f835f0da5028632b8dff071a01fc347818b0d9e1c3435f802301ce07b41bb882d00060e541cb823b05d64eac07d81ad05ce51ac0db81bb01fa06a42dc81f70eea1dec9ca872902ea19b4161829d013a0aec1778765044e0282161d35f0e9d06a635b86c11df2096402c93310a2503ee416800326d23c5c97480a905321d3a023c063071a195c34786cf009a519c07d8579040e3b540d482eb01ce01bc735804700f6068417381b702e600bc07f824303760a7417a805d04760e8416193ab0e362e6c12fc46f0d1903ee02680630cae03ec0d4857f07b600cc0998242835320b432b86cf0e1a039c09c800281f7195c3678e6b01f606a438686c10d6e15440b98259006203fc02c86930a2503ee73580630cae011c2bf80fb02670bd435040fb8cae04ca023d467009a0e3432b868f0d9e1c3438081f301ce01bc0c8804701f6090c14e80a905ea1fbc11d8003016a0b0c9bf8397075207bc0d693ab26d20bbc07b83490f3503ee0c8838d0316087c0f782cb1e2e06b417383970686097c18980fa9e2f00cc017870126524da406a89219aba000a465cbc712422a2c038907e8267013478b40639196018c099857d0cae1b3c417837682673cdc158823f009a232c2be80631cd6195c1be86c50bc20d3409081329e6f013403186570486178c1be4f35895a153a799c6c507251ed606487b49e630b3407d48cb9196195c3678f149e5f1c0476a40fb869e03ea796c70119dd3ca6245837e9197232c32b8f278d9e3562697c6311a69232e7968f291a5e3c9c0318657009a090c017809f0afe118c6a480d51195349e6c783671a4d3cb6794804d1e4e018c73586571e2f02bc19cc0f11e2d0cc619c83309e570ff483b4f278cae3c9c794c0631ce135663808d589e4b3a141c94d3782fa0fba697c6570bc2018c1be4c7586a631d2695c8731e0d31be63783531a5634c46978d371cda34a2031c65700c637fc79286571e4d3bee377825b0d9533ee77d8cfa9e4f0ac43504f25a8ba1a8256bc35315ad3ae66ae8ed491974ca475c426f84de405446591fe9c9b14e47264d4b895e3b72647cc8f06a6352a791c10b0d953c8606483869e2f344434e4c4b9896192478b427b84f649f26e4c4031b91018e031945d07c53c7e2bf8cee9e371bc44544f178c622d22625cc4b0c6a2d3a781c35317d1096e185825a9db30c7c3654c1186a63042701cf1d0e1934ee001870c9a23032c346498b896a3b72369ced918b509be1378f0280c7380c1588063105a2cf471f44fd8b5e12bc78b425b861a00d2031ce03055e17c4158823f009e195c3678f1b079e018c2598133a5a6034e346869e80c73c7c027807f02660bc478b83470a9e3c34031806501a6262c346825a85270a4c914828120690a4e13b8279209504ce2be804f00fe0d1c07381331e1a0fc406880d30526068405d4133868e15f4027851909b204cc76e834700fe1a7c33287a917c6099c7718017006a221c36981ad0f2a1a32099c0e700fe13f469d86cb033a344409980349e371b3c32b8e0305623c7c0548f1a9e3f3b5434d8f1da642000a78dc04f1e330f6c1d6855109413a8636a8ea09e2f16bc2b9839302fa16d4247869e89271b542494f159daa3c4e1a380e69c07380c788c57d0cae1b3c777c3471cc934ee7778e4a99f734ec1b98cfa9c07013c05486571bb70f6c2f083f69ba739243864c5b98b6374c29d8dda96fb49ec939840520ad248670f8dc50852380a13dd27f0e1e497a137c27b04de40a23eec6ff0dd60cfa369c4b9020e2df428b86d312420d4442587dd171d3c3e37884b9061a1b2a490c71312421c42786c57d255600d409083f09b272df41a8835916a92df65be8b5697c7364c5f186351c65364e78683590c922db25cec359173910fe33b85b30b5e076c21f4d919b220d6465f492192420dac672858919c525e64bc8c989b2336446c9852d1b3d36462998d909e1b36bc3188da69d5f285c2c88a1494ef3abc53b859114d93c2e5408a758b0a29d2781d2251196410a780c30f0e4531f6029812a92ef25dc1ac835118d525de4bb8c7c9dfb02a46744efb86de0dac6764ef78286205277ac5790e85040e08181050d953bce0e885b49de3073c1c34ee39dc6489413c90429ddf07440d6479f8afe1e7a199c34706653bb699481aa9dbb15cc1c84e93a6523b72639c3531a8931be63a8c7318da31bc2c48e929dd312f41f74ee786a6362a772c353171d2df61a98b7c9dc709dc14090289dbf125c6434edd82e606aa76ac5790e1937566ea85351da910de21b92c09db711a421bc7c5086e4b3276cc5330a7e280252cc5330a7e296276bc6ed0c3137566ea852914cd3b5628e8a729da70d1c19b4ed1875a0bc2767c48915713b2e2c88eca9d9b0d7c5af4d958952129c6ca4ecb89564bd2764c33f069522ae11c88aa99bf046466f4bbf8c822efa763c5830ea51ed606585b681f703ec3da4ec58dda1b2c238c5e508e13b0e31f8bc69d830f2c1a644f3a87213ca75fc6ed08e9211636a88449d7b19642364ebb896e179467842ed85860bb255cc0851571110e1e384429d73084c7554b0b84722c2a692c2371a493ade2a1881099eb31241af8cca97ff2c2c1af8cf496172c2c5ff4eb58afe358a6f5c57d1bd5) (q (ReplayFast.packedGroup 6 0x2c04a873b0f161674148816d086534be1148268892b15bc24a472b8dba1caca144d2986ca2112693c4a709e1338636386b9066d32fe37781d10d8e0cea63cc1dd071531d6116829a98df184c13341f7829e07da61cc6e918711e7e054879e90470d6441146fb872e1bea10ac56d0429011e32f8046906715bc4194c6da5ca000a12bc05f04ad04c602e813088cf01749df446588ce1c2c23241f7837207da179c2f301ad312e2f282da9873151437c4c298ba215d42bc8128984f014c1ed4c1da29e415c0a89196980f013c02981aa97c70354344446b80fe021423547978f2e3cac8374b3d9062118a56bc1410a263ca428849b982820cda4d8d2a50816421a4cac25b1e35253e1a78555129d264e1f686811325232e2f083cf06f922b66ed837a8f6f4e0400146118c221b2a3a7c2070f6d0746377861c81f712bc2599328804b03ec788802481a30fcc00140478bc608fc1fb4025804a011c32b81d11bfe08fc3a781d1115a15fc32b8dff004a03ec02386cf068e1f4c07380d101aa0472456c0250cae07446ff82411cd603ec367834701ce3b5478c46e3875a12820e8c0fb068e1b8c0738f1e81a308fc120857f0cae1b3c08e80d103a23bf439e8301079a232c6a446e381f60d1c32b86cf0dc6399241fc1cb26511f4e0d981af020205ca371c0fb068e011c2b985790aa21b8c43f8cbf17c60d6463746e38cae4ba463e85a101aa1e54776466b9a4e36ba2ddc0d51e0e000a1dfc4b7077d1686346869885cb1bc474c42cb85360afa0ffce91115900963e98e6b05ca195c6ff805503fe03ec36783a904861e6c012802b1e2a309c78982cb1c990b963e98e6b0cae37fc0ff866b01f6011c36785191d0e364476a87011db6173a10ac5a1107d07fe32b82151bfe39ac02a86cf05ca19ac0238243004a00ac0ff44fd9a7a40046c68fc0859712b475f41ff9daa4c7c0ff8022842b1b3c32b82e501f6011c165821525820f344d88eb885971b3c32b82e51e5e13f20c4c23b0596062227ec65701f631e433580fb0cae1b3c70189950d390d6e5ad83c316b10b9661482e501f619ac32b86cf0fa639ac6ff83c107a20f5c1d4879b0486009401586e306b61c042578d4b07263afc0eb84fd027a16d21adcc270b760d6c98b8835255e34bc1b58353263a2fcc2c48bf08b774c5c41b85bb180d1f4e07d87d3184d1b8e71f84890dc526569b98d3a8b7716ec4dc8c1d06be30e22ddc5bb15ae31d42dd8353132a31b256bcd29132a34c2454c6ed1151073e0e78f2104250b9617280fb184d183e670928686634ca40d74301810a0cc2172c2e501f619ac02386570fa61dec23486571bfe1dec73583d50486087c01580250f360ea41e685df0d9e0c0456b8701182225443658ebf0682183c2a48b7c8fa7312c07d835b0fa50c061808b3d1a9135a63808d68985303ec6144d6984b621ca161c23b00060b0c0f64c079e06301a697c35917cd34b61a98d2c9a23031417d4ce1a5321c3c94d4c118d763a0256bc61b1dae0a32172c2e50cd63cb23e9cad71a5d0b9607d87d3027a19ac023865705ca11a255cc6490c622f623e9c0fb26e604f43e980030cd633ba465c17f1dd121ce25a8ce08fdf1c3474681ae8fa70c041fa477b8cae1dea335c66b07c51dee7358e871bfd19ae33580fb260519ae33583e28eeb074c0a346d380aa0df2335c66b075215f407d8573008e0bec0648e928cd703ec32b8dff0c3f298c68882fa8443195c1fb413d81960bea07dc0470cae1b3c07d8579040e3b540d781b3027a4b743fd40fb808e195c07d822105ea1dd405042218d9e195c2be870d0e0204f410181fd0312088411d82cb000621cc172c3011a910b2e9af82e5054201ba110c7010cae4e040018ecf0d31067e161823a827b1b3c38686bf004604f41bb40fb808e195c36782cb01f61c340cf81a585ea4e420cfc13d03fa15440cf82590476062436982a1044201ba0cfc7010d6e1b0417c9381000609649728ab900b2121c286413d835e06cc78b866a81f703ec32b813281f7195c350861f0596067c0d281fd03160e6c1cc80fb071a0ea4a2c8551027a0c4c3bd479b8d8e088c752477ba39a49448a78f3124c104f6a23814520ae47349199251229e49848cb81510279187e16580470cae187c17a8775847e1d3e14d82bc8c3f03ec30f472983aa4ca230fc2cb075205cc16583a90afe15cc02381ab265203540eb81d30fde154403187290c3e232c54b8a691d522a02394ca3f06a6288a30fc6570d32187c3328a770925187e32b83b10d321a3473586ed00aa0f6c1d68516875300bc3e942cb808e195c36780a105961c342a88259031207b436982a326be01ba011c023035e06cc0408f1702024b74029800306630ebc01a42cb8596067c0d281fd0afe195c02380a101f6195c1d485511bfe298c1fb837b0d421b1c2f192e90732099c198868d028a123c3dd91972432415c91990ef229e49840a8827f01b6187a1d4c65707361a821a4c3f30bc20ebc1bb42ef86be3042165c04714c6195c6ff857f0ae60fdc1bd85e125d20f6c34680d500a63bb2113ccb506a635a2031c063225a3f340aa910683ef03e409d40a185ea0b02031c0631fca056c8bd4063829e0544805404780c61b3c32b80470afa1c3407380a1072a0f8a050c6cf0cae15f438687010006108c3f782d904a6) (ReplayFast.packedGroup 6 0x3fd42aa907081270eac23c85ff019a020427283e90f8630d4049838a81130e0c2ff80890aa6003c2ff8383019a00b4014801901020f7405d87c3186a024c0a240bb875611e42ff80cf019a00a41f484e5029a0c8c197861b0d122ef44ce905881270c4c19784391fda155481a4089875611e40668029085e1f349e8875d07d100462ff8383010a01fc016801901023f447ce8fe71fc2155423f81c30756004421787cd0f9e4f443b783e90cfa139c1fe8fb51fca3f74009c4d907bd00460428fe100fe3e7401680190021003e1c18061010a01fc03a802d0032020c0408e810ed22e4405d80930f76004c7e88f9d1fae3f9c7f0855508fe0eac007842f0023112422783dd1fb9003e1668555069e1f443e78011269e1dbc136817902ee022400786aa812701b444e802d003204c2036c0cf019a16cc61c85b680271da45c880bb0026100c84240138dce17fc042802d0032020c040847f09da01b47fc903f069e0b3400983e9074e41ac1ef889d1d5223c44c74013810202147fc8083207e01fc7d887bd27ca4e544ad8013203a062c33c818480db17fc03f808101261ef49ca806d01c23e7c1a780fd02f101b604987c1088e4b54276847f038a020c0408fef01fa15542c9806d06e6167a070c5ff01264f4423f81c500c201d404082cd011a4f4c0708ffa817717fc042807f00ea020c0408fab20c23fcc81d80bb1fb6023483240bb8dce00b400c80bb1d5204c61ef879c81770214067802d1242033400c8081017616cc2b8889d07c21e72046c1bf01fa0eac23c84ed0aaa1e8c04984350f7a1f049ca8f0925aa05e40ba842f02760a24145808b011a04c23b4c8c30ed224bc72889550c8222ea728c01900560924041808106d625b44818e51117d24be00c802b0492020c04089b512d223744978e51846e39423b4c019005609243b48f319e6222ea3b4c08300fe405c062827d0ed24112798c351117d3a0649589b30032020c015808112ce236c1248237202e39467f5834f2021303e47689b280db020c0408fef1fae4104049806d02f123b660789cc919f3e9c80882a520711d9e4c289b3010a00b400c897b07c20f24214906a8707233c1c18767138d22be06688ec8ecf020c81e808520e6193483d89b3019e3a043448bbd12f63cfc1e2906887071b9c1a5807f018a0064041802b0706230c124901b115e1d9c15c48af80fe3ebc041903d05463444457827d208d0e0e2ff81a70056099481780191e62020c81e827307064f9c7284383810640f410e80811fee01fc7d780cd05461aac1c148cf9e72189c00c802b1e6e233a79fc02d003225ec1f08429113a268a740c9d1136608f406780cd010a00b400c8081135a3a0405d85b30ae222744bd83e1130a0f248344e8181023fdc04290791d02163c4d189991e7b12d417e4f3ba0f6180c8174f3991aa00640158f3784ce40bc1398f318492406a460c083207a0214839907b0c9a271c46089b6900719744014f2f806600c41874f2d8cba0df2795c65b0e85207e32f881e90cb197c1eb88649e170afc07880ac99731c2c34c4c7f882e10742058f711e163dfa472cbe111c931065b08cb9046a2fca5a2cb4518fe3102727c3471c9d3c8601983de9e3f0d645224f0b80aa1c9636786d10e492c3e587811915b52b7e56f869894ef29dc7858a8a9e371bbc19d4f198f52145a3c1c6d10f05158627d828c87770eec2b08d488e8b00743a24f15864219c2789c65f07ed26564ca803495bf123c56f4005a47a4904913800521bd3c4638182bb05853c0e10f87be90cf1b44380886689e71b7427987149e0324841d780029ddb32c42ba85411dd3014c1b44eb9a5d6129c9804ca5895632923aac48f0d11189675c86250ea93b6e32e837a9daf040408283ee9d7f15f41a64eb9832e1d526d3c197031a42ca69ad25b0c0a48aa67bcda71a6a0dcc67b4ea98a8e1be2715ce2b247618049214e2b8c0a180c94e4c05980a425a5a7cb4f211d332684e9119031e44b2602d127031e444a5a7d10d031e44723aad0c9031a42da312c1932369188e3128755179e2f7c3118bd68c672f3c5b58239169d18ae1198235199118963198625179a18ac5e446378c6e314c1198c048c6f08dc11a8be48c4b189431b8bd48c6718cc31f86451c491d563aa8e2b0c5e389a3aac6290c7638ba0fdc6411c55010606e819700821d540fd4cf399e6035a436c86d02be05548cb4ea58752049274cc02f02493a4e01683dc9d2308943df47878aea1e1a746c22d05313a0683c855520e539c62a981829ccb009c1734e038036380a60cc3531831392e0ed814a9c7b43e40aa8fb68497015401a83cf0495380e01883dc9bb700cc0188f009b5f197c1be4b298c722ca26d0ca19142a163c5124d919c961dd60e681ac820f041c3ba40bd890a0ed405e4aff84fe3ef2523cd911b42291c0f38afe9b23364459081e5151536460f881eb13d111de24184770b7d363632d82ba9a9703fc0a44d3d83b2052a263c7e1098d17062c285c084970154125478b8dd21cee2a186f88b3b177c73b8e6b265e01546d2843384c6090a218c11709950b262f283eb0c390a4638085730e850a3e36486bd0a2103b625c8512812b4b3471e400ba5660832003c1cb0301001632682c908fa113400582a1000e0014218828f269e1f42005c44d0542193416480ed08fa)))) (q (q (ReplayFast.packedGroup 6 0x2292049c0050126053432488d8829b190c0024127924e191445a40938126239479880050c7e24641ac896c8127239404940dd848639da049c0cd018a082c00286f3004901d644e8029003204aa002c0051929003e2148abb0aad0016002802d005200640158d09001e00140628075003203340e180cf005a0b6c109807f010206ac01486830a8604aa03ac0cf005a001416d86e70e7601d2044c41d082e457203ac6e70696003c0e180190052049c43a81c5018a033410880cf005a001416d808500fe01d4040833f06260b1c28184f709f60bf41c387bb01ba024c07180892112426484f909312ea055423d82cd08cd024e0428081224644bc884894f225102260668387018a08440408a47029a4444049808906d621aa0a6c14d03090376042807f01023f247db8fb91f363ed47e78fc308f603740c7805d01fa070210ac279050244f20e2c0cd018a08440418b71223e216444b81f11141070e46181a7134d06fe7dd827d1f7d06160c7889482f30a8c1509134801f0014067802d001e30e416d413b8cc24ad2007c17911f6003a097c6bd0d8e185a08fc151228d0226044815102b645b2049c86f12060334062802900320204092820b112e0454044ce3d22110086205811e800b001464a80210dd6024c062808919ba0d2c00080cd0d9a047438e80190052049409a87430df200ac041807f057e092409d8d23010204bc205817482770064014871d024a0314181802b0102099c19383211cd6135443a813b029a445c2019112829b05341a78184829b020c5b8911f029a43f20c2c07f1666448c880814d82aa216209dc823128902260448093018a0bec13f8281003200ac121840b242d0386610910a811b430c8d78193223502260498f3080430084049833e8043008406680cf018a33cc049808500fe01d401480830102269c1a586e9011205342db868d01c209e490f9235230a48bc86e91c5245a48dc300808c81c3033406785b7071222fc45c88dd1176232446383671105024e4618068802309e4140827f23f9003e453836112550016007801107c6024c01582670022033c343800511aa191c4dd4005800a01b481b4005810603840428e2b00fe02043018601000a471a070c0e10c06180491040e1a4a61814911406d8c0a41ea008c0930022003c36780cd010a00a400c802b04ce03844618e49023a2e2c38e81250276228c48f896f11020454036413b803200a4092802b04ce06145d040e18022024c070813b02f1061603f808110be35dc0ba41778326431209dc093137e271c015826701062f844b388f7050e0612070c0c50606230c0bb40938022003c062809301c20c0c4618c9481c3003c00c802b1cee090c007801101262f840bc8be11cd6177c0e886ef0d9e033c066802d005200641a58321063a24844a8811d1c161c7409588751f8e100c7e5409380fe020c04986571cee0af460b40938106038404989c711b627344b388f705be0a1c81c4093803200ac46182430276239a008c00f0022033c0668021018a33cc691861b0dce024c3444185a07a1814812406d83ca3ee2008c00f019e0044346806d118105e6495835912e105de46b89cc82eb36b4602413b80fe020c098c8cf02623e8c14f8fa882630a84151901280db033c346802b04d23cec302806c825f222431a88a281c301fc041865f057902ee35e86d68127259c4728b988113021404086bb0c0e15b41c9400f8112003c0668093137e27044ac88c3070e25bc1b580190056099c46a8249205609cc80b40938112003c1c18605012618a446d80cd0056230c1c3826711ba22ec728902a8127033401589b3136a2554461838712da0dac133902a8113003c008838280db00ac13480cf019a020c04090251fda01b4345838b205623941a7894512660dbc4b4406d805609a404290310106022481b8601136d00460158269019a0e2c008893d136e272c4b0860506e640aa008cb91005609a406780830d1a004403680890c0a24ec4e0837312b10226812864d206d01b681d864d20cd00460158269010a41847f090311c560c5449d400f819a003c00886ef07150046008806d001e22bc049406d819e2dea008c06d01120044097800f06ca0e0c06680bb0d8a145c1c580e111860e1a070c08513a2268c4e3899909d613bc2769081085225ec5de89ad080636aa05dc61d0176003a036c06d0f3a0e0a05dc8af069626cc32088da81270d2c607406d913a00b400c83de80230e0c0168019002201b4044889d07fa0f7c7ee408980da0e0c06780cd005a00642d985b70dda04c425685410a2501b600780cf019a00b400c80890dda141c27f80930b6601b44d989a3017604ec27180e082772ef447640e1930a26cc1c1802d00320f844bd83c9080e41ba05dc5770aea1d9c4e34093810a01fc01680190102227410a87cb07c21be44c289ad12f614b47564089819e03340428029010205342da85b7065e15b479981d08023003c0428083010200447f7903f1fae41042aa80ba8023004400780cd005202240a280850646414a044c00f01760e0c0668029011210a4049814d0dde0c8c1a589c68127024c05dc0cd0052051404280810dde0c8c19781d10d8a0bf41a589a281130e0c1d58479001e17fc0668029011202ec21787cd27a250741f484e507fa0534189832f087240b205dc08107fa) (q (ReplayFast.packedGroup 6 0x41a07ac48f0b8607740d78653002e162c3aa808125f603d23e1c35317191d467738cd68cff0d7c616465383ba0e1a327c48f0d19170e2b985790ced162e0ee876501020e1c0d788fb0ae64cda2c3c6970e19156e27f8e4a801703cc00544db890e1f0a251c181030e075c1c84477a0da113483541e9935e467a0f1c1e303d22e9a22ac05312360f7a1ffc08708f245f4152918a85171e0416d422f83721d420f4c3c3045d078e1e3822e83330a2c0cc8117023628720ccca61022a324a0cac1af009606b2082c1051285023e32d8866811703bc02580ac801315bc2bd80090116023c0ca8199085238542a18de8833315ec004808f032a201426a84d70ade15d40cc8e231536125c0f192d91e0e459408a8cda83c7388c54d81e703d2078c78341e99c462a6c0f391f683c7035406592e507e600c400f912b23da47cc0c180ad07fe217a0ccc08f100a150c1b08caa832b37442a18dba811f002440284d70af615bc2ba851909ca16bc0478dc11ba23714255858514ae079c0ca8d0725ee17e440585c0832b371452b81e719160454897820f067a4542047c08b100a15bc2ba8519032a066404781e30b0a07a470e426d8f020bc20f4c635178d078e2558ca50fee1ebc2fc88092636387424b81e70b85066628c84e5150229dc54a84ab194a35ac98d419589ca022c40284d50ade15d438581951516125c7348a8114ee2a441e2875c832b146473481951c3619045e34195892e079c0ca8e090c822f020cac4290b0a21f4954408b801220142bd856f0aea146470f8dcb1c2238dc2a18a971bf2125c0f385850b8620243d7855902da3622004c80500120d5c6c44009900a00240458429032900264028009011715ec1b08c8a8013022c00481958ade023e1b08cb6811715d41b08cc08013135438585190c92002431e85d906fa2f42004c4970c62190c04584550faa137c26d880d0c9e194c2e2836306ae11dc167807b03c607a4004408b811e022c03b819906ae06542e2855b1012162c2c3881d0c9e194c16780098cfe209425193e504da002450f4805965e2014435cb350c922ad2402c57b160615bc58e84290aea2c8428c8543100a2c5a42cc62d0c722f2241dc6270c6a2f32283c65b0a0d208e017801b048d0a1e2bd8d6285030a0414387d90b7a350a3ecd20b04f24082140c28104fe09cc81a85bd206504ce32d81328fa30f4c07247cf8bca0fac30b47cd8cc20b023e1c3af1a911f062ba85d6808b0d7402247bd8062007c09247bb8f76045c08c8ad88f772c3408a8c968f3b1e74582811519191e7608b811915a10196042806513791dbe042848715811da6598811519ad05768ca914d02a241520acc1d72651054e60e815321fe05747ec415382b2054c7e041d383a64d6a3b3c2f5073902e63aa80b88ebb10a47338ca48a7f019429f44e390da138a39dc65f06ed1c76356883a8e330d5463046d79d86386a343c03525560f2c75f46838cc23bf233ec12909f919e622e8d7c8cd7117457d453f843e14fa322c22904cd14160a3814509f2141476c4615821a043c30346119a920fd42b883ee8c0f183430a86ca8b3f182c30845978e161a8225fc5750699042e032832d0d961c8c08592ab097d09861308b4d0b25155e0848f228a7f1c8c4ae453d83b6051a1ddc487077514e684d841d1f35141e32c89ce8a03140471d906e8a030fe41ff908289df316c299853f0a722972275c4ad1e310d9e67b8d8306ce34821b7ccf706de0dac67344e78a0213dc36544e3a3ce40040ac917288ff33ec335447988f20a8c14f90a688f3428c150917e88cf08545344447828610e63788510886b15cc69b400f8956003a217c59714560d6450644079bde413a1f4c7d922b90f861f09165089e426a1f0c451089642621d3c35916c50e0e366892485bf0b7c1c18f7f0816397a1c1c38305be196c72f8f7118fe0eac1d382be8707105c17a834f8d9a393a16fc40f05be0e0c1a783ab809e1c921c1c403083a396216fc65b0e121b3c368834f07b20b7c23482bf075e0e0c1ef43a78e4a0e0e00e829a869f107472a42df8e121b3c36883d900aa11a41d783de859b0b3413c827320290b368ff827f20510a2e4f08b0902322b5210ac8b116a22b72108c21504210a261408287a3aa09e47fe428184fe09cc7ff4215842a07c40f38aa2842b2e540f28aac842327d44f881eb13a507060e08d54841704340c041c1842a09dc7de41b5838200440da81c10022404a0e2c2670675070e5ab8abd172d070613e827f04e6409a0dac277201d053625584f0824f007479040dd803200ac06e40c3895a33c203ac99d13110016002814d00ea049a049c65d038101d6049871d01260534061889100ea240c5f0836311c101d644e890d10c623fc0f2838d00ea2dc403a80cd00fe020408b9109069e0e1c5a540c3836a05340498029003204944898891120e248c21480c2836b053404980050de601fc014801901022ef432c88631122049448a853d036a070c48c81c10aa1070e0a680050c7e22d20dac1b5199105361b0814c8187021403f80810186070c8dd81972179061603f80810e3105360a6809300fe02040c281ab038906160498029003206120e2c35906be225c5f0888a8387021403f8081018644520a6c0050c8605320e0c57b07a211aa0c2c71d0249053604983610e3a) (ReplayFast.packedGroup 6 0x264434085170c360c9c6e4827a904308241cc87650d3d204e98b8955104220dc31f8813133e04fc533c35706c62cea530c98f0d410fc636886cb0e0a0fc252ec6d10e0212bc36541899c92062252cc8670b5d295e2cb8034930b1b444c289ac8923124434f4063a586018c53b459f8d920cb428b44918922167c523c7070d4128ae69489f893e327c446c4a1f93f2192431e8983178527ee30d86190916312a48cc2bb12320af24f8c35113e127e632489f893e30d644f844c58c9218f40f184c517550d761ae83590c922a7a4fcc63d17a1002e32c89c9001621ba4fac6c50c1a145a439c6590d31210e45c88428c17184c305882502860cb443993368b2f3ba41f8452b8a56165c2e745338c9218f42998baa90870f7442145098d8a14240e8441b88360d324f8c63d18c527962db8cc493c318f46f049d18de607ea29bc3530a6e35824e7c38101ad273625b89b49397028c1ee49c98cb21a824e1c5411085141e2838782908b3b1c422450f8a2a143c1f58830938302a42bf81ae8e5704dc395403d807a08ba228c98507e1113e0e6814a889b013c48e444b889e1144226844b21d11146934845121d511de23b8e47089611447d8444fa1da49dc227926a8d571aac0d849bf869a3cd449749bd9bb60f724ddc1071b2126de797828a924f03344ba4017802e249a25ec017097912ee00b84ba85cb005c172441b802e106a44ac0171129203600b880c8edf005c3b74105802e0412238c01708e126d600b8ec49367005c97e49af802e2b82343c0170d0d26b600b8efa8ffb005c3fe424b802e092a179c01705e50c0600b83009357005c6b4499d802e3c3212dc01704b5200e00b880288eb005c23a4999802e2b8a4cac01717b51f5e00b87d68ecb005c3b2498f802e4bea4c4c017258d035e00b80d6806b005c01a4985802e4aaa4bac01701aa33e249fc6610e8502ae055801f259905c633080a9057d05be0b78171270502ce059893f00960d3241fc5fd17251aae41f81b281230f2c402404380860a8c10d809125721aaa4b8c0ff028d155e2ab814688ef11dc7d6496f989a254a40dc56f103525b675485470d76157a4b4c5530849259e32f87828f9b02a43e649618cbe3bd20fac1bd03e9257626c8c7c92b715d42e7495980a63a2a4aac9c315de2fd24a7c4af062d2516562836117f5250e4a186350c82389a4a1cbcf0c4e2f5a49ec6c70d7a1b0c36486710c3924ee24b849f1a8924ce32e83d10af626aa497c57d06e9249e368810309a6106a492c5e3043e0fda0c9d45f057103865a28c40811b0234070418f924a064c0c7912a924b14e40c690d0811b02340cb818d2161243672e890d195909d61a98c0a83f707ec31e82750c922f320fdc4e903f62f7a38fc71f0005248e1ef83db0cba37fa03bc07700fa42f225ed2ab06990b96172899489771c0436584bd097600d20f4c9af03d242b422891a8817302e4001491f88be1f1a48cc04d049124561ab835315b5244e26c8128823f047c826490d9982164464f49079a06386a46bc8d7257d24161b0835f13f5240e25a851082371eec4f2811b144119be1b08abe8ac7158c57b8355158d05e60bc8538807700ec071815b00e5199e337866691ff038c06d90cc91e315dc350846901e2237a476c1d7090e4cac0188d5c91cf1af4363861891bf11a40638462821f061c9bb88df021e00c406a837f0a2d23960eb937691c30064749473b8bbe1cea233c5a9088d085610a84671622045464d48dd8282044246cc6490c7a2e5a46bcf291bf51e763ce8a5b0236285a421c4ad1085235646a8b0f022e045464c48d594ce279c08d8a228ed31da454c48d1863e144a467c31b0709232635e86b50d861b2463a44a389460e4a463c6d10e4d1d762c284970eb915a628e8568907718b441d40098afa0022460c6dd15f1030e36880c2914b1b14452426d8d6209b23e7c6ed0f9d22fe2bd8ec083134e440c448bb85ea3632164c6ed0591028632d80a0840b15bc102408b8346022a45cc4ad1dd922d635b86bf0d0a187424686888353196c0d448b18cb60b2a457c639177d10fe247843e914b12ec60848a38dba3b2a439c70110e5207640e8dd4914317846fb48978616357a387c63d11a114061d683b7069911761468468812f03bc04b441b80a24c5220ac5770bad103602783af08ba0f720e4c1c90e1e310a1fdc40d0a02102420083fb20d91036718841b082a103483a441ba516106c834415782ae49c2136c6b90d8e1afc13648958246048423848918a8603ac115488b8b1e36aa444cc750571220e0c588209103099c57685e307ed0c2609b83088b87196c17a85c3014121d63738d23288e37fa184c37306121caa436c875139204cc436487d8bbe1d5430b47ad8af21eb243accd10c8e2d9a437c5770ba51596780870c89e31b7425384f10aca2412436d38717f119be3378e2f0cea38d2337c6690cde38b2333ce331c72199c71b485fa3d2466c0aa905a904b1bb4289481d8a4e2962406cadf0d4120162bd83688fab136422a447980f627e2009c05300250ffe1ff84792149084e2ef8cf081e703cc10943b39e5e1e02095c05309b24ba409540eb895a20441b4805307ba00c41d983af075a143428981db2666051407580030f1d1b661a98c1a8ca7166c18845238a461b622e1c2450492196ca36458b89fe))) (q (ReplayFast.packedGroup 6 0x98c637432f81ee39ac73b8055000a0f441e6825b0aa213bc12c85df0dde1b3c00289511e1e14fc2848ed28273195c3828d5d070e0f8c23482b126e103de7358e7700aa177c37785ff0cae0c4c0028139070210f44658da504b6098c52e8985006a16bc6be931f1e0202d407b825d05b60cbc11e87a3037510f61c08e6b1cee0154377865707b60ec42a48059075a348c12c895106560c743b3879a870339ac73b80550bbe1bbc1e68da504c604cc12141399cd639dc02a85df0dde195c3678005066a04e421a88cb095a26b4780838114c110d637786cf07b60ec42a882c90f9e0fac305850c827339ac1e8855109de09640028e6b1cee01541e6825b0d9e177c377865712a23c3c29f8509066e04e478d43f586a20d6463143cba5f23c3a198d3370d3109ee2b6870c832b2654350417b803602ba003c0070e1d002e4838dfc800f05ec4f8800b000e1bcc09487530f5a06542d4854c832b27c44e8800b000e05ec09487ad0a321d4c2c186f314561eb41038753000a26cc2d3854c82fb2644001417b801615d44e889f1000e04cc0be80c9070208042e9817b03ae169474d827b0006141a0bec9f113a2002c0be836513f2065428c884507e906562ba800512b620842eb417d93a227c4005817d026615d4003800507ea1d4c0908207285a048c4d982f9015e168c198417d800a21cc4e48681131d002e4e8817d0cb227c4003811302661a8434c82f90cca1a04055838102f604a4359857f123624842c386b5032a050c78d86130922129441285831a921464249846313c21b5c1e0852f0fca142c26e883d0dea1a8c0058cf4832b27c44e88133000e05f432c86990d021a8417c80ab02f61994379805913f210d4249417b8cb21a6434086a105f202ac1c081330af60654236817b0f060a3e129840f03e506562bd86d10ac905f6003811313f21b540be85330dea20dc3f086490c7a078c5e1852f175505f64f889d1026606541c080d50192001c00286d1051e12b41fa857d112a07f409180af035e075c0be8ef71e0e0fac00189ac851f1b444e889f10266001c0ca838101aa1bbc37980050a9e393412c827b0afa22540fe83a10b0e0e7c30c8617063a0a2a0cac9d113e2001c379800513f206541e5812907b214cc2a8828f0d3e263c1f683fa8797065400389d113e21bbc00286d1095a0fd444a8123066a263c350870301ae030c4d68e1306560b2219ac68107da185a0cac9d113e227e400386f3000a153c726819508aa04a4147869f131e19241fd887f03c6122c1ca860e851f19943408ea1131e035c1b28e12832b39344e889f10266001c379854f04b2001413d8895024606542d78a1f254e107484341958da21bbc00284af032a20cc4d685b5075a111a0cac6d10dde001438084af0ade3b5c1028495112e051c4c8812d112a219c09189850c2e074434b843d066a0652055c00501ad001e4e883cb0cb227c400281330d421a6417c868101ae001c2bb82010ba6075c2d28437035a196405588f0800f27c44e883cb0cb21a8417c80050d321a0406b83810cca04cc00386ef0de627e429985510926160c21a8143051e1454309833a886b160c50f827b0d6610d2252c4b50b5a3bda1e5c9f113a2129429b87ad079514de4e889f1094a04cc00285190a6e27e436a931704f620d43a98207255e160c2d385a90e2a0d944d945378de6001c2a644a5800e12944fc86d50c9218f45d589f70a6e2d8a262c5e506a60d7c59d44a5800e27c44e88005094a160c26285ab0b5a263c34f866513f214cc24944c5800e1bcc02c89f9262e20dc3f086490c7a13145d584a71765129631f86ef0e262644252890313161e8479e44a593a227c438989910266001c379805913f24c5c41b87e104f613142528edc8e2718fc0038acb13f214cc324863d13622f0c2c78bb28c7f001c37985508bcb2d541aa8b36897b34945af44918dde167c0028ef7131e12421bac0c91d450cd61958490832b32fc1ce831d0921002e31f85ed16162db2003c00713a21bbc4f880050266002c2ba8cb1069a1b14258833506ea36942e58263097a09ec24d8194866b27444f881330ea609ea005c007001624bc13d400b800e1bcc2a784ad1d7e09ea003c6d113a227c40028007066a136c00586590af61a8434c82f90eca34ea005c335000e27c44e88133001632c43da8afb0e9e0fd2223c6810c2d0fd64f889d1079704cc13d400b93e2274409985af001620442be827a8017146426a800a866b001c4f886d113a20cd41fa895b143e0f2c12e8726879727444f8833507ea39341e543f58dde0014256850d088e1ccc1f68a60879727c44e88133000e0f044fc800b0afa204a19ac00713a227e436a86d10a32135498b8835255e002c32c83cb0d32199434087131a920d9469d427b8c7a2552005ce0313a227c44fc81330782204c3558e8f15f60324994400793a227c409989f90daa1bbc38084af0ade209c28c9317106a4abc00385830b2a1c5424983650cca1a7c30b812f118e0be42f28e0315f63a14a3984a3066a0e6c0d940078ade1c044e889f10da2125413d87530ba60804003800b1c0509ee10283af095e274437786f30a9e267c13d899107ea145c340832f0c35267e10283af0e021b4425788970dde001432c83d30d32096c25d80350c12221a13dc205095e27444fc86ef07ea) (q (ReplayFast.packedGroup 6 0x15044e183ad108511b638287010e06000c780846c925f081c17581b7285a08ec261871a836f06dc0dc82e7049a06ea493c4fb13220812483c5a90b4e263a454c37313d102360468860882712843a3817782ee107c209841920d90fa645489cd00690f861f083e922b5240e1f680d691cf0e5c00143df80620f7a138c1dd124d05de473840f082e420a046c08d04e205da200c40116f923c64788a870932293a479c05507b923c624b849f14a914ee726853a80db01b48178601206d02de83880b720f1239e94a841d20dd236602983de80db180c03648c7846a4062236c46d1e0d22fe80e90230c9a40420fcc0e303f122ee24587c89133094c0f983f904792246448841d081e413a0abc1571132373c82a453b917614ec2908a7291772a242948dec880322ec82a840120a122ee2048e5a8bb7125c6e644438bb6110a44ccd4107f2413a448d055082e49aa442c3a3073e0bec1c5487f8ffa096c3c7487d895e20941d7839290e7255c23889ac908b31d40b846a58d4a132241bc08300fe0afa41acbb904aa3812413c65f1e4d20962578f25092920860388fc08b1b22142c64813824604843fe480386c204fa3e3c35f14091f0e55e81c3046a2fa208dc11b0f7629923bac14b128e352c3ba40638bbe018a3d1c6b913e9167e35e859e8e1f1c3c4a1478d8d8a1e323d0c52f1005008e38280228a5f1784297407780f201da3cdc4b1117d1e5e37488908f1b0ef43084767851a118a3adc0a700a611b2269c3c7078a2922052c6cb0e46134c6134057814a015a399c701173e12d44da472d80064b9426d851684eb09d45f6835518b909d61af82748e4f1c9c4c08c7a8e4f0d4468243f587ea34cc1a98c7688b319a44604087810e116238ac2b111e507360a58d3d039a0e7a31ec63d156e0d54564471386c2277237ac1e70b890fc636486bd0ce2239a005c98300150dbe32d83f111750d9e1b783668daf1ad449e4177969e369c0bb91b08d67299c351ca9d06be2a7a34bca9f06c62cda31fc63f06aa0d4c5f2463f98020d7c62745658aca318c1aa8bf4890703240658203071626ca0e4c483039118f61b1835717cd18c654e8361166d12961f882ba8927124c25240ef81de0af2309c6610f1910d621a85b08c1f0d4c675460b8bbe14221aec35d0c8619243e18e568b632fec1aa8c688043008473a45079b924154205927089872f8c1c543a7928a130c1b18ad886bb141c1d386f3004a19241ae8b5706c22a8a2a4c0251351141e0998506894715b425143a78a921bcc31e81fb02660e9c46c456586a60d7c60945498c9218f45a3835f16c50e9e32483a68a6f2d8c1b08aae8a670f3c4ce452f879a3cb2293c04d00a206ca28ac5df1a460eb46d2450d897210f2022c3cf008914261e88f2c89870d7c4a244a597ee0d54632449386be0d4c60a443586be3062003c649000d106e1af8c30865f0d7c503432d82e631f41bc432b86a62e02003c0070c86077a02ccdff0e1639e42eb80590ba50bee06482fe83bf1f0c5b440ab863a0b2202cc59510f901162ef83d71309001e02c80070cae1bcc02280ab02660d1c07387868157016400386570d3219943508005008a232c2ba81df04b602ac17d93030ba6175c2c185190a821ed438084af0926254455c40ab8cae1a6435085750d9e0be4055888105ee12246e942f78cae16820efc01b07ae0bdc19740ab8cae232c3778e6b1cee177c34080ab00aa077c12189251b490bde46586cf000a0df436286bf0d72106a108c43d0249077e256854108cd047618f877c808b1bcc003802500b2195c283804702720ec40ef8ab911321b5409986a10d320bdc195824113420cb41e092e90b620c0478e881f0b4215b406a848f030604742848044823b2ae436a80070d9e1bcc4e28347023a146498b84a5106e18943f08210865b141c003865700b20cac12086990de6009409c81df000a0df434687fd091a123c44385090de615343cb432b80b2001c32b85070d420bdc37980250272011c1bd87c71161077e0038657076239ac2ef92e9086a20ac1f180071cd60eb426186810dde348c367800505ee26540ef832b13321d94669895683bf1bbc691800312a2207c196856d030e12842e385cd03bd04e632b86cf10e6272409c850d09121682286c2f51e3a1daa09cc9c905ea21cc3678e6b1cee1a041e6876b02722482284c6490c62149c5da45078c921312277c1890005011637a88370fc21cb452180451b29129637a88370fc2132c2c644919c920f8a223cd2d18e110f63788ad6886b195c6cc875b07ed0fc64d082bc87031bc425683f0866b03542d042118422132c318819880b3001c02c86f3004a19243188b8906ae2ac2197c00506f60fdc1eb87fc82171b1c0854263800a00d43fe83cd1b3108463248aa682171e6c1fb40f78b0a3872031c5e111ad016637980070cae00143778e6b1cee177c02a832f0a9e393402c88cb1b4a098c12c898480b30cbc37980070cae39ac73b80591c9a153c02a86ef07b60ec41d682591a46254418e8b7c80b30cbc379800701ee39ac73b80550bbe1bbc01286cf000a0f441e6854900b2369412d8263097609642d789510216083c03191f90c920842197c6f3000e03dc7358e7700aa177c37786570d9e001419a832f086a232c25689ab084a26b478086a1070e392434c81dd1dee) (ReplayFast.packedGroup 6 0x12f46c0452783ce14c2285c5ed0a161a92291c2070af2028429385c2897b0d4c66744598a6e2f345e18bb3097a201c9578458897b2f345e18bb3097a148c22cc4591795148e5e78bb31786212c41c8522897b2f345e18bb30b1e12f45d3875f0a4a27da25ecbc3176615fc33080a917a2163c22e85d51756198425e45d597a2163c2b48bcb109a11644608c67179a19945e48eb50d7e22ca2e7c6cf06ee1c0c36542b78e82149c15b8a7304910ade15b8244884b122467e84251b321f4a01fc35d007e173c2bc88cd0266158a01fc5cf0e16175435086f90dfe1bac01f47218a524c6a28dc58f0e4223021ffc571107e2b921f0c51f0a3628620bcc3ff02f20f823b9c01d1d311a6e34d840b0806402234dd1f3083a4012319c35d0ccd03d63b2807f01e918ae2a985ae81af080c06b4301860218ca23ec52704850c06180862b1a9a2ff223cc2fb10ed0c065e7862b188d0b4e018802d00661c0400082d30d1e09940f7805f0602000c05a8e49070a4cec9ff829b0e5201f411d838d1cde3c44997829d08f21d944d7877304ba4edc9d5847b173511e6381869a86031c0400f803100662b2a169c0e7159a22d4566801f006200cc1698e49001a0c0416c83fd03e50b4e56681ef050a0b4c02f803304762b3c00180b5070a0a6c1cb847d00de3c4417593ab043a193499781b7053a11e2567c28503de1c0435f86b725ca188413b4acd80660992565d2e506022262414c57d0f2d14c629888289247177c37394471b491bbe734859510e910ce37785df0a5e182c79683d51b4a10cc49149d18cae23a44e883f293df090411f803481bf03e406f436386c627f24e8c9d10cae1b3c6ac81330c79274632b86cf1ab21ee23c4c6570d3233f42448d9913a21e223e1c9ef06a627b2348cee516d509de348860304ee2f520e1c7c3038631dc1198c22959330bc5958c90958f015402782ca958b225475f4945a0a641642aa8ff0801725140058df28f531ea434c4ac1851a3b4423149b7936e0b6a559c6cf15652afe12e84ed03752af61a98cec9547076c2ab4945801625124c5c98b20c6103c82e428b95460a2a55dc41d0806417a54cc1b3153206c21efc01b07bd20ee55b864710762ae63208e24956f20ec42c8bd4956719749594aafa25640240a8917880af048c02b4aad87a23b6a03ac0cf019a1c042db80850102097433680749547122c2e944bd8f06219c25e418f831e46f40c78b73222d02de05b8d6485cb096c01a82e5004e20ca54ec585178d2a6e1cc80ee8f43011c01a82410f4102de05b840508224a3a252c65f0bc608fc1bb40ef81de12924dcc589261e4c2a414c9b910512a660e580f293734c3498548dd8de226e2419c30d11b91676377859c887b4bfc98540458e0220cc022843c952f0a8c9244a898b1216fa45bc58f0b7d213e1368ed106f916fe2df884f116d2a1e1be83f700aa0b92540c589174929ce78b8eaa94d315fc32e87ee833f067c0f64a61879a0f5412d435795660d5c5c744bd8b5e097211ac4bd1a4a08d45f841798a7205e4152914293a7274c1b089ec93d729844f5823713f9299e3de8500930b00bc00d80311e1e26142a54a09958e045450449b9861a26e2240c48107e525662be812312b23afa29ac535126d245648a8c6b06c22bda36cc6d917fa0d5463546d986be1b6236dc52d0db60f9c2c78eb88bb7370c2ed8e2094cb08b44c0405787a6015a530c239160d06360c685588f8717ac3e148dd8972237252fc6c30d6a3b5252ac0d50d190e2e1c5839e94a30b6c245875281cb11940d180e4949f2314341487b8cb24bca3e9c03310f50ade15b87d282cf51ac0b381ac92eb075c4ba4a4986a62bd24d5c9ab0595003e2c8800e89930f24264485b90b62712522ca510786297a38ccbef06c62b3a177c2ef0e3121f62b7887c904b15bc412450d806214323c6c4890f190246258809085ab1c0497287b70006122c2cc870503ba3bfc2db416f80f205ba02cce7700b1072616a81c886df0bd41b7488b8dba222a3cec18b0f3928ae10480c0943f06bc0d981010e51281e1a98d3e90b70d8442d49ff872a0ae244ec3c71901225e1a1839c808b1b3c380889d095e20cc44b804493f3197c40849f58cbe0dea4f8c15122ed26ae02589aa90271b144098ebe887b12b41e7843d10ff0f5c1e7887e93d315f400d81230d55279e2be839b035e06cc090932893c3000c1ca80e6905f0d7c4ff48118d9e20bc1fb4211895a20442cb821093bb0d2400142118f7a08424e8c6cf04f514ce43285328e331c645f949cd8cbe37fa4e2ca0d06ae275a482c233197518f6482863c8e271c4c56649b5a4b6497c202904c93671bc4365851313630c8c00149ab853626023ecc7d904fe09cc81a47d7a5821f5c20a49a98a0a0cea38ac04d0e2918ee5c78d8b0c7635ea49ccd9b127126860ba840b10c1041604585d681ff00d408280ff0a21267e0a78fdc88ef055487d43e182f244ca0f2c1e507c207c458f43e1948a079457e41e987c211dc0a881e89333123c2db43ff87fe054409841eb83d6279a4cac9a50d31262e20b841d2509260678582ba92b7256c6ef83c3078e371a4adc3c5078e36ca4a3c3ef05fa1c2c59f861083cb079c0f28d9e83d72a240f58a4484f71c0413d4945a89638224a1c7810a2524f652680711745047e08f918e9087))))) (q (q (q (ReplayFast.packedGroup 6 0xec401b86cf0dee1b2c7078a5f197206644f186650bba18d429889d3022e003a021c349002e0ce401f812b185100ee0ca8c390cae2654700403786720d240ca8c39007e1b3c2ec86bf0d8e1ae42f085e30bbe17c4978826d0efa0d2c61392e9009e00dc0a3810726660524603829b064e295401d8175007a14e47e391392226454c8a288ff008500f60cc89e3042a18d433a800e807700ec302819908163eec430803d156100ee01d819908163ef201dc40b00d900de02d8349032a4bc419c85e1184e177c61c826d0bc6005c01b8e0108163f3c7da84ed00ee181401d40779bea379c2148db8807b09cc01dc2671f7900de2dc803f0672005c0ca8c390bc6177c1a485f104da1ae42f092f1184e1b3c35f86c70efa00dc027805b25d21bcc2f5803b007a01dc06fd00501b7053c7ef407782b627c201ec40b00b616e42f5803f0672005c0ca86f31872178c2ef83490be24bc413685e1184e4ba436786bf0d8e1ae43be8037009e00ec01e860500e6053c1338ffe80e7099c7ea403d832a4bc42ef8017007e33140cc403b8d2a00ec01e83e7152629ec2148a52807b3ebc8028fdf2036065c0dc877f053a0a8c6b8403b80fa1a3c03b80730816036c06f827f007a062c0cb879d13c643dc215803a81bf43640cb822f04f2099c902403b8372102c13f803b007a1bf43988737031626840cb88eb088a060c0ea90f101be0db40fc40dba156460c0cb827f007650448d3877703e901ce03b8da300e6102c8bb407380fa11ec27681c723b209fc03987310e7223ac23980df0c960c4c12b826923bd01de47f80e301b6435427690a080b7065461c86b906960d2497883390d9e1afc363877d009e00dc97485e1184e177c13685f10bc635f400b803f0d1e16e40de804f0f6630e40a38107266605246038077064e2954715819922ce3f248aa916900b607220dec1bd082607dc20591f122be065c87a441384f209fc133920683ef102c8f8822f234506f63d9900721023f248398fb11fc206f40a784ed03ed003e5548ab51556003c5524349832a30e432b8e6b132a00820cac33906ba00fc00b8cc506920654441841306c23222209c42908250d2619c86570d320d2401f8017198a0d742e9857511aa04a420a43498cae0d246be8424882b459420e8fc888270d8465a4195965a2c6c2148b008313014475240838af2207c121402b8da60fda00cc2731f49005e00b80190cae00ac04183391d36195c36780d503ba000c2d08e7704821c343c385c70825037652a8a628107298c00b899914aa0ce474d80190f6a1d94001877b0cae1b3c423402b8f6a262200bc0190106241c19c8e9b0056005c32b864f0d39020e00c802b1872152200bc6ed1cd6177c73b85a90672195c4c486a101e2201c7438cb11196005a015c5a70b52195c0ca401986723a6c32b86cf0056020c00c8029005a01fc06e82bf03121c343c385c707b639ac68483fa81bb0ce474d8415187210dc32b8d1101ba26bc34e4437804a0314041836f00fe0064015824306ba268c4bd89c711b624ac453890511ed105606780cd0b6d0e662ba85410bad0ce601f841510de2ef42bb86570d9e0ce461c8a630d4a14bc24786f705b61a346918dff1cd221dc9bf831d0b0e0ea4780853e8673009401f886f0aee195c36783991cee09ec386871d0d821afc36182590b9e136c19c4399807e21bc32b86cf04f610dc66a86a0807f195c367803f0b9a17241cc870d1de218da1ccc5c90cae00fc35085cd0d9e0e6438686378f12000a2e4c657007e1a6435085cd0c6e1b3c2c39303040e1c3466a89bf1d79161e12c881e807f195c367803f0b9220343508699010a1edc2c349bfa702000c2448f0086ef17841bb46378cae18dc40849af819e1a3231bc5cd0b9200fa199c6f10665084e3678212847318dc5a98b3904722dda4c2cbff17a231241198cca8f8b0c04782446993d61f1219cc65908d20ce446f40918122295a409c50907a2024c40948e3881e3f12469ceb51c1e0f62181c0d50196033c09a89890605229655d92890816418a43bc5df06fa1f2443a484b93fa0d54506483f94c6286a41cc64113d9201e0c48e76847f39a46ff887500aa1d1a055c5df047e261454380ab13dd1f165028a1b046627da3d0c9ad0ce11db617f83a28ebf12f423f8d348e53491430292a28dff11fc8f046a58cae298c24789a70b411a565258a6a8cf715442be89be8c6748c420e902883ef065c3b681f68c2f249413245d58d9e365a1eac65d0dd61b343808e690bbe0f5453086cb0976249445245378dd62ba2298caa716b604544f944199566096635f8251004e1c0432f8f1306fa11b466a867907c608ec12986950806106411e82590b2a19b458c8361196511b60c4842305b2100c1294189800606249bf80e6855306dc17542518d9e04e6054813911a62704080813b104e29a439480d508d904e6054865f19d214c429b86cf02720aa433d894104a2365a29bc65f0d9e35643e2453185521e5405486cf0276073c2364139855202a42bf865f004a3cac14894410a5e000c6a481390f291216471932a855312142bf865f05522042242c0850d050aa629787a10552234c08089c0855315fc367865f03fa0aa44a082f50e1a0e6c1798a4f0d6e1afc14287b70696121430b8632855302a42bf865f05521b3c128870c897b) (q (ReplayFast.packedGroup 6 0x4fa1aac03f06aa275200cc0191f4609e486b401984fe006221bc27315fd10ce7de82731f7505ce74f803d0d9504e60948173075204e43a0442f878614d2215c237046630aa212c8a913b110562f98244862308dc1e483110f4a1e9c26e850a8827240c3104407846e337a0d5c8bd03550db61a98d5683571be4373816882f708dc1b6417786a600fa0b4c4a11da205da0a2c5fd02d205140bd81aa87c31d040b943df88b22f42134c2f1006609a20ecc4ab03b10f5653382da86f311fc4da42d385a624821b9c71906be19ba1b6c233186d0d8e2e6881e86b324e420e840f133e3f120ffc1371fb905468ba900302a244920f1c3d90f86078c20341d98a4a34520c6c18d0b8100fe01f8a390c6a1f0a01fc363146e00fc02d86e70c163aa451680ab06b228f452081d9147500fe01f8359147900fe01f87c283b307fc42d403f86c628dc007805b007e139431a853702ea28e201fc03b03b2289c01f805a83b328c402d86e906b228f41a58363146e195c18987c3067e18d451c823f02660d840ec89da86c719043e1405b947e016c3218a3c80b7016c099842e83ff07fc1b18a3283ff0d7451f85890852212451c82c71cd614641e081ff145e1e2c3ae8a3086c7195c1ae8291147d0d6632387c286930cf4073433981521cf41ef84550d550bbe380935d18d9061e2ef8186854714c408b8119153d09b62bc881e84af1b9c37b884f0a0d08be24f88b683132ab449981330311088638084848213045c293403d821200f210fc35d19ad07e635780270e061c1478b847d05621fbc0ea8701273609242c385ba83ef24bc9f141f5896e250a087c8e5021d0316062848281a31c0416980d0832b248c297932f0cbe232c11f41758cae06547358175079e08fa0ecc57f0cae3ad443d881110a636642368243105a087c24841c9867a08aa0dec19903730d4c055419985de25f40cc8133197906663238b60832b39dc2978922830f1b9c28a837883070cfc4d3411d8cf6083a055c1990156061c0ca88c3023a060a0cccd750c922e120cacb850c8e35ca0c3cd6d0c822e120c1cd6f0c6a2e1208ec6571cee39ac43a8231075a05d43c5811c82eb248c6ff411d99ca28d445e8519191e195c73483c118c2038e08c896f126d02ae63083591a61023e257856f0726116c43e407780ee2ca459140778c4e18b45924073923a06ba036ce9d1d11016e417803a80870d4c01dc03b1442191c4f6403f918610ba01dc03f0076010c007805a807f01b401f8a1080db27144098042807f00fc50c800f008500fe51284971072286c036803f004a1e2c50a8a0d11160dac1b9808f141d01b60368e60807f20e450d849700e6288c3c58a15007e146c50e867510d901ce36a92ef13ae0d8c69c858900e5016e509886d14321b34512805b015601dc50880431cda195c50b8d59138902ae02186571cd636642f087a9004101de374883914360d2c45e8a130d9e28940368a190cb2218c1e08077142e162452187df255e319c50e85df1cee298c1f189930cca1c4438b86df06ca282c78088c31e1e298405593710a7e26a203bc83900ee286a047c8c3141501de380857119dd01ce0478a1680db14641ae88bd1445016e02d8a13142a0f8450c854b0ad220f40369317144501b62b4884d118219941638a1d0db60f1c41f405b942628541f08da11432288402d8a1b093e190c2df8a23007e287202dc6391441010e41c8a1a807f010c512800f14421b9c754803f1d5e1c042b6881f1095010e02185df0dce016c51082211cd6195c16380550a2a152c4d3892526fe13544e882430006207a02dc0431422286424b8e61142a289428d866910d9010e2ef85090086152c16340438bbe14bc32e8dff0a122854431800f1442248c1ea8a17144a164401fc5df142a284c3668863007e010c508865d0a5e37fc0158923135a19746ff852f1246096421940438a3a1b7474183c30fbe3ae495783e51c821c4201fca150dba284c3608ab314223a0c3ef886d255e3aca01dc35d144500de25783b0801f1b3c32b827b001d005e438886c801f005c19c803f0cae06541a48d7d006e0884015800f07ca00ec02185750a8e174201dc9a70dce00ec691937f0005010e32b8195006e0d2419c8bad04ce01b43678d7d0056016c0078c39002e010c039840b1f9e13b47da407388163f247de860500ed01b63678339032a0d246be8657006e00ac02d8bad25d230e400b803f01c6047401d8267032a0d2432b8037005600fc00b8c39067235f497486cf00b6038c08e803b001e102c036869514de1814818406d832a0d2432b8037005600fc00b8c39067235f497486cf00b6038c08e803b001e102c5d6806d0c0a01cc0a78ffe823b044c382800326d219b40d6879d1625016e9748c39028e016c0ec800281c7003c00b8abf001e0f9c036c1950692195c01b802b00760ce45d68221033215e4795824280b74ba461c814910821bac08e403d863e052201dcc390672195c36789a7058e1b9c2a385150efa0c7411f400f8cae00dc015819504420ce41a48d7d18721b3c002800f134e0b1c37385470a2a0ec411f92e926fe0c740018872801f065432b83491872005c19c803f132a010c4b6803b25d2003c2e8852b0af2247c01e8187134100f64f181990bba00f2007c1951872195c4ca823d008600ec19c896d0a0e) (ReplayFast.packedGroup 6 0x12b437880910126022c00987030cc21e3c421870b0da21e0417483690a06249c00e8ce1067600542f3822d0ee60dfc15c80cb01aa279c09a4015802a016c0908104803b1b443c0801d0246012c2f4835d0c0e338419d88cd002b0a6c4ff401381d6017400a80530026029c07780910f1e022c2f483ed095a1b4441b803502420404378809b095a15ec402846309f61842077c053012200543c7805d0da2179c6d488d6814f014c3788015095a1b446d4851280bb024400a80530de21b446d481f4802b014c00989c30116024c18984ad09ca1c140f681f303760da4024805d014e00cc1d282cb275a019c173859301fa1d6400a821904360a0c0f740a781ce1c0425680a701de4b3400183210c9e392434e81fa81df06ec07387010de212b428b84eb04ba4b940e380030e360c84724823a814f06ec07387010de20c4c27285ff014e145c972800306424b740f78e4905ce086411d82c504c1029e38086bf0de213ec9668003064219dc3104013906e022c04886f1095a13642898439075a160c2458f2907ba004c380892105ae16640ee87d6802712b4368878f10e622540094053906e022c04886f1095a1b440a080ef09b2014c04a872307ba00d41168171014d0256380811d075e0252077c08b012612b4077870506d2140c35f80e7064e074438740ef81e6050437884ad0da2026c07781248137026c4d540f3828212b468584ff021e03cc3c1811d81ce4ccc00140f3895a342c28189c301221bc436880f30152226424040f38afa050c37884ad0da20afc16081d318ea06bc073839b01e5043e091857d0286050404580910de212b4368870114ba1ccc1c88495132e0b8c11682be81d70074075410586ba2332077c57b0eb503ae02582ca8117022c075865f106e03bc0a0887f06f503be048808b0f1e018c07784d5103d03be4fa80eb8122022c3c785f1048212b4109896701d6206c07788a1004103be378810f106503ae048808b0f1e1dc403184d7103d022e073810501d61504049809109ca047400183210646096418980b501de06ec27781ef1c9201f496e808b04760b9c15493ab058a03f4a03825f0e35047612c87010cbe23a41f9410581d6150435f82590e02024c04886f1095a13942ff80e7020a02141f983b51d363c1c77b8517019612241938412820b039c1898003016a0c8c190800d037607bc11d82c501de3be496e84a505ce0a6c130821d00dd03be0738003064207bc05a800d04760b1419181bb00fa1c04189819101f20d1c1cb82a92756501c38d847b087e0972075c7050d7e09643808091095a1b441c08369079e35f400180eb01ce26cc19183ed08720b542cc8105272103ae25686d101ce000c35f89b306461a4a053c0130249026e00e8a648127150c37886f881231b1c0488daf0136024c048830d061612b42a1822b1a1e0dc2049c091061a0c2c05380928137024404d889106360d1c3fd81fa8177196c0fd40a78af6198423580a71cfa00d409283b50f3d024e048809b061a0c2c36384ad0af6198423580a71cfa00d409283bf138210ec0ac4091861a0c2c36180eb012201fc01a887f0126072418587d3035207ea049c0eb06160c34048807f006a0eb40f580eb06160c34048807f006a0eb422d40918de202ec25680eb06160c340488035075a144c18f8400812303bc185830d01762384256857b0cc202440498bb7059502ee26a85430136136405d40ef861a1b0c002887e81d7026c18580a700a6013c563822b0e16150c05dc1b303c9026e05d830b01d6029c115854311721b1c432865b158e026c4588051023a0bd4172409b8096026c051811d11920dba05dc30b01d6029c05d822b0a861b1c4328622814f12b433080a70fa2014416540bb861603ac11580ef009e08444f48927017604bc3aa859e84230c2c075822b0a860792077c0eb11720c2c1158543095a03bc108834c81df1c2c2be820f119203bc1cd8890845712b42cb870b0afa2b1c1b88427135503ae186830b0d861bc43098005006a08ac2a089c30aea21fc1d680eb080108ae1638399041e197c3618613045620a41a3422b84560b1c1cc865b000a1e5432f86890c460c2c18687cf00690e6616386c30f06083a163c6c30c260c2c16383990f06232412489808733196c16381c903f50b9618586c30de212b43688c7512310b1e32f8005061a0c2c46580348423048c0f24159861a056477b932883d71bc4256854311a208aa0f2c35d122903fe5038c8280b700d472981248087010c02d40ed91aa4482052c0130062006c014802f0d9e17c4172404583ca07aa009c9130026143437880310052006c01780ff028203b42458725042204a4052829b0e820ea42f983d1008a2a6c1cc8598842312e418680310de224841098e90814b050437880ed0a1a006c392846d058e0d1a009c1410062006c014802f0de2029446c8e03002603b407f848b04221c0c16a8d5d05362464161421180361b440a086f101da15ec1088031005200bc07f84b9061a181c19d81dd02821bc418686d101da12e42bd82110c0e0cec3c8846d08e61a7c45e81fa88e70e541c3446d89720c3446e80e70c0d0296367801b02820c340188029005e1bc4094891307a203b407f80631322029478982d50585116e1a3850688b33c7c01d4455a8ae0e8a222ca0917f904fe070846903ce))) (q (ReplayFast.packedGroup 6 0x6a632f86c700561af4099834b067e096c18e82c9026a1a82077c00f01de298a0d0c0cd019e16d20cec7a9110d064e91f827920f1062e397834106ba18cc25e818b157a09545ce418b98b209545b541798a42222a0b8c1330f7105ae162803882b3152c0d5414186da328a09ac30305ed04be19f8e96824b4dc435040db80ba1a6c20e840301b63f1a090c40b07fa41c208fc1790c6100e601c8b9a822f00e49aa410f927602aa082c4fd00850406271804281fb0fa42ef8246801b17fc1f2831305b20bbc490800d03de0c8c11d81bb058a50fc1738261042e087414d806e81f3127c76f40f3879208dc18886a70d5217b440b84c881df123c77940ed896a084a075c65f04b2277206cc3c51139030e7668b42817719043138bba814f151c0d5409b92d6257a04ac963196d024615082a5241d01a604a83a3134e230c135834b0d6e1ba40d58133039a02442a3806901360b3415982571075026e3e181e312c219f2048c8c306961ba40e68095073e0d940d58519134e04cc048809b01761f0a04dc9a711860d2c04a83a304d61adc0d586cd059a0acc053870c812309ac3198603012209e4342905a81231f0c048885e812b06ac28c834b0d6e1ba446189a7026609ac04d8ee3073a077c1b280950f8618b405dcb7917b22ed45e281370e56163c35484f2813706ac1a586b70d9a026c159870d0b9a029e74b84d51121026e4d388c304d60d2c35c8133059a3c4c55b409583560d8c42c4091a7fe1a2a047c57101b1022e1ae86d880fb2d041af8b5c80f7081c2bc81af12ea1e6203cc0a90e9d01b61a38129041e01140764067872e083a031c6b70d7e22d41ae86190cce0a12025c461183e06cc080895c80730d7401c804a80b70464647404b8ca224041a888fc807300e4025806300fa01ec02d806700de02d44bf822080c700e402581ab0a32018c03c806d054e00ec4478743022e15b4400891080db06ac28c806c80f3009c033406d8d9a115c13d806d10ae261c43c406d823220041b0889e80d315dc49f40638072012c0d585471136242a02dc4571de900e60de80390096016c034807900c601a403c845706c20d4c0d5806d1296150c4a4406d835601f4272806d0a9624c444983490f0501e60d5807900fa00ec4858543121e12ac2c2855900da1fdc47c85f9067a1c844d387f480d3115c0d5851900f201f403d855d111a1fe41e084e100d221b43ed892d122e195473487f480d301f403c855d0fee1f8c73f806386a621a202dc91106a6253201cc0390095014e15187c2807300e44c6404b92520d4c4b240398d9a115c6ac40238f1600041a1857d0da2016c2be8039095a008c0d880a900a61404283403980721e2c000804b068a0d741c2847f209a107c930404b895a00e468586e3095a008c4ac8121000200e403480351a16018c0b5804a80c712b401189590242000401c8069006a342c03181fd009727040254063895a008c4ac8121000200e403480351a16018c41282dd011e02a4179801c80c712b401189590242000401c8069006a342c045850f00c5022e256802312b20484000803900d200d468592cd00c71a0c025c0470e8900e626c878b0121008e2be80390342066c0318deb0046012a031c039034204840918081000212b4368808b00c61bb423880e701860c3c111822d108a0afc32f89bd1121024e1ae897680c7018c048c08b1121018e01c812309b2018c2508831075a1a0c1ee40638072136400085fd0102018c0238532811700041a1405d92722aba01cc001007201742be8eb72816225a02ec57d1d6e000436882f503f60d0c02dc0e71509014617a81fa807300042fe805100020d742be8eb7068a32c41c2847f1e9a259c01c866101522a649c68940807300041c2857d1d6e0d142568ebf1962062c14e83dd00a62b0c54c90e7032609bc08f8039209901462be8eb706ba0d142568ebf0bfa0eb402881b303960e241bc4051833a13f422c404b8c26207c3cb401da8da0b02009c3850dfd0006045801d0026024c04886f1095a012c000805500a22b0c02683711d7e1c2c02d88910042140c19d8395271d016e00388cc800312b4368800101161bc43a48012809712b404886d10002255c009808b00b615ec47984ad0de2022c00080910da21e3c025802080b7000436886f1002612b4112808b002b2b0c12440018026000404584ad002a1c0435f86f101ce187419083270e59005638286bf0de212b41a68f030c39000600087050e02004c18984ad09ca0f941f583ed25ca248400a89c3069a0da42cc92dd0a06019c9db81bb05b2039c12e82e7064211ec07e84ef03de392415786fb1cde08ec9d59406802b12b400987051586022c1ee89210e024b941f280010626139400a859900b61f5428181bb05b20644073825d01f201f419081c708f613bc0f78e49055e39bc11d93a7280d016e25686f10a22050404a4015895a1c0c2a084670fad004e009808b012604cc0fd40138116024c05d8093002612b400a80131962024c02d857d09aa083c1ae8045068e479c20f900080b7024c3688eee80a7272c75f401d81261c3a00acebf0209004e009802109b21282009c6d1095a1bc4048808b00261c0c3c7804b01261984385878105d20da4281801d002a01fc48e8053112a06d41ae835680a7196c311404b8f0208a430385e8802b) (q (ReplayFast.packedGroup 6 0x43c13580bb03de20d468640e181de00046df8c83035614645268407174500de088808f01de204c0708eb50cb21b0401b87ff0152170a070c0ef011e204c0d58543012a22bc6fe810f1ac2343453c83091bc900de122808f01de15f40d585430e8600dc04a85af046a03844c1825c822303bc0d58543021e33fc69f8dbd149a36d41848094821f03bc461809a82170f3c1eb825a8203300c5018137186503be1ae822681db35841a98cae81d7001c32c857f0e1a02a40d240dd800e1daa06dcd0d0002344a052cd610002359a047c08f06a623d2047caf106c2317a003c08f000e291a040c2331889001e00386cf0d9a07ec1ae82df048a0c047224007800e020414687090e0e036c052845c81b71b3c36883d901b50206040841d1efd020600386cd0da2101404040db800e1b34368881d0a9a105c7ba40a58756118a040c4090a9a3e3a03acd8f1b1619a46c340078102029400386ad01b6050c03a86b10c3a0fb4002898f011d036e00380a5010201d435686b5066e0e5478d4007814a036c193808107361b3c36680070086023c16f824506023b8475381551c89036e05286cf0d9a001c06d82df03f5036e36786cd048a1f12052c08f0d9e0b7c12286cd014a1b341a140a5810a3c12040c08f05be4c0c36782450e121b341a3834f07063bac0e1808108d1023e36686cf03f502161ae8300810305540af81f11d623d5407084ff0ba501d636786cd0e1d011e0ca8dfe806f07b43c1402b821e0d4c013c0f90331009620c882704da50b438a80ea802713fc2ab400d86a60d7c6044001801a000432b80131186009406680c9004d009601586cf004a1c04047402b8026230c0008657021604941f18025027a1c0401b895105ed009e35093711311004e006865703561bbc00980dd004b003400786570661004e00681ab001e004c2a586570dde16ac17b40138356003400786570a862962006c6570002003401288c303560f8c007802b0f86004c1ca834b134e09ac374871d0f52011a009c6570356004c03a834a80270034461802b0002195c085802503560f8c17c800f0d9e1bdc5738013004e152c040887507fe021406a8a63114a008476780030e1a3ad422f8129014a17f418b8516814b2684212803e810b003400781ab0026009c32b8001004a230c085854b010221d42d040818cae1ea41f684f71242084a009c6570002003401288c30356004c3d481750a8608fa009c00d07c61b3c32b88c300561f0c022870d00022b9c0d586f705f2003c43a826b008e150c1d885170bfa004c2c083350289011e2a5886709aa29dc040402b805600340d580270cae0f8c46180450a8605d44ca86cf0e1a1354010404581ce3154068402b8002195c006810b004a230c0d583e3001e1b3c74b854b072a00ac2ef887513262484273402b8056195c000800d004a1ea41f1800f1d2e2b9c0d586f7072a152c46186cf14c600843468a550912000c38680451d6a117c09480db0bfa268431a86a2808b0ec49748b2680570004249400d80020f8c32b813d1a22011437588410df2042c0158025008e00342d040818242064a036c0db0f85003627286cf0bbe187400684e6808f1b3c1938881124a0c843d18921150d00ae02280010b3a00aa022c18300570f8c000861e804f204c0c44025803e4cbc465852f1159000601386b90df2197c0b8800102660d2c19f800f1ca60094022854b004e1afc4b38170804f003c367802700561c0404780470dd61be4036854a808f00ac38086cf011e009c04081330cbe36bc01b882b25d208fc53183e3026a0bf452a81808057009c04081330cbe003c01580470b0214bc76486e70f52128403ac6e904ad011e32f813300561d0c1c2825901a100ae013800f0a6e0204013865f07ee36bc0158047014a098c03640278102197c1fb8daf0266003c465878b0a12382c43380850e3a1d0c37c834b0d8601d401383f309b20cfc4f789b1022102166d784d50df204cc3ee40818cbe0a44128802b1b5e011c099800f1ca60204465878b133a259c2be812b0b5e09740c889bb07e629dc0dd8003029e073c1754081801e04cc097825100da003c29b406d8cbe36bc099802b001e1b3c37488bd076220ac97487471d2e0cfc00085171dee047428240458bbe17840ce40258bc2011c32f89ef006a2b1c1bd4013928e23a417e4001808e04cc32f86cf0002004c06680d503b6077401285ad11de000c022806d06ba11fc1a082650c6602042ef802b07d1020652a84bd0c064992036c6cf150e0ccc2ef8266808b003c3c586e9117a3a5c27a833f04260712012c133001e197c2d7802505221ee2009c00f002616d42478a62804b00940b840298e52180c300923c8027000400780130bbe264c2d9870101d9004e0008047026601140098f130bc2011c099802906ba0e1413383411e521d7a014c047000204cc1338028802704cc00080470026011637488bd0696099c27f833f070e0cea009c04704ce004c099800100530e1c19940138266062a000c65f0d8e00ac6d786c9008e003c0098081005200b404280cd019e068418785b300021f2c1ed40138cbe1b1c0158133001e1b3c00980ef008a01b419f834704b6232c29b406d8d7a0d2c007854f0201011636386bd0d862a8a009c1a902660d1c0078025041e01b41ae8045002501b6000835d00d9) (ReplayFast.packedGroup 6 0x6761ae82d083070d74772407586ba01d205dc35d017505f61ae844482df0d743a8416b86ba1a420b3c35d0979051e1ae863a82870d742ed412586ba256a08bc35d0ac503d61ae876881d30d746ad40c386ba322205fc35d160102c61ae8d8e81530d746a3409d86ba354204bc35d19b501ee1ae8b6a802f0d7400b40618cba0f341bb405f895e00da02ac01f0155014640d803680932b1406d4045828600da01cc391006d00ae24a803680170a34102800a804b01543a5401d803a1c0c01282bb28be0b0405187cd053a0e3411d80e703de017c162941700560aa41d093ab0e36093c08b402b8e020e341cb809700060b9c7838e9b274e0e3c2378116804b00740158297004900ae17a801d003e02a4155806f052e011412e81ed0e021adc36082eb00564eb412681910376053c0738a77072a05f428b402b85d6097410d8701006e0b9c33685551e0e19e446283f305b211bc12980bf03e60a141d280610b7a0124167816f01550096382870305963c5c0d7401d81ce1c04012802b00064b9400e840d1131007601c87050e021c0c00e82bd12fe1efc35540398e0a0e6c15881f9035d00ae38287010e06007c14e838d072e287c1ca937f02ce0aa404e80a9055e08ec0f780b1268201bc38d93ab01ea0974015868f1a5625cc01c402b843a02c438086c10d12130c237848d102a030c17640258266094400f802b04a5007e2bc820711f6007c40f882700f6009404e82eb036e014415893e304761c6c07a875280a315e44fc801e808b1c0474d89e0803f01440d58207008a029c1ec801e80a315e40928183013a23ec103829d071a0d0c028942d08aa059c4e7846f01d2051c0fd40e983f60bac0db823b03de02c434780e902d5060e2bc93e301ce0ad404741258a46049405381fa824b011410383d9024a007c0d541258a4607ea044c659011d00ce3308577011d008693792690aaa472200fc01f0ba61c2c6628547004200cc1dc837d033900ce010854505e2367401940838dee2242019c01f0ba61c2c7348cc50a8e1a640948182803f151444880210dee122c00f802d851e058a00fc545034222442a380210e9a246c0cf803b003e00b401983b90916158449a83e50dee171c2c1851911861f0c01f8089024a262c0018171063a27ec33281a5010619045484083810601620d2c36b088e13c442a4125919e077409285b6811300843a6891b011200c41db848b042a1634251836b0b6e07744c541a1a8e600c4009419f80ba0d6420e840f200506760948089032724243208052831712340b141899fea155483541838112046c31c8908811302244718fca80271d340104007800e004a07ec00701f9060600389bc82e7001c0b94179800e0eca0bac0070f4105c6003828a82c7001c4db415f800e19120a3c0071c85051600388888287001c6ac413d800e21ca09dc0071d7504e600383f0826b001c1e5412f800e155a092c007097504860038614823b001c6ed4111800e3a32087c0071e29040e003813a8203001c69740ff800e040a077c0071da903b6003847481d7001c11440e3800e19c2070c0070449036e00386ca81870d4c48640bb9952045458a40a592e2051c259834c814322ac564409b86be2802047c0070e19021e2b8803680f3001c76a8207009501160038579040e198403c813b015227043ad8f1704920b2a01bc09b008a22bc01b80c3008a02ec01b804506be191c61f4037808a03bc0d5808f0a8600dc224810f010e197c11f80a103be18b45dd40a1806e1124077810f0356023c2a1823f008a191c31a8e0c810f011470386471771011601b8045092e03bc0d5808f0a86038428c810f0d1e00040528dd701b632bc1e180e3126e0d7c11887e51876028426f8086814b04cc32080c2808b01140de4095826e08cc7e9408f821e03840228095011e31440cc8c9d0612317a047c0450372038401b849701d603b401b80ef012a163c24b817906ca112408780d106a60d7c047868f0149023e04780ef035601142a5857d0b5e043c3ba91ab210a0404038896707bd03b604780ef035601142a5857d1bca0d7c129881f186503ae3208baf0c82025402285af021e163c5ba8037092e023c08780e101de06ac022854b0afa1dd409b91aa81c31f0c07780e10002191c53f40e18c8229e2022c037089203bc0d58519011e043c2bc85450a8e0384514803b14b629ac18386e5094e0d7c5018a7d088629e4000881f008a07da070c0ef0356151c0708ba90c8e19046ec80011bad038601b83c301c20d4c5c180370786038407781190356146449b87e906a615ac087807102c603ac09b8ce281d703bc0d585451aa50386077808f0af2043c0d585450eea151c6288b5f193a01c409b81bb1fba234c05dc647196500de07781ab0a32043c01b85450a8e02ec67f8c831b6236d45268119026e131c3b1893d02c502ee07781ab0a8e02ec077808f021e03840d5854501fe03b407540ff8356151c2bc833881db081c9ff827113c903aea1682fb14e216dc3a940e1840e175412881f7110a0e5453882d2806f001c047803701c203fc2bf80eb0baa094432e88530d7e039c1be881102720ea412186ab1e2e027c33588e71d5503ae45780ec81c300dc05d80e11b6102ee00380ef0002023c087857f1d6a039c05d931f05a631541cb80eb056e067a05dc0ef0002)))) (q (q (ReplayFast.packedGroup 6 0x2a60438742813b2a0c54a858f0281011e0238a751515011e2c880468127050468b858f1a41022e2f482990c120ab434c407b893e2a22023c58914d9010e049808b008e010a037c05f038e066c101802b0ede074a021c04300f6197c0454043813a069403781430046010c2a7853b210601c40b5409d80de008c2bd807b07a21d9c03783d10046153c1fd407b834a07ea03ac3e7029900e602f803880df01ec0f2807506a601bc04e4075830605bc34780930116007c1a9819f015602c405480e900ea1ec2054c08b02de1a3c1a980b1033e030c0a38093003e02ac00e816f04a202a407a80b90c5e059a05cc52d078626e426580b90fd20c1432940c3811605bc049801f06a602ac0cf823103ea094407a862f02ce1cec29692e9018503d6055849d0151035e28f843d1145030e260804318fa154408c916a809b13440cd804d0071030601192d907a900860108411128902fe0a0859101ed02ee323863907bd00de0e281cd006d02e60d4821280c710a403140238f16008c0f240b5839639c2057cd851f95008e3c580230115029683e85552109027e0f18e85039200da04cd1d7203205548c04061a65e018204bc5210fe502160fe80d680ff0724047406f8232010a031c3c30ef21fc4229404d821649da023c01f03c9005e2698a44801f197c0234007802e001c019800f002e001c0c940338236191c02940178af2081c2e98113040e1d3c02680f11c260e8c00b833d18f1005e10381130e9e013407883a30686007c08982070af206b43a7804d01e2384c1d180330f5a162c021805d002e03bc04f80990196075c47d83250636126c06d806302fe07ac27d80de80c71ff4331404d822600cc03f804d00c5005ea0a88ed017201bc05a864d002d0136103874f0af201340738150809b15e43d68207035a162c2a288fb0eca007c3a78395067a1bdc0fb80ef009a02144fd81b5126a01b2042c26b021e04e4362817111650136122804d0cba02ba03fc033040e007c17f83a080c7007c045403382261d3c103875300660e8ca1688fb0f5a018c04c8765260d018e03f81130e9e007c1038579035a1d4c01983a3285a018c06e80af001e23ec24d933b067a0c6c0ce816b027a18a40b3407f8ea6044c1038579035a00cc1d1858b0e9e007ca16806301ba075c00788fb000e00bc00d810d02fe02bc065933b03d60c4c19e8455026a03f4042812480c7075c007932b282a23b44118f108067081c2bc81ad03ae23ec4c7848713c2081c2bc81ad03ae23ec4c781cf05f2007c3a780dd015e006c0ed40078aea001c10385d3014e044c0218007040e32c42ba81ad020e017424d834d1176037a003c007014e04cc08b40078aea01fc2e980a70086044c003814f01ea32c42ba820100c6029401980bf09320572019c0a70226001c0a78063097e1b04019817d06be01ea031c07f014e010c0898007029e32c405d852901ea025c06080630056041c0ae849902b602fe05f80c28183416420e927c812f017c2678063250101fe0898007029e029c6588043017614a403f8209040203042af8f570d761b14097815280ff044c0538043000e053c65880bb012e03d403f811700f605a405fc115017d01fe08980a7000e053c03f87c1020a03d40adc81909d104163b084cf0c4a0eec232844b017d01fe0898007029e029c021807f020a28ac0a9407f800e039c089807f196215d429e802f003611442e581518746023c07882b50ed9053e0538cb10aea081c0d681070209001e00380a7040e0792003c575000e174a031c0bb0b22025a003c113014e1f04658814f1c960c9c1948063000e07b40fd85df02cd053e08980a7008632c42ba81c3097e1aec36086c902e201740a78151082239ea0a7c15b029e3f741fc8fde8387044c65888bb014e010c02e80df883a100c06f4169814e005c2ba856702ea207c2744097812e0454435410ba4fa15548e540059da205a4267806b01b607b476880050216070c1c283671149070e0b486c3000a042c267810109b215f476883d107ae0d2c3c1881f02e6398c2f98111021a070c0ed82111c7e00e439f806d036624740da421183da032c53880af036a083e0488b4882bf1b9c0af878b041e14520afce0b079e0f5c102878b0dce14540af94471399083e0028e0b07a20f3c461810b12a205d4073935d03c6000a0afc5df000a0b6c1468d9d0a2a29c438f815e840b1b9c69185df0dae185c3818e0b01b507e631c81318c82077a048c1310816024201cc1c7007107d60ce823700f507ce3c586350c8205040008e171c522a341848d7883e307c4313863516ed07c65bc86411a3107be0f68b790c8e347a0f6c62d0c6a077a0f5c5530b6d078e2a983f283b7154c994403787de00da0e9c393006d074617e8036839f168c01b41cd8b4a00da0e4c573006d071e2b78036838b15b401b41a9896a00da0bac701006d001e0ed800682df06a40b7415f82ea057a0e1c1d508f104e6361813883431bd4986843080f706a410f864700f502460d0809121c20a7c872409181222a5a0dec001035106ee14481bb02b6053c7e982731fa906ee219827f08ed06e618785e901b506de1228289027e06be7dd82792261005607080148353024c0d2c1330115068690790d90542485a092c3d9024a460490a9203203219cc8eb417f82fe00da0cfc35d12f1) (q (ReplayFast.packedGroup 6 0x1074005863903be4c7c34f80e301b600842f3808b130a22fc5ee40258056010a00cc04309b2133c01180190f92165406780250c82002c015c00102bd009612e802d01c61f6200cc043040a1a6c122813f003200ec32087c6803301c402e80df1f75004e0218019004606ac0048ed100521bdc19e84d5099e01ac09986130202207c0128013036a2ada009c043035600a419e802300320024768806b0c26135440f8e03029204cc26c80a70736004c03640198086008c0d580091da200a419e84d9014e0064035803107360bec14380011c060524015806c8063010c0d58009099e00a437b8019019a008c768833d04d601ac01680050192031c06a81b501a6077c088862d041d00ae0f981f08033010c014833d0356008c0a580091da21bdc26a84d9099e00140d38019016601ac080802b005a06d43e18111023d00b61d480e1049500ae0218029067a06ac37b8009099e008c768814b003201ac080800509aa02cc26c80a70e6a023c036802b000217cc2f781bb01b60d54478820b031d00ae0218009035600a40118ed1067a1bdc035811d099e380c3a281b88033010c0d580050012133c26c8029067a1bdc0118ed102960f4c1e8824500561354053806b020200b4106869b00da06dc00c81971ac601da016c04300520cf40d586f70012133c0118ed100d6040400284d902960f4c1e8824500561124053838d06ea00b439a869b00da06ec14081b700820062016c04300520cf40d586f70012133c0118ed100d604041e881b513922ada015c0c7184a01ac078805700d900a602180b90011004e0f680bb1571002602181ab0106010c1a58023014e06ac00288c3051e004c38584cd038e00241cd92d9089e1cfc35080e30056012c01480b680570a3416d8073006202d2004c0430356004c26688c3051e038c021857b038e0d2c01181ab11860a3c004802b009a041c2ad817300e60ef44b4402b8086002401188c30059008602385890b2206ec5d84009808606ac26b857b038e1c2c4618005014e008c06580d502960134146848d091601cc00486991ce2006c01880ad05e239a43a0802111e206ec0f48a8100dd008602e8047004100a6344861b005202740498141026e46348c382772359004e02180a7000a00ac96c80d5118602140118013069a04b4026828d091601cc01c4013808606ac053800525b2035401184b100be13444a7801300e60a3402580b700ba011a015c0430356230c0428023000a012403e873f005601441a684b1096625a405a807280571ef43c9802b12d201ca042c0231a963a7c1a6404980860014147893f0c79004604c841707fa406a002c0430356008c2be800511861dd400886f7009203540fe807d851e058c026c04b00ca105c1fe907480971074207840320d10126021804b030a06ac2be80110dee008c4618775000a0134032841d080601248344065a0da46848f681550f8609e413f9239288e486a026c04303560014008804b030a1bdc461841707fa103c83a804980460a34147818b02f21d34178803900e604e407d80488097010c00888c3034e080c0d586f7000a029c011804d0c56012c03e86d700d60124362861d1166019407d807280fb010c0538023009a18ac002828d00e600142be819b01f60d32039c06f00e601f420b80a51ff501f6948855523a101ce20e840f031101be010841d081e41c2025c043014e008c026862b00220e6c461804b134a09a434f81ef03da050405f82930f86077c5e2849f03b1012e025804c80af04040da404d800a01bc028404b808600441cb88c3009603440538023000a18ac05b80bf073607b402180a7004615f446180011e56091413581b500fa164454e404b8086029c01180050afa18ac05b80bf00960d343608eb503d9012e2be81a31d7a07b2008c04311860014011834b134e1aec008804b0716039405e81568097010c00289a70046035417081568023010c2be800506961aec1a681230e3a00440fe839f0746075403940118086230c1c580430afa00141a586bb069a06ac05380230021008694b841721090046037862b0046055c146819b00420132002c0430afa00143a18023118601ac14687c927fe000a002c04303561364267857d00461c0c46180c30dee0014008865f0bbe175428a82051d1e036c0758121061d0046021800501ee06ac2be80c30dee1c0c26c8785099e0054008810308c2015c08881b10096043406d84c5036a183432380910c8210b2025c79b00461a1c23880eb1b49004602181ab002215f4267870301861bdc00a80f71186198c0c080a302890046021800501ee230c381857d035613643c28f2b1ac6031457d81b30d3e1a040424005808606ac06186f700460014021804b01d206ac06186f7099e1c0c461810101ee15f400a8011156e358c07a40f78086030c0d584d90afa0e6c05840f5808606ac3a28e0301861bdc4618703099e04740dc404b808606ac06186f7099e1c0c461810100463b442be877509b20e541cb804b00da06d42f9802481d3010c0d580c30dee133c38188c300463b442be877501ea040407440f58086008c002c0010bde0012074c0e903e2100c8199063062a3f8a074cfdf205e417c18a81f08187010c05cc023134e3b4428340b18366012c22640ab80861b9409b83070356146408c84c70ec61eac0b087e70631) (ReplayFast.packedGroup 6 0x10c01d8015000a06ac2a58009040e15e400793e3101e039c3a18cc503ba00840ab812b01610086002848b0e9a1d5c48d84fc801f010c0048015000a06ac2a58007040e15e419e80030e86003c00e87750076009c0ef80210046065401240278086002400a80050356152c00382070af20cf40018743001e00743ba801f007600042f2802580120054002864100e232146508c9118a60f0c0ff402383be00843208e79198d00760218005035604ac1ec8bad0162000413281c103bd003e021833d03561bdc00a80050a96081c34780230042065402c40098012003c00185d50045003e001804300123ad42ea802a801700740814009808600240058015001e255432e88c31bfe0184491400f8012002c00a88510086230c0074009808600540d58519004a009c017800904b2106449f8199010e00b4655807b028100b6021849f03561464016809715aa05b46324009808600bc012800b002a06ac28c8ca11986332c1178009033100be012802f006200262bb80088063010c00a800502b100be0218027004a00540d585190002096420c8ca715b2333466c893f03321b842c7808700ea1fb42fc87e10f5e202c0c6885c805b127c2c286e107ce347469340278086009400580150356001464884190a95009600287130d6600541b9803b00e22bcc0218015000a06ac2a58577000e04a401d800b07ce00944cd8ad30cba2b047e3402580860f9c3708007035614643ef87e90fd615ac6938e7302c9002e02181f9002a00140d5854b00160372004c043000a04a4004893e802b010c0d585450332005424f8025004e196432e802b8262331a013c043004a06ac2a28199002a125c002803b004e000432d83d9190a2d641228beb01b201c446340258086009400081ab0a8a066400a8497005632143208b588057010c012802b00063ad2015c025005a00ac3208043035615140cc803b000a2d6c5b68109153d00b60218005004a000401d81ab0a8a06646488ccb15a60424015c175010e0222012c043035615140cc8015093e00ec00280f903be325c038802d198e00ac01283c107f200bc3dd8c3d02ea02a2017ce690baa15fc59e823c8057010c0d585450332005424f80f90fd215ac01585d5003a16c2015c043035615140cc8015093e00ec28c8005005500b602181ab0a8a066400a849f026100ae3dd8ad903ce0592012c0430356146400284cb1486011408d4015808606ac00a850309f215140cc803b0a32001400188c30bfa009403886410c6a191c016800119861b5c09d8031005624240f3802f0de900c602180011996001464881ab09fe13e42a281991d6a0f64642809f078607442c49070805b008466386d70425009602188c3000606ac00a850309f2009401081df0dae084c0114025808600145ad8015118617f400181ab09fe140c27c8545033200ec28c800116da2d8c1e3862703422d9401586d702763ad4436809f16b207442c48062802b010c00a8001026613143208564802b000c00a8005005a00943208647198e325c2ea83c3190d00b602181ab0a8a066401681e10a321ba41a580150042171440585f710121f841cd88c3007600c403886410c8e1084824906d198e0f9413e88750cbe105480f40318086000c0d580050a322d6c0ef8a430046072440f85e4805f010c40585f510121f8401d8005035614640b28071082e132c5ad402d80861ba4001803b000a017401680010042177c07f832c805b010c4618015007601740148265000606ac2a28199000a1f541f0804d00ca13ec14080248053001474a4025800a2d6c1e383c316c617545ac4015807600a4012839b03c20014094802d00e2004c00a81be805b010c01d81ab0a8a00a4012806700060cf400281290dd2014c5a99157015e441418a84f701c644fa015c043153e19043238ad300022b62014c00502520572012c0050252017401d40238c72191c5b1402183da33343238b648037016c0cc4019886e06ba00ac043067a00547dc8279288e447200ac043067a0e6ca2381c08027010c3238641023600044844003800601aa005c043000a04a40048191000200ca004c00503260642001c04311861adc1a5828f00860f940ba87050356165416c825d0846155433680031cca3c5c62a8397003a11f416140058086008c0538005001205d4732806b0c560a342fd4009808606ac014833d0046004c005800f0012184c701814909aa1bdc2678015026613640718019003601b40dd86470c822a3a00dc0430016184c0d58009099e00a419e86f701c6006426c84d50026008c00788e10e8a380c00d804f029200540998005014e0a343e4859501aa00e405d8e7103be02340dd864113bd006e07680350a021b5a00cc043035600a4005813300261bdc00484d5000a029c96c80c116f5002e0218013035600a437b833d0012135426780050046002c083855b007a05240a58d3d005e006c1d480c901aa0b4c13281870f92036c30d81810d121e3432c88de8017010c0098009035600a437b833d09aa13642678005014e002c033839b25b203040d382d30dae00b407180db0c3606d434482950f860a1c059811e8017010c0098009035600a437b833d09b2133c00280a7004600643e1806d00ba1f241d68595083a0094122800b204204fc806400b848a01b4246813900460a3401c87c300ba))) (q (ReplayFast.packedGroup 5 0x37c200bc1371fa5004602180150016007c0d58003000e2acc122857900f200ac007833d18721dd41038023001202643208080800f010c005802b001e01c400680150af20cf461c8775040e000c07780070046001400e801107863f1448d8a5100990046005801f004619fc004400f8016007c0118009065e010c00a800b003e001c61c802b00060cf400280011d6a0f641228469002e44dc80c891b0052102c13c8a5104ca4812006c00b003e0024002809b0086002c00f800d0002009c00a824500063ad400283d90af20cf461c8775040e001c015807100223eec48d8a50801b002c00f80230012001420d400b8086003400580031d6a008c21a400d8086006c00480210232003401580f3001e04cc000856480370014007813304e9003e01080430046005419e80090c1e003c3f4859b0fbe0034015802300120014183802d191e006c18880251c3100b6021802b0012003c3f4859b06be1f7c0068023002a0cf40028031004a30c432f802d04d600ba012c0230006002408c895306a608c421a881f0cbe27340e484a9004a35fa018c02b001a001401880710786125c1ec906c8063008c0028ddd0c8200aa017c02f04aa378a017c02b00e2125c819400f801a003c0118009000a10bc6a7400d801a00240118c72801b04cc00680088057008c0ef81330989008e3238023000a0cac00440278012001405040238012008c08c8020804700241a98361004600840138647005500b60218015067a001411f402b805a00ac550800b16fd00b602a8aa0805700ac32f8003093a00b403f8aa0805b197c0048e7f09521f943ef87e909be166c4a9802504620dec4e683c108a62f4a015c043002a0cf45b7402780120d4c3238639170d0096004895315d61102011c00906be0d4c3238b3a802b010c4618014804305dc004401580860d2c374800900d200541a9835f181900560218069000a09d4021806900120d4c004803f015618fa007c3530013010c0048015000a06ac01d854b000e003c0948021067a008c1ec92e90002052401280711f6a191c653813718ad009602180050012008c1ec81ab0042000c19e800f002a152c003803b16ba2d6c5b68b5301ae071440f86968047010c010833d000a003c09480150356152c003803b004a2d745ad8b6d00462d4c06b81372206041c0a58e9f006d009602181ab000a003c09480150a96001c01d80711f8a010c01d8071035600140078129002a152c003840f1f9500860218005001e04a400a81ab0a96001c01d802122922084011c009000a0d6a010c043000a003c09480150356152c003803b1f82269c0388b651da22d741f3914a801f) (q (ReplayFast.packedGroup 3 0x22000c0430006008c0028001074d0016001802b0012001411b8954800b001c1228005000604a40158013081e44ea003c245000a001c0058127008600540028003025200ac19e801304ca0062005c005000604a40158013226d001e00188030011000e021802b002a000c19e8009000a002c61c801f0af2081c3ba800f00e2001c0008eb507b209140068fdd013208e409b817a801b010c00a800b003e001c000824500063ad4015800f00e200342bc833d18721dd400483c3078e10ac68080171b6d001e021800b0056003c038800d002a15e419e8c390eea007c01180030012001c559824500220f1c68d8c45012a) (ReplayFast.packedGroup 1 0xa00043208002800b06f400286470005000600083f4800b000439340039b260006000813300120d8401180031492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40299 : (runProg 6 (evenMask 217) (s40299,get4 s40299 0) p40299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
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
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h68 h76 h84 h87 h90 h93 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s40299 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R (R Z6783 u28 28) u68 68),(R u1 Z4 1)⟩,⟨Z794,(R Z4774 u76 76),Z7492,Z794⟩,⟨(R u36 Z1823 36),(R Z5208 u93 93),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2619 52),Z5820,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4032 u76 76),(R Z6871 u68 68),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z989 52),(R (R Z4882 u76 76) u127 127),(R Z7763 u28 28),(R u52 Z989 52)⟩,⟨(R u7 Z1996 7),(R Z5363 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2857,(R Z6084 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),(R Z4263 u90 90),Z7044,(R u65 Z418 65)⟩,⟨(R Z1232 u87 87),Z5010,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2223,Z5458,Z2223,Z2223⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6356,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4570,Z7207,(R Z646 u93 93)⟩,⟨Z1585,(R (R Z5105 u84 84) u93 93),Z1585,Z1585⟩,⟨Z2396,(R Z5579 u93 93),Z2396,Z2396⟩,⟨Z3500,(R Z6636 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3808,(R Z6803 u68 68),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R Z4796 u76 76) u90 90),Z7571,(R u65 Z843 65)⟩,⟨(R u36 Z1840 36),Z5239,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2665,Z5850,Z2665,Z2665⟩⟩,⟨⟨Z289,Z4096,Z6902,Z289⟩,⟨Z1079,(R (R Z4907 u84 84) u93 93),(R Z7824 u104 104),Z1079⟩,⟨(R u36 Z2048 36),(R Z5384 u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6168,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4299 u90 90) u117 117),(R Z7072 u28 28),Z473⟩,⟨Z1372,(R Z5041 u127 127),Z1372,Z1372⟩,⟨(R u36 Z2247 36),(R Z5502 u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3321,Z6428,Z3321,Z3321⟩⟩,⟨⟨Z683,(R Z4636 u117 117),(R Z7267 u104 104),Z683⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5138 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2428,(R Z5637 u127 127),Z2428,Z2428⟩,⟨Z3550,(R Z6716 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z6826 u68 68),(R u1 Z40 1)⟩,⟨Z909,(R (R (R Z4825 u76 76) u93 93) u127 127),Z7617,Z909⟩,⟨(R Z1920 u117 117),Z5292,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u52 (R u36 Z2682 36) 52),(R Z5968 u68 68),(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4147 u84 84),Z6928,(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),Z4929,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R (R Z5402 u90 90) u127 127),Z2136,Z2136⟩,⟨(R u121 Z2959 121),Z6224,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z535,Z4364,Z7104,Z535⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5064 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2269,(R Z5537 u93 93),Z2269,Z2269⟩,⟨Z3376,Z6500,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R Z4708 u127 127),Z7308,(R u7 Z719 7)⟩,⟨Z1712,(R (R Z5171 u84 84) u127 127),Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5731 u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R (R Z6738 u28 28) u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3986 u76 76) u90 90),(R Z6850 u68 68),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z4863 u76 76),(R Z7737 u28 28),Z943⟩,⟨Z1969,(R (R Z5333 u90 90) u93 93),Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R (R Z6012 u68 68) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4192 u90 90),Z6975,(R u7 Z338 7)⟩,⟨Z1197,Z4953,Z1197,Z1197⟩,⟨Z2187,(R Z5422 u93 93),Z2187,Z2187⟩,⟨(R u57 Z3032 57),Z6294,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4408 u93 93) u117 117),(R Z7153 u104 104),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5081 u84 84) u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2332,(R Z5560 u93 93),Z2332,Z2332⟩,⟨Z3430,Z6580,Z3430,Z3430⟩⟩,⟨⟨Z758,(R Z4746 u76 76),(R Z7444 u28 28),Z758⟩,⟨Z1763,(R (R Z5191 u84 84) u127 127),Z1763,Z1763⟩,⟨(R u121 Z2541 121),(R Z5778 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z6758 u68 68),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3759,(R (R Z6788 u68 68) u104 104),(R u1 Z10 1)⟩,⟨Z804,(R Z4782 u76 76),(R Z7496 u104 104),Z804⟩,⟨(R u36 Z1827 36),(R Z5224 u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2651,(R Z5827 u127 127),Z2651,Z2651⟩⟩,⟨⟨Z261,(R Z4052 u84 84),Z6884,Z261⟩,⟨Z1038,(R Z4887 u76 76),(R Z7777 u104 104),Z1038⟩,⟨(R u71 Z2019 71),(R Z5371 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6108,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4274 u90 90),Z7053,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5016,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R Z5480 u127 127),Z2230,Z2230⟩,⟨(R u126 Z3205 126),Z6368,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4592,Z7224,(R Z651 u93 93)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5110 u84 84) u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2404,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2404,Z2404⟩,⟨Z3506,Z6660,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R (R Z6808 u28 28) u68 68),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4805 u76 76),Z7585,(R u65 Z851 65)⟩,⟨Z1879,(R Z5246 u127 127),Z1879,Z1879⟩,⟨(R u52 Z2670 52),(R Z5856 u127 127),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z293,(R Z4121 u84 84),Z6909,Z293⟩,⟨Z1103,(R Z4912 u84 84),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z5388 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4307 u90 90),Z7076,(R (R Z489 u76 76) u90 90)⟩,⟨Z1377,Z5048,Z1377,Z1377⟩,⟨(R u36 Z2251 36),(R Z5510 u93 93),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3326,Z6448,Z3326,Z3326⟩⟩,⟨⟨Z696,Z4662,(R Z7278 u104 104),Z696⟩,⟨(R u1 Z1666 1),(R Z5149 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,(R Z5647 u117 117),Z2434,Z2434⟩,⟨Z3570,(R Z6720 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R (R Z6834 u68 68) u104 104),(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4849 u76 76),Z7636,(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R Z5302 u127 127),Z1924,Z1924⟩,⟨(R u52 (R u36 Z2686 36) 52),(R Z5980 u68 68),(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4160 u84 84),(R Z6936 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z4938 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5406 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6244,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4383 u93 93),(R Z7129 u28 28),(R Z543 u76 76)⟩,⟨(R u30 Z1449 30),(R Z5068 u84 84),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2289 u100 100),(R (R Z5541 u93 93) u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3385,Z6524,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4719 u117 117) u127 127),(R Z7354 u28 28),(R u7 Z725 7)⟩,⟨Z1729,(R Z5178 u84 84),Z1729,Z1729⟩,⟨Z2484,(R Z5746 u127 127),Z2484,Z2484⟩,⟨Z3661,(R Z6742 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z152,(R (R Z3995 u76 76) u93 93),(R Z6856 u68 68),Z152⟩,⟨(R Z967 u84 84),(R (R Z4867 u76 76) u127 127),(R Z7742 u28 28),(R Z967 u84 84)⟩,⟨(R Z1974 u104 104),(R (R Z5337 u90 90) u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2827,Z6032,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4211,(R Z6993 u28 28),(R u7 Z342 7)⟩,⟨Z1201,(R Z4965 u127 127),Z1201,Z1201⟩,⟨Z2196,(R (R Z5427 u93 93) u117 117),Z2196,Z2196⟩,⟨(R u121 Z3047 121),Z6308,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z603,(R (R Z4420 u93 93) u127 127),Z7162,Z603⟩,⟨Z1555,(R (R Z5085 u84 84) u90 90),Z1555,Z1555⟩,⟨Z2346,(R Z5564 u93 93),Z2346,Z2346⟩,⟨Z3441,Z6600,Z3441,Z3441⟩⟩,⟨⟨Z773,(R (R Z4750 u76 76) u127 127),(R Z7452 u28 28),Z773⟩,⟨Z1791,(R Z5195 u90 90),Z1791,Z1791⟩,⟨(R Z2556 u117 117),(R Z5795 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3715,(R Z6764 u68 68),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z6794 u68 68),(R u1 Z16 1)⟩,⟨Z808,(R (R Z4788 u76 76) u90 90),(R Z7512 u28 28),Z808⟩,⟨(R u36 Z1831 36),(R Z5228 u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2657,(R (R Z5834 u117 117) u127 127),Z2657,Z2657⟩⟩,⟨⟨Z268,(R Z4060 u90 90),Z6889,Z268⟩,⟨Z1047,(R (R Z4893 u76 76) u127 127),(R Z7803 u104 104),Z1047⟩,⟨(R Z2024 u104 104),(R Z5376 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u52 Z2885 52),Z6124,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z436,(R Z4283 u90 90),Z7059,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5020 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2238,(R Z5484 u117 117),Z2238,Z2238⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6384 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),Z4598,(R Z7249 u28 28),(R u30 Z655 30)⟩,⟨(R u30 Z1609 30),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2413,Z5610,Z2413,Z2413⟩,⟨Z3522,(R Z6676 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R Z6812 u68 68),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4817 u76 76) u93 93),(R (R Z7592 u28 28) u104 104),Z864⟩,⟨Z1894,Z5274,Z1894,Z1894⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z5867 u127 127),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨Z297,(R (R Z4126 u84 84) u90 90),Z6918,Z297⟩,⟨Z1114,(R Z4916 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z5393 u90 90) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),(R Z6194 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z496,(R Z4315 u93 93),Z7082,Z496⟩,⟨Z1388,Z5054,Z1388,Z1388⟩,⟨Z2255,(R Z5514 u93 93),Z2255,Z2255⟩,⟨Z3351,Z6464,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u94 94),Z4683,Z7294,(R Z703 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5158 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u127 127),Z5709,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3609,(R Z6725 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3903 u84 84),(R (R Z6841 u28 28) u68 68),(R u65 Z69 65)⟩,⟨Z919,(R Z4853 u76 76),(R Z7648 u28 28),Z919⟩,⟨Z1937,(R Z5319 u90 90),Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5992 u28 28) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),(R Z6941 u104 104),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z4944 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R (R Z5412 u90 90) u117 117),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6260,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,(R Z4396 u93 93),(R Z7134 u28 28),Z548⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5072 u84 84) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5549 u93 93),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3412,(R Z6548 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),(R Z4732 u127 127),(R Z7372 u104 104),(R u71 Z740 71)⟩,⟨Z1755,(R (R Z5182 u84 84) u127 127),Z1755,Z1755⟩,⟨(R Z2503 u128 128),(R Z5752 u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3668,(R Z6748 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4006 u76 76),(R Z6860 u68 68),(R u36 Z161 36)⟩,⟨Z973,(R (R Z4872 u76 76) u117 117),(R (R Z7749 u28 28) u104 104),Z973⟩,⟨(R u7 Z1981 7),(R Z5343 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2831,Z6048,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z363 71),(R Z4239 u117 117),Z7002,(R u71 Z363 71)⟩,⟨Z1207,(R Z4971 u93 93),Z1207,Z1207⟩,⟨Z2210,Z5432,Z2210,Z2210⟩,⟨(R u121 Z3060 121),Z6320,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z618,Z4464,Z7185,Z618⟩,⟨Z1564,(R Z5089 u84 84),Z1564,Z1564⟩,⟨(R u126 Z2382 126),(R (R Z5568 u93 93) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,(R Z6610 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z777,(R (R Z4755 u76 76) u84 84),Z7468,Z777⟩,⟨(R Z1814 u100 100),(R Z5200 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2596,Z5804,Z2596,Z2596⟩,⟨Z3722,(R (R Z6769 u28 28) u68 68),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R Z6798 u68 68),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z4792 u76 76) u90 90),(R Z7527 u28 28),(R u1 Z814 1)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5232 u93 93),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R Z2661 u116 116),Z5840,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z284,Z4082,Z6895,Z284⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4901 u76 76),Z7812,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u36 Z2042 36),(R Z5380 u90 90),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6144,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z456,(R Z4292 u90 90),Z7064,Z456⟩,⟨(R Z1364 u28 28),Z5033,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z5494,Z2242,Z2242⟩,⟨Z3317,Z6408,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z666 30),Z4616,(R Z7254 u28 28),(R u30 Z666 30)⟩,⟨Z1640,(R (R Z5123 u84 84) u117 117),Z1640,Z1640⟩,⟨Z2423,(R Z5628 u117 117),Z2423,Z2423⟩,⟨Z3545,Z6708,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z6818 u68 68),(R u1 Z36 1)⟩,⟨Z882,(R (R Z4821 u76 76) u93 93),(R Z7607 u104 104),Z882⟩,⟨Z1899,(R Z5284 u127 127),Z1899,Z1899⟩,⟨(R u52 (R u36 Z2678 36) 52),(R Z5872 u127 127),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4132 u84 84),Z6923,(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),(R Z4923 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5397 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),Z6208,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z514,Z4350,Z7088,Z514⟩,⟨Z1392,(R Z5058 u84 84),Z1392,Z1392⟩,⟨(R u36 Z2259 36),(R Z5518 u93 93),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3357,Z6480,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4698,Z7300,(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5166 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z5720,Z2454,Z2454⟩,⟨Z3620,(R Z6733 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,(R Z3976 u76 76),(R (R Z6845 u28 28) u68 68),Z88⟩,⟨Z938,(R Z4859 u76 76),(R Z7713 u104 104),Z938⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5325 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),(R Z6002 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,(R Z4180 u84 84),Z6952,Z334⟩,⟨Z1187,(R Z4949 u90 90),Z1187,Z1187⟩,⟨Z2177,(R (R Z5416 u90 90) u127 127),Z2177,Z2177⟩,⟨(R u57 Z3021 57),(R Z6276 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z555,(R Z4404 u93 93),Z7142,Z555⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5077 u84 84) u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5555 u93 93) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,(R Z6560 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R Z4736 u76 76),Z7404,(R u71 Z748 71)⟩,⟨(R Z1759 u100 100),(R (R Z5186 u84 84) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2507,Z5765,Z2507,Z2507⟩,⟨Z3675,(R (R Z6754 u28 28) u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4019 u76 76),(R Z6866 u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z980 52),(R Z4877 u76 76),(R Z7755 u28 28),(R u52 Z980 52)⟩,⟨(R u7 Z1990 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,(R Z6064 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z389 1),(R Z4255 u90 90),Z7037,(R u1 Z389 1)⟩,⟨Z1228,Z4981,Z1228,Z1228⟩,⟨Z2219,(R Z5439 u117 117),Z2219,Z2219⟩,⟨(R (R Z3118 u116 116) u128 128),Z6336,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z625,Z4543,(R Z7197 u104 104),Z625⟩,⟨Z1574,(R Z5097 u84 84),Z1574,Z1574⟩,⟨(R u126 Z2390 126),(R Z5572 u93 93),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z6620,Z3472,Z3472⟩⟩,⟨⟨Z783,(R (R (R Z4764 u76 76) u84 84) u117 117),Z7483,Z783⟩,⟨(R u36 Z1819 36),(R (R Z5204 u90 90) u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2610 u116 116),(R (R Z5813 u117 117) u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3738,(R Z6773 u68 68),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z6785 u68 68),(R u1 Z5 1)⟩,⟨Z798,(R Z4776 u76 76),Z7493,Z798⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5214,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2620 52),(R Z5822 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4038 u76 76),(R (R Z6874 u68 68) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z4884 u76 76),(R Z7765 u28 28),Z1023⟩,⟨(R u7 Z1997 7),(R Z5365 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6092,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4264 u90 90),Z7045,(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5011 u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2224,Z5459,Z2224,Z2224⟩,⟨(R u126 Z3197 126),Z6360,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z647,Z4582,Z7208,Z647⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5107 u84 84) u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2401,(R (R Z5580 u93 93) u127 127),Z2401,Z2401⟩,⟨Z3501,Z6644,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,(R Z6805 u68 68),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4797 u76 76) u90 90),Z7577,(R u65 Z845 65)⟩,⟨Z1871,Z5241,Z1871,Z1871⟩,⟨(R u52 Z2667 52),(R Z5852 u127 127),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z290,Z4104,Z6903,Z290⟩,⟨Z1082,(R Z4908 u84 84),(R Z7826 u104 104),Z1082⟩,⟨Z2054,(R Z5385 u90 90),Z2054,Z2054⟩,⟨(R u57 Z2939 57),Z6172,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z484,(R (R Z4300 u90 90) u117 117),Z7073,Z484⟩,⟨Z1373,Z5042,Z1373,Z1373⟩,⟨Z2248,(R (R Z5505 u117 117) u127 127),Z2248,Z2248⟩,⟨Z3322,(R Z6432 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z689,Z4644,Z7272,Z689⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5140 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2429,(R Z5643 u117 117),Z2429,Z2429⟩,⟨Z3551,(R Z6717 u68 68),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R (R Z6829 u28 28) u68 68),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4834 u76 76) u117 117),Z7622,(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5295,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u52 (R u36 Z2683 36) 52),(R Z5972 u68 68),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4150 u84 84),Z6932,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z4931,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z5403 u90 90),Z2151,Z2151⟩,⟨(R u121 Z2960 121),Z6232,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z538,(R Z4371 u93 93),Z7107,Z538⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5065 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2271,(R (R Z5538 u93 93) u117 117),Z2271,Z2271⟩,⟨Z3378,Z6508,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z4711 u117 117),Z7309,(R u7 Z720 7)⟩,⟨(R u36 Z1723 36),(R Z5172 u84 84),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2479 u64 64),Z5736,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3649,(R Z6739 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3988 u76 76) u90 90),(R (R Z6851 u68 68) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z4864 u76 76) u117 117),(R Z7738 u28 28),Z958⟩,⟨(R Z1971 u104 104),(R (R Z5334 u90 90) u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2821 u117 117),(R Z6016 u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4199 u93 93),Z6976,(R u7 Z339 7)⟩,⟨Z1198,Z4955,Z1198,Z1198⟩,⟨Z2188,(R Z5423 u93 93),Z2188,Z2188⟩,⟨(R u57 Z3033 57),Z6296,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4412 u93 93),Z7155,(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5082 u84 84) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2334,(R Z5561 u93 93),Z2334,Z2334⟩,⟨Z3433,(R Z6584 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z762,(R (R Z4747 u76 76) u117 117),(R Z7445 u28 28),Z762⟩,⟨(R Z1764 u100 100),(R (R Z5192 u84 84) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2542 121),Z5780,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R (R Z6759 u68 68) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R Z6789 u68 68),(R u1 Z11 1)⟩,⟨(R Z805 u76 76),(R (R Z4784 u76 76) u90 90),Z7498,(R Z805 u76 76)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5225 u93 93),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2652,(R Z5828 u117 117),Z2652,Z2652⟩⟩,⟨⟨Z262,Z4056,Z6885,Z262⟩,⟨Z1041,(R (R Z4888 u76 76) u127 127),(R Z7798 u104 104),Z1041⟩,⟨(R u71 Z2021 71),(R (R Z5372 u90 90) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6112,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4275 u90 90),Z7054,(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5017 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z5481,Z2233,Z2233⟩,⟨(R u126 Z3207 126),Z6372,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,Z4594,Z7227,Z652⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2405,(R Z5584 u93 93),Z2405,Z2405⟩,⟨Z3517,Z6664,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R Z6809 u68 68),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z4813 u76 76) u93 93),(R Z7588 u28 28),(R u65 Z853 65)⟩,⟨Z1885,Z5262,Z1885,Z1885⟩,⟨(R u52 Z2671 52),Z5860,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z294,(R Z4122 u84 84),Z6910,Z294⟩,⟨Z1105,(R Z4913 u84 84),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R (R Z5389 u90 90) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6184,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4308 u90 90),(R Z7077 u104 104),(R (R Z490 u76 76) u90 90)⟩,⟨Z1378,(R Z5050 u127 127),Z1378,Z1378⟩,⟨Z2252,(R Z5511 u93 93),Z2252,Z2252⟩,⟨Z3333,Z6452,Z3333,Z3333⟩⟩,⟨⟨(R Z699 u94 94),Z4666,(R Z7284 u104 104),(R Z699 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5151 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,(R (R Z5649 u117 117) u127 127),Z2438,Z2438⟩,⟨Z3574,(R Z6722 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z6836 u68 68),(R u65 Z66 65)⟩,⟨(R Z915 u90 90),(R Z4850 u76 76),Z7637,(R Z915 u90 90)⟩,⟨Z1925,Z5305,Z1925,Z1925⟩,⟨(R u52 Z2688 52),(R Z5984 u68 68),(R u52 Z2688 52),(R u52 Z2688 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4162 u84 84),Z6937,(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z4939 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5407 u90 90) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),Z6248,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4387 u93 93),(R Z7130 u28 28),(R Z544 u76 76)⟩,⟨(R u30 Z1450 30),(R (R Z5069 u84 84) u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5544 u93 93),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3386,Z6532,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4720 u117 117) u127 127),(R (R Z7357 u28 28) u104 104),(R u71 Z733 71)⟩,⟨Z1743,(R (R Z5179 u84 84) u117 117),Z1743,Z1743⟩,⟨Z2487,(R (R Z5749 u117 117) u127 127),Z2487,Z2487⟩,⟨Z3663,(R (R Z6743 u68 68) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3996 u76 76) u93 93),(R Z6857 u68 68),Z158⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4868 u76 76),(R (R Z7743 u28 28) u104 104),(R (R Z968 u84 84) u87 87)⟩,⟨Z1975,(R (R Z5338 u90 90) u93 93),Z1975,Z1975⟩,⟨Z2828,Z6036,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z343 7),Z4221,(R Z6995 u28 28),(R u7 Z343 7)⟩,⟨Z1203,(R Z4966 u93 93),Z1203,Z1203⟩,⟨Z2198,(R Z5428 u93 93),Z2198,Z2198⟩,⟨(R u121 Z3048 121),(R Z6310 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z606,Z4434,(R Z7163 u104 104),Z606⟩,⟨Z1557,(R (R Z5086 u84 84) u90 90),Z1557,Z1557⟩,⟨Z2347,(R (R Z5565 u93 93) u127 127),Z2347,Z2347⟩,⟨Z3443,Z6602,Z3443,Z3443⟩⟩,⟨⟨Z774,(R (R Z4751 u76 76) u84 84),Z7461,Z774⟩,⟨Z1805,(R Z5197 u90 90),Z1805,Z1805⟩,⟨Z2560,Z5796,Z2560,Z2560⟩,⟨Z3716,(R Z6765 u68 68),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R Z6795 u68 68),(R u1 Z17 1)⟩,⟨(R Z809 u76 76),(R (R Z4789 u76 76) u90 90),Z7513,(R Z809 u76 76)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5229 u93 93),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2658,(R Z5836 u127 127),Z2658,Z2658⟩⟩,⟨⟨Z269,(R Z4067 u93 93),Z6892,Z269⟩,⟨Z1049,(R (R Z4894 u76 76) u117 117),Z7804,Z1049⟩,⟨(R u36 Z2035 36),(R Z5377 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2888,Z6128,Z2888,Z2888⟩⟩,⟨⟨Z440,(R Z4284 u90 90),Z7061,Z440⟩,⟨Z1341,Z5021,Z1341,Z1341⟩,⟨Z2239,Z5485,Z2239,Z2239⟩,⟨(R (R Z3233 u61 61) u64 64),Z6392,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4602,(R Z7251 u28 28),Z657⟩,⟨Z1614,(R Z5119 u84 84),Z1614,Z1614⟩,⟨Z2415,Z5615,Z2415,Z2415⟩,⟨Z3524,(R Z6680 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R (R Z6813 u68 68) u104 104),(R u65 Z33 65)⟩,⟨Z875,(R (R Z4818 u76 76) u93 93),(R Z7593 u28 28),Z875⟩,⟨Z1895,Z5277,Z1895,Z1895⟩,⟨(R u52 Z2675 52),(R Z5868 u127 127),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z298,(R (R Z4127 u84 84) u90 90),Z6919,Z298⟩,⟨Z1115,(R Z4919 u84 84),Z1115,Z1115⟩,⟨(R u121 Z2119 121),(R Z5394 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),(R Z6196 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z499,(R Z4316 u93 93),Z7083,Z499⟩,⟨Z1389,(R Z5055 u127 127),Z1389,Z1389⟩,⟨(R u36 Z2256 36),(R Z5515 u93 93),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3352,Z6468,Z3352,Z3352⟩⟩,⟨⟨(R Z704 u94 94),Z4688,Z7295,(R Z704 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5159 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u127 127),Z5715,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3610,(R (R Z6726 u68 68) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R (R Z6842 u28 28) u68 68),(R u65 Z70 65)⟩,⟨Z922,(R Z4854 u76 76),Z7672,Z922⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5321 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5996 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4171 u84 84),Z6942,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z4946 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R (R Z5413 u90 90) u117 117),Z2171,Z2171⟩,⟨Z3018,Z6264,Z3018,Z3018⟩⟩,⟨⟨Z550,(R Z4399 u93 93),Z7138,Z550⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5073 u84 84) u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2295,(R Z5551 u93 93),Z2295,Z2295⟩,⟨Z3413,(R (R Z6552 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4733 u76 76) u84 84),(R Z7378 u104 104),(R u71 Z742 71)⟩,⟨Z1756,(R (R Z5183 u84 84) u117 117),Z1756,Z1756⟩,⟨(R (R Z2504 u104 104) u128 128),Z5754,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3670,(R Z6750 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,(R Z4010 u76 76),(R Z6863 u68 68),Z162⟩,⟨(R u52 Z974 52),(R Z4874 u76 76),(R Z7750 u28 28),(R u52 Z974 52)⟩,⟨(R u7 Z1984 7),(R Z5344 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2833,Z6052,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z368 71),(R Z4240 u117 117),Z7012,(R u71 Z368 71)⟩,⟨Z1222,(R (R Z4975 u93 93) u117 117),Z1222,Z1222⟩,⟨Z2212,Z5435,Z2212,Z2212⟩,⟨Z3071,Z6324,Z3071,Z3071⟩⟩,⟨⟨Z620,(R Z4467 u127 127),(R Z7192 u28 28),Z620⟩,⟨Z1566,(R Z5091 u84 84),Z1566,Z1566⟩,⟨(R u126 Z2384 126),(R Z5569 u93 93),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z6612 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z779,(R (R Z4758 u76 76) u84 84),(R Z7469 u104 104),Z779⟩,⟨(R Z1815 u100 100),(R Z5201 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2605,(R Z5806 u127 127),Z2605,Z2605⟩,⟨Z3733,(R Z6770 u68 68),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R Z6799 u68 68),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4793 u76 76) u90 90),(R Z7541 u104 104),(R u1 Z817 1)⟩,⟨(R u36 Z1836 36),(R Z5233 u93 93),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2662 u116 116),(R Z5842 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z285,Z4083,(R Z6896 u104 104),Z285⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z4903 u76 76) u127 127),Z7814,(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u36 Z2043 36),(R (R Z5381 u90 90) u127 127),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6148,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z4294 u90 90),Z7068,Z459⟩,⟨Z1368,Z5034,Z1368,Z1368⟩,⟨Z2243,Z5496,Z2243,Z2243⟩,⟨Z3318,(R Z6412 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z679,(R Z4620 u127 127),(R Z7256 u28 28),Z679⟩,⟨Z1649,(R Z5124 u84 84),Z1649,Z1649⟩,⟨Z2425,Z5629,Z2425,Z2425⟩,⟨Z3546,(R Z6713 u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z6820 u68 68),(R u1 Z37 1)⟩,⟨Z885,(R (R (R Z4822 u76 76) u93 93) u117 117),Z7612,Z885⟩,⟨Z1902,Z5286,Z1902,Z1902⟩,⟨(R u52 Z2679 52),(R Z5956 u68 68),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4136 u84 84) u93 93),Z6925,(R u7 Z309 7)⟩,⟨(R Z1124 u94 94),Z4924,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z5399 u90 90) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z6212,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z515,Z4352,(R Z7090 u104 104),Z515⟩,⟨Z1393,(R (R Z5059 u84 84) u93 93),Z1393,Z1393⟩,⟨(R u36 Z2260 36),(R Z5519 u93 93),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3372,Z6484,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4700,Z7301,(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5167 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z5724 u127 127),Z2459,Z2459⟩,⟨Z3642,(R Z6734 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3978 u76 76) u84 84),(R (R Z6847 u28 28) u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z4860 u76 76),(R Z7734 u28 28),Z940⟩,⟨Z1956,(R (R Z5327 u90 90) u93 93),Z1956,Z1956⟩,⟨(R u126 Z2813 126),(R Z6004 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4184 u84 84),Z6953,(R u7 Z335 7)⟩,⟨Z1193,(R Z4950 u90 90),Z1193,Z1193⟩,⟨Z2183,(R (R Z5417 u90 90) u127 127),Z2183,Z2183⟩,⟨(R u57 Z3029 57),Z6280,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z557,(R (R Z4405 u93 93) u117 117),Z7146,Z557⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5078 u84 84) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5557 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,(R Z6568 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4737 u76 76) u93 93),Z7412,(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),(R (R Z5187 u84 84) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2512 57),Z5772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,(R Z6755 u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4022 u76 76),(R Z6868 u68 68),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R Z4878 u76 76),(R (R Z7759 u28 28) u104 104),Z982⟩,⟨(R u7 Z1992 7),(R Z5349 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2840,Z6068,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z392 1),(R Z4256 u90 90),Z7039,(R u1 Z392 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z4983,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2220,Z5441,Z2220,Z2220⟩,⟨(R (R Z3119 u116 116) u128 128),Z6340,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z626,Z4548,Z7198,Z626⟩,⟨Z1577,(R (R Z5101 u84 84) u127 127),Z1577,Z1577⟩,⟨(R u126 Z2391 126),(R Z5575 u93 93),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,Z6628,Z3473,Z3473⟩⟩,⟨⟨Z784,(R (R (R Z4767 u76 76) u84 84) u127 127),Z7489,Z784⟩,⟨(R u36 Z1820 36),(R Z5205 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2611,(R Z5815 u127 127),Z2611,Z2611⟩,⟨Z3739,(R (R Z6774 u68 68) u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R Z6786 u68 68),(R u1 Z6 1)⟩,⟨Z799,(R Z4778 u76 76),Z7494,Z799⟩,⟨(R u36 Z1825 36),Z5216,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2623 52),Z5823,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4042 u76 76),(R (R Z6875 u68 68) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,(R (R Z4885 u76 76) u117 117),(R Z7771 u104 104),Z1027⟩,⟨(R u71 Z2016 71),(R Z5367 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6100,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4271 u90 90),(R Z7048 u104 104),(R u65 Z422 65)⟩,⟨Z1235,Z5013,Z1235,Z1235⟩,⟨Z2225,(R Z5460 u117 117),Z2225,Z2225⟩,⟨(R u126 Z3198 126),(R Z6362 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4584,(R Z7217 u28 28),(R Z649 u93 93)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5108 u84 84) u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2402,(R (R Z5581 u93 93) u117 117),Z2402,Z2402⟩,⟨Z3503,Z6652,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R Z6806 u68 68),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7578 u28 28),(R u65 Z847 65)⟩,⟨Z1876,(R Z5243 u117 117),Z1876,Z1876⟩,⟨(R u52 Z2668 52),Z5854,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z291,Z4112,Z6905,Z291⟩,⟨Z1088,(R Z4910 u84 84),Z7827,Z1088⟩,⟨Z2083,(R (R Z5386 u90 90) u117 117),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6176,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4303 u90 90),Z7074,(R (R Z487 u76 76) u90 90)⟩,⟨Z1374,Z5044,Z1374,Z1374⟩,⟨Z2249,(R Z5507 u127 127),Z2249,Z2249⟩,⟨Z3324,Z6436,Z3324,Z3324⟩⟩,⟨⟨Z691,(R Z4646 u127 127),(R Z7273 u104 104),Z691⟩,⟨Z1659,(R Z5141 u84 84),Z1659,Z1659⟩,⟨Z2431,Z5644,Z2431,Z2431⟩,⟨Z3568,(R Z6718 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z6830 u68 68),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4836 u76 76),(R Z7626 u104 104),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z5300,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u52 Z2684 52),(R Z5974 u68 68),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4154 u84 84),Z6933,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z4934,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5404 u90 90) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6236,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4372 u93 93),Z7111,(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5066 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2274,(R Z5539 u93 93),Z2274,Z2274⟩,⟨Z3382,Z6512,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R Z4712 u117 117),(R Z7322 u28 28),(R u7 Z722 7)⟩,⟨(R u36 Z1724 36),(R Z5173 u84 84),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5737 u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,(R Z6740 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3990 u76 76),(R Z6853 u68 68),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4865 u76 76),(R Z7740 u28 28),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1972 u104 104),(R (R Z5335 u90 90) u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2825,(R Z6020 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4200 u93 93),Z6985,(R u7 Z340 7)⟩,⟨Z1199,Z4958,Z1199,Z1199⟩,⟨Z2189,(R Z5424 u93 93),Z2189,Z2189⟩,⟨(R u57 Z3034 57),Z6300,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4415 u93 93),(R Z7158 u104 104),(R Z572 u28 28)⟩,⟨Z1553,(R (R Z5083 u84 84) u90 90),Z1553,Z1553⟩,⟨Z2342,(R (R Z5562 u93 93) u117 117),Z2342,Z2342⟩,⟨Z3434,Z6588,Z3434,Z3434⟩⟩,⟨⟨Z770,(R Z4748 u76 76),(R (R Z7448 u28 28) u104 104),Z770⟩,⟨Z1765,(R Z5193 u90 90),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z5790,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,(R Z6760 u68 68),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R Z6790 u68 68),(R u1 Z13 1)⟩,⟨(R Z806 u76 76),(R (R (R Z4785 u76 76) u90 90) u93 93),Z7503,(R Z806 u76 76)⟩,⟨(R u36 Z1829 36),(R Z5226 u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2655,Z5829,Z2655,Z2655⟩⟩,⟨⟨Z265,(R Z4058 u90 90),Z6887,Z265⟩,⟨Z1044,(R Z4889 u76 76),Z7799,Z1044⟩,⟨(R u71 Z2022 71),(R Z5374 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6116,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4276 u90 90),Z7055,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5018,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z5482,Z2236,Z2236⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6376,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z653,Z4595,(R Z7243 u104 104),Z653⟩,⟨Z1606,(R (R Z5112 u84 84) u93 93),Z1606,Z1606⟩,⟨Z2406,(R (R Z5585 u93 93) u127 127),Z2406,Z2406⟩,⟨Z3519,Z6672,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z6810 u68 68),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z4815 u76 76) u93 93),(R Z7590 u28 28),(R u65 Z854 65)⟩,⟨Z1888,Z5265,Z1888,Z1888⟩,⟨(R u52 (R u36 Z2672 36) 52),(R Z5864 u117 117),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨Z295,(R Z4123 u84 84),Z6911,Z295⟩,⟨Z1106,(R Z4914 u84 84),Z1106,Z1106⟩,⟨(R u121 Z2112 121),(R Z5390 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2949 121),Z6188,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4311 u90 90) u127 127),Z7078,(R (R Z492 u76 76) u90 90)⟩,⟨Z1381,(R Z5052 u117 117),Z1381,Z1381⟩,⟨(R u36 Z2253 36),(R Z5512 u93 93),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3337,(R Z6456 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z701 u94 94),Z4668,(R Z7286 u104 104),(R Z701 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5152 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2440,(R Z5651 u127 127),Z2440,Z2440⟩,⟨Z3575,(R Z6723 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R (R Z6839 u28 28) u68 68),(R u65 Z67 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4851 u76 76),(R Z7638 u104 104),(R (R Z916 u84 84) u90 90)⟩,⟨Z1928,(R Z5311 u127 127),Z1928,Z1928⟩,⟨Z2735,(R Z5988 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4166 u84 84),Z6939,(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z4942 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2163,(R Z5409 u90 90),Z2163,Z2163⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6252,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z545,(R Z4391 u93 93),(R (R Z7132 u28 28) u104 104),Z545⟩,⟨(R u30 Z1455 30),(R Z5070 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5547 u93 93) u117 117),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3388,(R Z6536 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),Z4724,(R Z7358 u28 28),(R u71 Z736 71)⟩,⟨Z1744,(R Z5180 u84 84),Z1744,Z1744⟩,⟨Z2493,Z5750,Z2493,Z2493⟩,⟨Z3665,(R Z6744 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3998 u76 76),(R (R Z6858 u68 68) u104 104),(R u36 Z159 36)⟩,⟨(R Z969 u87 87),(R Z4869 u76 76),(R Z7744 u28 28),(R Z969 u87 87)⟩,⟨(R Z1976 u104 104),(R Z5341 u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2829,Z6040,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),Z4224,(R (R Z6996 u28 28) u104 104),(R u7 Z344 7)⟩,⟨Z1205,(R Z4968 u93 93),Z1205,Z1205⟩,⟨Z2207,(R Z5429 u93 93),Z2207,Z2207⟩,⟨(R u121 Z3058 121),(R Z6312 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,Z4448,Z7173,Z609⟩,⟨Z1558,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1558,Z1558⟩,⟨(R u126 Z2377 126),(R Z5566 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z6604,Z3445,Z3445⟩⟩,⟨⟨Z775,(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7463 u104 104),Z775⟩,⟨Z1808,(R Z5198 u90 90),Z1808,Z1808⟩,⟨(R (R Z2585 u54 54) u58 58),Z5800,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3718,(R Z6766 u68 68),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R (R Z6796 u28 28) u68 68),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),(R (R Z4790 u76 76) u90 90),Z7514,(R Z810 u76 76)⟩,⟨(R u36 Z1833 36),(R Z5230 u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2659,(R Z5837 u127 127),Z2659,Z2659⟩⟩,⟨⟨Z270,(R Z4068 u93 93),Z6893,Z270⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4897 u76 76) u127 127),(R Z7808 u104 104),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u36 Z2036 36),(R (R Z5378 u90 90) u117 117),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u52 Z2897 52),(R Z6132 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z452,(R Z4288 u90 90),Z7062,Z452⟩,⟨Z1358,Z5027,Z1358,Z1358⟩,⟨Z2240,(R Z5487 u127 127),Z2240,Z2240⟩,⟨(R (R Z3234 u61 61) u64 64),Z6400,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),Z4610,(R (R Z7252 u28 28) u104 104),(R u30 Z660 30)⟩,⟨Z1637,(R Z5120 u84 84),Z1637,Z1637⟩,⟨Z2417,Z5617,Z2417,Z2417⟩,⟨Z3525,(R Z6688 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z6815 u68 68),(R u65 Z34 65)⟩,⟨Z877,(R (R Z4819 u76 76) u93 93),(R Z7594 u28 28),Z877⟩,⟨Z1897,Z5278,Z1897,Z1897⟩,⟨(R u52 (R u36 Z2676 36) 52),(R Z5869 u117 117),(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4128 u84 84) u90 90),Z6920,(R u7 Z304 7)⟩,⟨Z1118,(R (R Z4920 u84 84) u127 127),Z1118,Z1118⟩,⟨(R u121 Z2121 121),(R Z5395 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2953 121),Z6200,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z500,Z4319,Z7084,Z500⟩,⟨Z1390,(R Z5056 u127 127),Z1390,Z1390⟩,⟨(R u36 Z2257 36),(R Z5516 u93 93),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3353,Z6472,Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4692 u127 127),(R Z7297 u28 28),Z705⟩,⟨(R u65 Z1698 65),(R Z5160 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u127 127),Z5717,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3611,(R Z6731 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u76 76),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u65 Z71 65)⟩,⟨Z926,(R Z4856 u76 76),(R Z7693 u28 28),Z926⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5323 u90 90) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2745 u61 61),(R Z5998 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4172 u84 84),Z6943,(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z4947 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,(R (R (R Z5414 u90 90) u117 117) u127 127),Z2173,Z2173⟩,⟨(R u57 Z3019 57),Z6268,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z551,(R Z4400 u93 93),Z7139,Z551⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2310,(R Z5552 u93 93),Z2310,Z2310⟩,⟨Z3415,(R Z6554 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R Z4734 u76 76),Z7398,(R u71 Z745 71)⟩,⟨Z1757,(R Z5184 u84 84),Z1757,Z1757⟩,⟨(R (R Z2505 u104 104) u128 128),Z5759,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3671,(R Z6751 u68 68),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z194,(R Z4012 u76 76),(R (R Z6864 u68 68) u104 104),Z194⟩,⟨Z976,(R (R Z4875 u76 76) u127 127),(R Z7751 u28 28),Z976⟩,⟨(R u7 Z1986 7),(R Z5345 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z6056,Z2836,Z2836⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4243,Z7016,(R (R Z386 u68 68) u104 104)⟩,⟨Z1223,(R Z4976 u93 93),Z1223,Z1223⟩,⟨Z2216,Z5436,Z2216,Z2216⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6328,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4524,Z7194,Z621⟩,⟨Z1568,(R Z5094 u84 84),Z1568,Z1568⟩,⟨(R u126 Z2386 126),(R Z5570 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z6614,Z3470,Z3470⟩⟩,⟨⟨Z780,(R (R Z4761 u76 76) u84 84),Z7471,Z780⟩,⟨(R Z1816 u100 100),(R Z5202 u90 90),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2607 u116 116),(R Z5807 u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3735,(R Z6771 u68 68),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R Z6800 u68 68),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z4794 u76 76) u90 90),(R Z7547 u104 104),(R u1 Z823 1)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5236,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R Z2663 u116 116),(R Z5846 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z287,Z4084,Z6897,Z287⟩,⟨Z1076,(R Z4904 u84 84),Z7822,Z1076⟩,⟨Z2044,(R Z5382 u90 90),Z2044,Z2044⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6152 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z461,(R Z4295 u90 90),Z7069,Z461⟩,⟨Z1369,(R Z5035 u127 127),Z1369,Z1369⟩,⟨(R u36 Z2244 36),(R Z5499 u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3319,Z6416,Z3319,Z3319⟩⟩,⟨⟨Z680,Z4624,Z7262,Z680⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5125 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2426,(R Z5631 u127 127),Z2426,Z2426⟩,⟨Z3547,(R Z6714 u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z6822 u68 68),(R u1 Z38 1)⟩,⟨Z887,(R (R Z4823 u76 76) u93 93),(R Z7613 u104 104),Z887⟩,⟨Z1908,(R Z5288 u117 117),Z1908,Z1908⟩,⟨(R u52 (R u36 Z2680 36) 52),(R Z5960 u68 68),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4138 u84 84),Z6926,(R u7 Z311 7)⟩,⟨(R Z1126 u94 94),Z4927,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5400 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),(R Z6216 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z518,(R Z4356 u117 117),Z7096,Z518⟩,⟨Z1427,(R Z5060 u84 84),Z1427,Z1427⟩,⟨Z2261,(R (R Z5520 u93 93) u127 127),Z2261,Z2261⟩,⟨Z3373,Z6492,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4702,(R Z7302 u104 104),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R Z5168 u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z5725,Z2463,Z2463⟩,⟨Z3644,(R Z6735 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3979 u76 76) u84 84),(R Z6848 u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,(R Z4861 u76 76),(R Z7735 u28 28),Z941⟩,⟨Z1957,(R (R Z5330 u90 90) u93 93),Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R Z6008 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4188 u84 84) u127 127),(R Z6961 u28 28),(R u7 Z336 7)⟩,⟨Z1194,(R (R Z4951 u90 90) u127 127),Z1194,Z1194⟩,⟨Z2185,(R Z5418 u93 93),Z2185,Z2185⟩,⟨(R u57 Z3030 57),Z6284,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z561,(R (R Z4406 u93 93) u117 117),(R Z7147 u104 104),Z561⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5079 u84 84) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5558 u93 93) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,Z6572,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R Z4738 u76 76),Z7415,(R u71 Z751 71)⟩,⟨(R Z1761 u100 100),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2518 57),Z5776,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,(R Z6756 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4026 u76 76),(R (R Z6869 u68 68) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z983 52),(R (R Z4879 u76 76) u117 117),(R (R Z7760 u28 28) u104 104),(R u52 Z983 52)⟩,⟨(R u7 Z1993 7),(R Z5350 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6076,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4259 u90 90) u93 93),Z7041,(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u87 87),Z4989,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2221,(R Z5442 u127 127),Z2221,Z2221⟩,⟨(R Z3120 u128 128),Z6348,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z629,Z4554,Z7203,Z629⟩,⟨Z1578,(R (R Z5102 u84 84) u93 93),Z1578,Z1578⟩,⟨(R u126 Z2393 126),(R (R Z5577 u93 93) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,Z6632,Z3488,Z3488⟩⟩,⟨⟨Z787,(R (R Z4768 u76 76) u90 90),Z7490,Z787⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5206 u90 90),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R Z2612 u116 116),Z5817,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3752,(R Z6779 u68 68),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R Z6787 u68 68),(R u1 Z7 1)⟩,⟨Z800,(R Z4781 u76 76),Z7495,Z800⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z5222 u93 93),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2632,Z5825,Z2632,Z2632⟩⟩,⟨⟨Z247,(R (R Z4046 u76 76) u127 127),(R Z6878 u68 68),Z247⟩,⟨Z1032,(R Z4886 u76 76),Z7772,Z1032⟩,⟨(R u71 Z2018 71),(R Z5370 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6104,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4272 u90 90),Z7049,(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5015,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R Z5463 u127 127),Z2228,Z2228⟩,⟨(R u126 Z3204 126),(R Z6364 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4590,(R Z7222 u104 104),(R Z650 u93 93)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5109 u84 84) u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2403,(R (R Z5582 u93 93) u117 117),Z2403,Z2403⟩,⟨Z3505,(R Z6656 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z6807 u68 68),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z4799 u76 76) u93 93),Z7581,(R u65 Z849 65)⟩,⟨Z1877,Z5245,Z1877,Z1877⟩,⟨(R u52 (R u36 Z2669 36) 52),Z5855,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨Z292,Z4116,Z6906,Z292⟩,⟨(R Z1099 u54 54),(R Z4911 u84 84),(R Z7843 u104 104),(R Z1099 u54 54)⟩,⟨(R u57 Z2086 57),(R Z5387 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6178,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4304 u90 90),Z7075,(R Z488 u76 76)⟩,⟨Z1375,(R Z5047 u117 117),Z1375,Z1375⟩,⟨(R u36 Z2250 36),(R Z5508 u127 127),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3325,Z6440,Z3325,Z3325⟩⟩,⟨⟨Z693,(R Z4648 u127 127),Z7275,Z693⟩,⟨(R u1 Z1663 1),(R Z5142 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,(R Z5646 u127 127),Z2432,Z2432⟩,⟨Z3569,(R Z6719 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z6832 u68 68),(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R (R Z4837 u76 76) u127 127),Z7627,(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),Z5301,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u52 (R u36 Z2685 36) 52),(R Z5976 u68 68),(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4156 u84 84),Z6934,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z4935,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5405 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6240,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4380 u93 93),(R Z7128 u28 28),(R Z541 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5067 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2280,(R Z5540 u93 93),Z2280,Z2280⟩,⟨Z3384,(R Z6516 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R Z4716 u117 117),Z7325,(R u7 Z723 7)⟩,⟨(R u36 Z1726 36),(R (R Z5177 u84 84) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2481,Z5741,Z2481,Z2481⟩,⟨Z3654,(R Z6741 u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3994 u76 76) u93 93),(R Z6855 u68 68),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4866 u76 76),(R Z7741 u28 28),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1973 u104 104),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2826,(R Z6028 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4204,(R Z6992 u28 28),(R u7 Z341 7)⟩,⟨Z1200,(R Z4962 u117 117),Z1200,Z1200⟩,⟨Z2194,(R Z5426 u93 93),Z2194,Z2194⟩,⟨(R u121 Z3046 121),Z6304,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4416 u93 93),Z7160,Z599⟩,⟨Z1554,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1554,Z1554⟩,⟨Z2344,(R Z5563 u93 93),Z2344,Z2344⟩,⟨Z3439,Z6592,Z3439,Z3439⟩⟩,⟨⟨Z771,(R Z4749 u76 76),(R Z7449 u28 28),Z771⟩,⟨(R u36 Z1773 36),(R (R Z5194 u90 90) u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2548 121),Z5791,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z6761 u68 68),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z6793 u68 68),(R u1 Z15 1)⟩,⟨(R Z807 u76 76),(R (R Z4786 u76 76) u90 90),Z7505,(R Z807 u76 76)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5227 u93 93),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2656,(R Z5831 u127 127),Z2656,Z2656⟩⟩,⟨⟨Z267,(R Z4059 u90 90),Z6888,Z267⟩,⟨Z1046,(R Z4891 u76 76),Z7800,Z1046⟩,⟨(R u71 Z2023 71),(R Z5375 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,Z6120,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R Z4279 u90 90),Z7056,(R u65 Z431 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5019,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2237,Z5483,Z2237,Z2237⟩,⟨Z3231,Z6380,Z3231,Z3231⟩⟩,⟨⟨Z654,Z4596,(R Z7248 u28 28),Z654⟩,⟨(R u30 Z1608 30),(R (R Z5113 u84 84) u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2407,(R (R Z5586 u93 93) u127 127),Z2407,Z2407⟩,⟨Z3521,(R Z6674 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z6811 u68 68),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z4816 u76 76) u93 93),(R Z7591 u28 28),(R u65 Z856 65)⟩,⟨Z1893,Z5271,Z1893,Z1893⟩,⟨(R u52 Z2673 52),Z5866,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z296,(R Z4124 u84 84),(R Z6912 u104 104),Z296⟩,⟨Z1108,(R Z4915 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R Z5391 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2950 121),Z6192,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,(R (R Z4312 u90 90) u127 127),Z7079,Z493⟩,⟨Z1384,(R (R Z5053 u117 117) u127 127),Z1384,Z1384⟩,⟨Z2254,(R Z5513 u93 93),Z2254,Z2254⟩,⟨Z3341,Z6460,Z3341,Z3341⟩⟩,⟨⟨(R Z702 u94 94),(R Z4672 u127 127),Z7293,(R Z702 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5157 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2448 u127 127),(R Z5652 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3579,(R Z6724 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R (R Z6840 u28 28) u68 68),(R u65 Z68 65)⟩,⟨Z917,(R Z4852 u76 76),(R Z7643 u28 28),Z917⟩,⟨Z1931,(R (R Z5313 u90 90) u93 93),Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5990 u28 28) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4168 u84 84),Z6940,(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z4943 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R Z5410 u90 90),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6256 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z547,(R Z4392 u93 93),(R Z7133 u28 28),Z547⟩,⟨Z1461,(R Z5071 u84 84),Z1461,Z1461⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5548 u93 93),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3390,(R Z6544 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),(R Z4728 u127 127),Z7367,(R u71 Z739 71)⟩,⟨Z1746,(R Z5181 u84 84),Z1746,Z1746⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5751 u127 127),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3666,(R Z6745 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4000 u76 76),(R Z6859 u68 68),(R u36 Z160 36)⟩,⟨Z971,(R Z4871 u76 76),(R Z7745 u28 28),Z971⟩,⟨Z1977,(R Z5342 u90 90),Z1977,Z1977⟩,⟨Z2830,Z6044,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),Z4231,(R Z6997 u28 28),(R u71 Z362 71)⟩,⟨Z1206,(R Z4969 u93 93),Z1206,Z1206⟩,⟨Z2209,(R (R Z5430 u93 93) u127 127),Z2209,Z2209⟩,⟨(R u121 Z3059 121),Z6316,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4452,Z7179,Z615⟩,⟨Z1560,(R (R Z5088 u84 84) u93 93),Z1560,Z1560⟩,⟨(R u126 Z2380 126),(R Z5567 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z6608,Z3446,Z3446⟩⟩,⟨⟨Z776,(R (R (R Z4754 u76 76) u84 84) u93 93),Z7467,Z776⟩,⟨(R Z1813 u100 100),(R Z5199 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2592,(R Z5801 u127 127),Z2592,Z2592⟩,⟨Z3719,(R Z6767 u68 68),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R Z6797 u68 68),(R u65 Z19 65)⟩,⟨Z811,(R (R Z4791 u76 76) u90 90),Z7515,Z811⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z5231 u93 93) u117 117),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R Z2660 u116 116),Z5838,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z271,Z4072,Z6894,Z271⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z7809 u104 104),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u36 Z2041 36),(R Z5379 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2908,Z6136,Z2908,Z2908⟩⟩,⟨⟨Z453,(R Z4291 u90 90),(R Z7063 u104 104),Z453⟩,⟨(R Z1363 u28 28),(R Z5028 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,Z5489,Z2241,Z2241⟩,⟨(R (R Z3235 u61 61) u64 64),Z6404,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4614,(R Z7253 u28 28),Z663⟩,⟨Z1638,(R Z5121 u84 84),Z1638,Z1638⟩,⟨Z2418,Z5627,Z2418,Z2418⟩,⟨Z3534,Z6700,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z6817 u68 68),Z35⟩,⟨Z879,(R (R Z4820 u76 76) u93 93),(R Z7596 u28 28),Z879⟩,⟨Z1898,Z5279,Z1898,Z1898⟩,⟨(R u52 Z2677 52),(R (R Z5871 u117 117) u127 127),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4130 u84 84),(R Z6922 u28 28),(R u7 Z306 7)⟩,⟨Z1121,(R Z4921 u90 90),Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R (R Z5396 u90 90) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2954 121),Z6204,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z503,Z4334,Z7087,Z503⟩,⟨Z1391,(R (R Z5057 u84 84) u90 90),Z1391,Z1391⟩,⟨Z2258,(R (R Z5517 u93 93) u117 117),Z2258,Z2258⟩,⟨Z3355,(R Z6476 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R Z4696 u117 117),Z7298,(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5165 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u127 127),Z5719,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3613,(R Z6732 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z3975 u76 76),(R (R Z6844 u28 28) u68 68),(R Z87 u68 68)⟩,⟨Z935,(R (R Z4858 u76 76) u127 127),Z7698,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5324 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),(R Z6000 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4176 u84 84) u117 117),Z6946,(R (R u71 Z333 71) u87 87)⟩,⟨Z1182,(R (R Z4948 u90 90) u117 117),Z1182,Z1182⟩,⟨Z2175,(R Z5415 u90 90),Z2175,Z2175⟩,⟨(R u57 Z3020 57),Z6272,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z553,(R Z4403 u93 93),(R Z7140 u104 104),Z553⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5075 u84 84) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5554 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,(R Z6556 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4735 u76 76) u90 90),Z7403,(R u71 Z746 71)⟩,⟨Z1758,(R Z5185 u84 84),Z1758,Z1758⟩,⟨(R (R Z2506 u104 104) u128 128),Z5762,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3672,(R Z6752 u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4014 u76 76),(R Z6865 u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z977 52),(R Z4876 u76 76),(R (R Z7754 u28 28) u104 104),(R u52 Z977 52)⟩,⟨(R u7 Z1987 7),(R Z5346 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,Z6060,Z2837,Z2837⟩⟩,⟨⟨Z387,Z4248,Z7019,Z387⟩,⟨Z1224,(R Z4977 u93 93),Z1224,Z1224⟩,⟨Z2217,Z5438,Z2217,Z2217⟩,⟨Z3107,(R Z6332 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z623,Z4531,Z7195,Z623⟩,⟨Z1569,(R Z5096 u84 84),Z1569,Z1569⟩,⟨(R u126 Z2388 126),(R (R Z5571 u93 93) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z6616,Z3471,Z3471⟩⟩,⟨⟨Z782,(R (R Z4762 u76 76) u84 84),(R Z7474 u104 104),Z782⟩,⟨Z1817,(R Z5203 u90 90),Z1817,Z1817⟩,⟨(R Z2608 u116 116),(R Z5810 u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3737,(R Z6772 u68 68),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R (R Z6801 u68 68) u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7568 u28 28),(R u65 Z840 65)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5238,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R Z2664 u116 116),(R (R Z5849 u117 117) u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z288,Z4091,Z6898,Z288⟩,⟨Z1077,(R (R Z4905 u84 84) u90 90),(R Z7823 u104 104),Z1077⟩,⟨(R u36 Z2047 36),(R Z5383 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6160,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z462,(R Z4296 u90 90),Z7070,Z462⟩,⟨Z1370,Z5040,Z1370,Z1370⟩,⟨Z2246,Z5500,Z2246,Z2246⟩,⟨Z3320,Z6424,Z3320,Z3320⟩⟩,⟨⟨Z682,Z4630,Z7266,Z682⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5126 u84 84) u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2427,Z5636,Z2427,Z2427⟩,⟨Z3548,(R Z6715 u68 68),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z6823 u68 68),(R u1 Z39 1)⟩,⟨Z897,(R (R Z4824 u76 76) u93 93),Z7615,Z897⟩,⟨Z1919,Z5289,Z1919,Z1919⟩,⟨(R u52 Z2681 52),(R Z5964 u68 68),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4140 u84 84),(R Z6927 u104 104),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),Z4928,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2131,(R Z5401 u90 90),Z2131,Z2131⟩,⟨(R u121 Z2958 121),Z6220,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,Z4360,(R Z7102 u104 104),Z519⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5063 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u36 Z2262 36),(R Z5534 u93 93),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3375,(R Z6496 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4704,Z7303,(R u7 Z716 7)⟩,⟨Z1706,(R Z5169 u84 84),Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z5726,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,(R Z6737 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3982 u76 76),(R Z6849 u68 68),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z4862 u76 76),(R (R Z7736 u28 28) u104 104),Z942⟩,⟨Z1968,(R (R Z5332 u90 90) u93 93),Z1968,Z1968⟩,⟨(R u126 Z2816 126),(R (R Z6010 u68 68) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u90 90),Z6964,(R u7 Z337 7)⟩,⟨Z1195,(R Z4952 u93 93),Z1195,Z1195⟩,⟨Z2186,(R Z5420 u93 93),Z2186,Z2186⟩,⟨(R u57 Z3031 57),Z6292,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z564,(R (R Z4407 u93 93) u117 117),Z7152,Z564⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5080 u84 84) u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2323,(R Z5559 u93 93),Z2323,Z2323⟩,⟨Z3428,Z6576,Z3428,Z3428⟩⟩,⟨⟨Z754,(R Z4745 u76 76),Z7416,Z754⟩,⟨(R Z1762 u100 100),(R Z5190 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2535 121),Z5777,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,(R Z6757 u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4030 u76 76),(R Z6870 u68 68),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z986 52),(R Z4880 u76 76),(R (R Z7762 u28 28) u104 104),(R u52 Z986 52)⟩,⟨(R u7 Z1995 7),(R (R Z5351 u90 90) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,Z6080,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4260 u90 90) u93 93),(R Z7043 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z4990 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2222,Z5456,Z2222,Z2222⟩,⟨(R (R Z3123 u116 116) u128 128),Z6352,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z632,Z4562,Z7204,Z632⟩,⟨Z1579,(R (R Z5104 u84 84) u93 93),Z1579,Z1579⟩,⟨(R u126 Z2394 126),(R Z5578 u93 93),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R Z6634 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z788,(R (R Z4770 u76 76) u93 93),(R Z7491 u28 28),Z788⟩,⟨(R u36 Z1822 36),(R (R Z5207 u90 90) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2613,(R Z5819 u117 117),Z2613,Z2613⟩,⟨Z3753,(R Z6780 u68 68),Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40299 ok40299)
